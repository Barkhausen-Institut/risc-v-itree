From ITree Require Import
     ITree
     Events.State
     Basics.Monad
     Core.ITreeDefinition.

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Import ListNotations.

Local Open Scope Z_scope.

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.register.base.
Require Import RiscVITree.events.
From RecordUpdate Require Import RecordUpdate.
Require Import RiscVITree.interpreter.
Require Import stdpp.fin.
Require Import RiscVITree.extensions.Zicsr.csr_addrs.

(* Virtual memory translation *)
From RiscVITree.vmem Require Import VMConfig Address PTE SATP PTEAccess Translation PageTableWalk.


Module Vec_Interpreter (Import a : config).
  Import arch.

  Module Import state_mod := State a.
  Module Import events := Events a.
  Definition stateT := Monads.stateT state (itree void1).
  Definition regidx := arch.reg_id num_regs.

  (** Helper: Check if current privilege allows CSR access *)
  Definition check_csr_privilege (addr_z : Z) (s : state) : bool :=
    let min_priv := csr_min_priv addr_z in
    let cur_priv := get_priv s in
    negb (cur_priv <? min_priv)%N.

  (** Helper: Read the internal FCSR value (8 bits stored in CSR map) *)
  Definition read_fcsr_internal (s : state) : Z :=
    match csr_read CSR_FCSR s with
    | Some v => bv_to_Z v
    | None => 0
    end.

  (** Helper: Read CSR value, handling special CSRs stored separately *)
  Definition read_csr (addr_z : Z) (s : state) : bv XLEN :=
    if Z.eqb addr_z CSR_MSTATUS then
      mstatus s
    else if Z.eqb addr_z CSR_SATP then
      satp s
    (* F Extension: FFLAGS returns bits 4:0 of FCSR *)
    else if Z.eqb addr_z CSR_FFLAGS then
      Z_to_bv XLEN (Z.land (read_fcsr_internal s) 0x1F)
    (* F Extension: FRM returns bits 7:5 of FCSR, shifted to bits 2:0 *)
    else if Z.eqb addr_z CSR_FRM then
      Z_to_bv XLEN (Z.shiftr (Z.land (read_fcsr_internal s) 0xE0) 5)
    (* F Extension: FCSR returns the full 8-bit value *)
    else if Z.eqb addr_z CSR_FCSR then
      Z_to_bv XLEN (Z.land (read_fcsr_internal s) 0xFF)
    else
      match csr_read addr_z s with
      | Some v => v
      | None => Z_to_bv XLEN 0  (* Uninitialized CSRs read as 0 *)
      end.

  (** Helper: Write CSR value, handling special CSRs stored separately *)
  Definition write_csr (addr_z : Z) (val : bv XLEN) (s : state) : state :=
    if Z.eqb addr_z CSR_MSTATUS then
      set mstatus (fun _ => val) s
    else if Z.eqb addr_z CSR_SATP then
      set satp (fun _ => val) s
    (* F Extension: FFLAGS updates bits 4:0 of FCSR, preserves bits 7:5 *)
    else if Z.eqb addr_z CSR_FFLAGS then
      let old_fcsr := read_fcsr_internal s in
      let new_fflags := Z.land (bv_to_Z val) 0x1F in  (* mask to 5 bits *)
      let new_fcsr := Z.lor (Z.land old_fcsr 0xE0) new_fflags in
      csr_write CSR_FCSR (Z_to_bv XLEN new_fcsr) s
    (* F Extension: FRM updates bits 7:5 of FCSR, preserves bits 4:0 *)
    else if Z.eqb addr_z CSR_FRM then
      let old_fcsr := read_fcsr_internal s in
      let new_frm := Z.shiftl (Z.land (bv_to_Z val) 0x7) 5 in  (* shift 3 bits to position 7:5 *)
      let new_fcsr := Z.lor (Z.land old_fcsr 0x1F) new_frm in
      csr_write CSR_FCSR (Z_to_bv XLEN new_fcsr) s
    (* F Extension: FCSR writes the full 8-bit value *)
    else if Z.eqb addr_z CSR_FCSR then
      let masked_val := Z.land (bv_to_Z val) 0xFF in  (* mask to 8 bits *)
      csr_write CSR_FCSR (Z_to_bv XLEN masked_val) s
    else
      csr_write addr_z val s.

  (** Simple interpreter for RISC-V events using state monad *)
  Definition processor_event_handler :
    ProcessorE ~> Monads.stateT state (itree void1) :=
    fun _ e s => match e with
      (** x0 is hardwired to zero, reads always return 0 *)
      | RegRead r =>
          if Nat.eqb (fin_to_nat r) 0 then ret (s, Z_to_bv XLEN 0)
          else ret (s, get_gp r s)
      (** x0 is hardwired to zero, writes are ignored *)
      | RegWrite r v =>
          if Nat.eqb (fin_to_nat r) 0 then ret (s, tt)
          else ret (set_gp r v s, tt)
      (** F extension: floating-point register operations *)
      | FPRegRead r => ret (s, get_fp r s)
      | FPRegWrite r v => ret (set_fp r v s, tt)
      | NextPCWrite i => ret (set_next_pc i s, tt)
      | NextPCRead => ret (s, get_next_pc s)
      | PCRead => ret (s, get_pc s)
      | PCWrite addr => ret (set_pc addr s, tt)
      | CSRRead addr =>
          let addr_z := bv_to_Z addr in
          if check_csr_privilege addr_z s then
            ret (s, Ok (read_csr addr_z s))
          else
            ret (s, Err Illegal_Instruction)
      | CSRWrite addr val =>
          let addr_z := bv_to_Z addr in
          if check_csr_privilege addr_z s then
            if csr_is_readonly addr_z then
              ret (s, Err Illegal_Instruction)
            else
              ret (write_csr addr_z val s, Ok tt)
          else
            ret (s, Err Illegal_Instruction)
      (** Privilege level operations for MRET/SRET *)
      | PrivRead => ret (s, get_priv s)
      | PrivWrite new_priv => ret (set priv (fun _ => new_priv) s, tt)
    end.

  (** Helper: convert WIDTH to number of bytes *)
  Definition width_to_bytes (w : WIDTH) : N :=
    match w with
    | Byte => 1
    | Half => 2
    | Word => 4
    | Doubleword => 8
    end.

  (** Helper: check if address is aligned for given width *)
  Definition is_aligned (addr : Z) (w : WIDTH) : bool :=
    match w with
    | Byte => true  (** byte access always aligned *)
    | Half => (addr mod 2 =? 0)%Z
    | Word => (addr mod 4 =? 0)%Z
    | Doubleword => (addr mod 8 =? 0)%Z
    end.

  (** Helper: read a single byte from memory *)
  Definition read_byte (addr : Z) (s : state) : option (bv 8) :=
    get_mem_byte addr s.

  (** Helper: read a halfword (2 bytes) from memory in little-endian order *)
  Definition read_half (addr : Z) (s : state) : option (bv 16) :=
    byte0 ← get_mem_byte addr s;
    byte1 ← get_mem_byte (addr + 1)%Z s;
    Some (bv_concat 16 byte1 byte0).

  (** Helper: read a word (4 bytes) from memory in little-endian order *)
  Definition read_word (addr : Z) (s : state) : option (bv 32) :=
    byte0 ← get_mem_byte addr s;
    byte1 ← get_mem_byte (addr + 1)%Z s;
    byte2 ← get_mem_byte (addr + 2)%Z s;
    byte3 ← get_mem_byte (addr + 3)%Z s;
    let half0 := bv_concat 16 byte1 byte0 in
    let half1 := bv_concat 16 byte3 byte2 in
    Some (bv_concat 32 half1 half0).

  (** Helper: read a doubleword (8 bytes) from memory in little-endian order *)
  Definition read_doubleword (addr : Z) (s : state) : option (bv 64) :=
    byte0 ← get_mem_byte addr s;
    byte1 ← get_mem_byte (addr + 1)%Z s;
    byte2 ← get_mem_byte (addr + 2)%Z s;
    byte3 ← get_mem_byte (addr + 3)%Z s;
    byte4 ← get_mem_byte (addr + 4)%Z s;
    byte5 ← get_mem_byte (addr + 5)%Z s;
    byte6 ← get_mem_byte (addr + 6)%Z s;
    byte7 ← get_mem_byte (addr + 7)%Z s;
    let half0 := bv_concat 16 byte1 byte0 in
    let half1 := bv_concat 16 byte3 byte2 in
    let half2 := bv_concat 16 byte5 byte4 in
    let half3 := bv_concat 16 byte7 byte6 in
    let word0 := bv_concat 32 half1 half0 in
    let word1 := bv_concat 32 half3 half2 in
    Some (bv_concat 64 word1 word0).

  (** Helper: write a single byte to memory *)
  Definition write_byte (addr : Z) (data : bv 8) (s : state) : state :=
    set_mem_byte addr data s.

  (** Helper: write a halfword (2 bytes) to memory in little-endian order *)
  Definition write_half (addr : Z) (data : bv 16) (s : state) : state :=
    let byte0 := bv_extract 0 8 data in
    let byte1 := bv_extract 8 8 data in
    let s' := set_mem_byte addr byte0 s in
    set_mem_byte (addr + 1)%Z byte1 s'.

  (** Helper: write a word (4 bytes) to memory in little-endian order *)
  Definition write_word (addr : Z) (data : bv 32) (s : state) : state :=
    let byte0 := bv_extract 0 8 data in
    let byte1 := bv_extract 8 8 data in
    let byte2 := bv_extract 16 8 data in
    let byte3 := bv_extract 24 8 data in
    let s' := set_mem_byte addr byte0 s in
    let s' := set_mem_byte (addr + 1)%Z byte1 s' in
    let s' := set_mem_byte (addr + 2)%Z byte2 s' in
    set_mem_byte (addr + 3)%Z byte3 s'.

  (** Helper: write a doubleword (8 bytes) to memory in little-endian order *)
  Definition write_doubleword (addr : Z) (data : bv 64) (s : state) : state :=
    let byte0 := bv_extract 0 8 data in
    let byte1 := bv_extract 8 8 data in
    let byte2 := bv_extract 16 8 data in
    let byte3 := bv_extract 24 8 data in
    let byte4 := bv_extract 32 8 data in
    let byte5 := bv_extract 40 8 data in
    let byte6 := bv_extract 48 8 data in
    let byte7 := bv_extract 56 8 data in
    let s' := set_mem_byte addr byte0 s in
    let s' := set_mem_byte (addr + 1)%Z byte1 s' in
    let s' := set_mem_byte (addr + 2)%Z byte2 s' in
    let s' := set_mem_byte (addr + 3)%Z byte3 s' in
    let s' := set_mem_byte (addr + 4)%Z byte4 s' in
    let s' := set_mem_byte (addr + 5)%Z byte5 s' in
    let s' := set_mem_byte (addr + 6)%Z byte6 s' in
    set_mem_byte (addr + 7)%Z byte7 s'.


  (** Helper: Convert N privilege to Privilege type *)
  Definition N_to_privilege (n : N) : Privilege :=
    match n with
    | 0%N => User
    | 1%N => Supervisor
    | 3%N => Machine
    | _ => User
    end.

  (** Physical memory event handler for PMemE events
      Used by page table walk to read/write PTEs from physical memory

      Reservation handling:
      - PMemRead with res=true (LR): set reservation on address, then read
      - PMemWrite with res=true (SC): check reservation, clear, conditionally write
      - PMemWrite with res=false (normal store): clear reservation, write *)
  Definition pmem_event_handler {paddr_width : N} :
    PMemE paddr_width ~> Monads.stateT state (itree void1) :=
    fun _ e s => match e with
    | PMemRead _ paddr width res =>
        let addr_z := bv_to_Z paddr in
        (* If res=true (LR), set reservation before reading *)
        let s1 := if res then set_reservation addr_z width s else s in
        if is_aligned addr_z width then
          match width with
          | Byte =>
              match read_byte addr_z s1 with
              | None => ret (s1, Err Illegal_Instruction)
              | Some data => ret (s1, Ok data)
              end
          | Half =>
              match read_half addr_z s1 with
              | None => ret (s1, Err Illegal_Instruction)
              | Some data => ret (s1, Ok data)
              end
          | Word =>
              match read_word addr_z s1 with
              | None => ret (s1, Err Illegal_Instruction)
              | Some data => ret (s1, Ok data)
              end
          | Doubleword =>
              match read_doubleword addr_z s1 with
              | None => ret (s1, Err Illegal_Instruction)
              | Some data => ret (s1, Ok data)
              end
          end
        else
          ret (s1, Err Illegal_Instruction)

    | PMemWrite _ paddr width data res =>
        let addr_z := bv_to_Z paddr in
        if res then
          (* SC instruction: check reservation, then clear and conditionally write *)
          if check_reservation addr_z width s then
            (* Reservation valid: clear, perform write, return Ok *)
            let s1 := clear_reservation s in
            if is_aligned addr_z width then
              match width with
              | Byte =>
                  let byte_data := bv_extract 0 8 data in
                  let s' := write_byte addr_z byte_data s1 in
                  ret (s', Ok tt)
              | Half =>
                  let half_data := bv_extract 0 16 data in
                  let s' := write_half addr_z half_data s1 in
                  ret (s', Ok tt)
              | Word =>
                  let word_data := bv_extract 0 32 data in
                  let s' := write_word addr_z word_data s1 in
                  ret (s', Ok tt)
              | Doubleword =>
                  let dword_data := bv_extract 0 64 data in
                  let s' := write_doubleword addr_z dword_data s1 in
                  ret (s', Ok tt)
              end
            else
              ret (s1, Err Illegal_Instruction)
          else
            (* Reservation invalid: clear, return error to indicate SC failure *)
            let s1 := clear_reservation s in
            ret (s1, Err Illegal_Instruction)
        else
          (* Normal store: perform write without clearing reservation
             Note: In multi-hart systems, stores to the reserved address from
             other harts should clear the reservation. For single-threaded
             execution, we preserve the reservation for simplicity. *)
          if is_aligned addr_z width then
            match width with
            | Byte =>
                let byte_data := bv_extract 0 8 data in
                let s' := write_byte addr_z byte_data s in
                ret (s', Ok tt)
            | Half =>
                let half_data := bv_extract 0 16 data in
                let s' := write_half addr_z half_data s in
                ret (s', Ok tt)
            | Word =>
                let word_data := bv_extract 0 32 data in
                let s' := write_word addr_z word_data s in
                ret (s', Ok tt)
            | Doubleword =>
                let dword_data := bv_extract 0 64 data in
                let s' := write_doubleword addr_z dword_data s in
                ret (s', Ok tt)
            end
          else
            ret (s, Err Illegal_Instruction)
    end.

End Vec_Interpreter.
