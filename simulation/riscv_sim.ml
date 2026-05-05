(** RISC-V Simulator using extracted ITree semantics

    This module provides a driver for running RISC-V programs using
    the extracted Coq RISC-V semantics.

    Usage:
      ./riscv_sim <elf_file> [options]

    Options:
      --rv32          Use RV32I mode (default)
      --rv64          Use RV64I mode
      --max-steps N   Maximum execution steps (default: 1000)
      --fuel N        ITree fuel (default: 10000000000)
      --verbose, -v   Enable verbose output
      --trace, -t     Trace instruction execution (print each instruction)
      --csr-config F  CSR configuration file with default register values

    CSR Config File Format:
      # Comment lines start with #
      csr_name = value
      # Example:
      misa = 0x40000100
      mstatus = 0x1800

    The simulator:
    1. Loads an ELF binary using elf_loader
    2. Initializes processor state with instructions in memory
    3. Applies CSR defaults from config file (if provided)
    4. Runs the ITree interpreter until completion or max steps
    5. Outputs final register values and memory contents
*)

(** Alias for Zarith's Z module - must be at the very top before any imports *)
module ZA = Z

open Elf_loader

(** Configuration *)
type config = {
  elf_file : string;
  is_rv64 : bool;
  max_steps : int;
  fuel : int;
  verbose : bool;
  trace : bool;
  csr_config_file : string option;
}

(** Default configuration *)
let default_config = {
  elf_file = "";
  is_rv64 = false;
  max_steps = 2000;
  fuel = 10000000000;
  verbose = false;
  trace = false;
  csr_config_file = None;
}

(** Parse command line arguments *)
let parse_args () =
  let config = ref default_config in
  let specs = [
    ("--rv32", Arg.Unit (fun () -> config := { !config with is_rv64 = false }),
     "Use RV32I mode (default)");
    ("--rv64", Arg.Unit (fun () -> config := { !config with is_rv64 = true }),
     "Use RV64I mode");
    ("--max-steps", Arg.Int (fun n -> config := { !config with max_steps = n }),
     "Maximum execution steps (default: 100000)");
    ("--fuel", Arg.Int (fun n -> config := { !config with fuel = n }),
     "ITree fuel (default: 1000000)");
    ("--verbose", Arg.Unit (fun () -> config := { !config with verbose = true }),
     "Enable verbose output");
    ("-v", Arg.Unit (fun () -> config := { !config with verbose = true }),
     "Enable verbose output");
    ("--trace", Arg.Unit (fun () -> config := { !config with trace = true }),
     "Trace instruction execution (print each instruction)");
    ("-t", Arg.Unit (fun () -> config := { !config with trace = true }),
     "Trace instruction execution");
    ("--csr-config", Arg.String (fun s -> config := { !config with csr_config_file = Some s }),
     "CSR configuration file with default register values");
  ] in
  let anon_fun s = config := { !config with elf_file = s } in
  let usage = "Usage: riscv_sim <elf_file> [options]" in
  Arg.parse specs anon_fun usage;
  if !config.elf_file = "" then begin
    Arg.usage specs usage;
    exit 1
  end;
  !config

(** Register ABI names *)
let reg_names = [|
  "zero"; "ra"; "sp"; "gp"; "tp"; "t0"; "t1"; "t2";
  "s0"; "s1"; "a0"; "a1"; "a2"; "a3"; "a4"; "a5";
  "a6"; "a7"; "s2"; "s3"; "s4"; "s5"; "s6"; "s7";
  "s8"; "s9"; "s10"; "s11"; "t3"; "t4"; "t5"; "t6"
|]

(** CSR name to address mapping (using standard RISC-V CSR addresses) *)
let csr_name_to_addr = [
  (* Machine-level CSRs *)
  ("mstatus", 0x300);
  ("misa", 0x301);
  ("medeleg", 0x302);
  ("mideleg", 0x303);
  ("mie", 0x304);
  ("mtvec", 0x305);
  ("mcounteren", 0x306);
  ("mscratch", 0x340);
  ("mepc", 0x341);
  ("mcause", 0x342);
  ("mtval", 0x343);
  ("mip", 0x344);
  ("mcycle", 0xB00);
  ("minstret", 0xB02);
  ("mhpmcounter3", 0xB03);
  ("mcycleh", 0xB80);
  ("minstreth", 0xB82);
  (* Supervisor-level CSRs *)
  ("sstatus", 0x100);
  ("sedeleg", 0x102);
  ("sideleg", 0x103);
  ("sie", 0x104);
  ("stvec", 0x105);
  ("scounteren", 0x106);
  ("sscratch", 0x140);
  ("sepc", 0x141);
  ("scause", 0x142);
  ("stval", 0x143);
  ("sip", 0x144);
  ("satp", 0x180);
  (* User-level CSRs *)
  ("ustatus", 0x000);
  ("uie", 0x004);
  ("utvec", 0x005);
  ("uscratch", 0x040);
  ("uepc", 0x041);
  ("ucause", 0x042);
  ("utval", 0x043);
  ("uip", 0x044);
  ("fflags", 0x001);
  ("frm", 0x002);
  ("fcsr", 0x003);
  ("cycle", 0xC00);
  ("time", 0xC01);
  ("instret", 0xC02);
  ("cycleh", 0xC80);
  ("timeh", 0xC81);
  ("instreth", 0xC82);
]

(** Type for CSR configuration entries *)
type csr_config_entry = {
  csr_addr : int;
  csr_value : int;
}

(** Parse a hex or decimal integer string *)
let parse_int_value s =
  let s = String.trim s in
  if String.length s >= 2 && String.sub s 0 2 = "0x" then
    int_of_string s
  else if String.length s >= 2 && String.sub s 0 2 = "0X" then
    int_of_string s
  else
    int_of_string s

(** Parse a CSR configuration file
    Format:
      # Comment lines start with #
      csr_name = value
      # or use hex address directly
      0x300 = 0x1800
*)
let parse_csr_config_file filename =
  let ic = open_in filename in
  let entries = ref [] in
  begin
    try
      while true do
        let line = input_line ic in
        let line = String.trim line in
        (* Skip empty lines and comments *)
        if String.length line > 0 && line.[0] <> '#' then begin
          (* Parse "name = value" or "addr = value" *)
          match String.split_on_char '=' line with
          | [name_str; value_str] ->
            let name = String.trim name_str in
            let value = parse_int_value value_str in
            (* Try to find CSR by name first, then try as hex address *)
            let addr =
              try
                List.assoc (String.lowercase_ascii name) csr_name_to_addr
              with Not_found ->
                (* Try parsing as hex/decimal address *)
                parse_int_value name
            in
            entries := { csr_addr = addr; csr_value = value } :: !entries
          | _ ->
            Printf.eprintf "Warning: Ignoring malformed CSR config line: %s\n" line
        end
      done
    with End_of_file -> ()
  end;
  close_in ic;
  List.rev !entries

(** Helper to create mask for given width (int).
    Uses Zarith ZA module. *)
let make_mask width =
  ZA.pred (ZA.shift_left ZA.one width)

(** Convert width from ZA.t to int *)
let width_to_int (w : 'a) : int =
  ZA.to_int (Obj.magic w)

(** Convert Obj.t to ZA.t for internal operations *)
let to_z (v : Obj.t) : ZA.t = Obj.magic v

(** Convert ZA.t back to Obj.t *)
let of_z (v : ZA.t) : Obj.t = Obj.magic v

(** Create a Z mask for given width (ZA.t) *)
let make_z_mask (width : ZA.t) : ZA.t =
  let w = ZA.to_int width in
  ZA.pred (ZA.shift_left ZA.one w)

(** Sign extend a Z value from given width to arbitrary precision *)
let z_sign_extend (width : int) (v : ZA.t) : ZA.t =
  if ZA.testbit v (width - 1) then
    (* Negative: set all upper bits to 1 by OR-ing with inverted mask *)
    ZA.logor v (ZA.lognot (ZA.pred (ZA.shift_left ZA.one width)))
  else
    (* Positive: just mask to width (upper bits already 0 in Z) *)
    ZA.logand v (ZA.pred (ZA.shift_left ZA.one width))

(** BitVec instance using Zarith Z for all operations.
    This provides arbitrary precision arithmetic, supporting:
    - Full 64-bit values (INT64_MIN, etc.)
    - 128-bit multiplication for mulh/mulhsu/mulhu *)
let int_bitvec : Data.coq_BitVec = {
  Data.sign_extend = (fun from_width _to_width v ->
    let w = ZA.to_int from_width in
    let z = to_z v in
    of_z (z_sign_extend w z));

  bv_add = (fun width a b ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.add (to_z a) (to_z b)) mask));

  bv_sub = (fun width a b ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.sub (to_z a) (to_z b)) mask));

  bv_and = (fun width a b ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.logand (to_z a) (to_z b)) mask));

  bv_or = (fun width a b ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.logor (to_z a) (to_z b)) mask));

  bv_xor = (fun width a b ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.logxor (to_z a) (to_z b)) mask));

  bv_not = (fun width a ->
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.lognot (to_z a)) mask));

  zero_extend = (fun from_width _to_width v ->
    (* Zero extension: just mask to original width (upper bits already 0) *)
    let mask = make_z_mask from_width in
    of_z (ZA.logand (to_z v) mask));

  bv_slt = (fun width a b ->
    (* Signed less than - returns 1 or 0 *)
    let w = ZA.to_int width in
    let a_signed = z_sign_extend w (to_z a) in
    let b_signed = z_sign_extend w (to_z b) in
    of_z (if ZA.compare a_signed b_signed < 0 then ZA.one else ZA.zero));

  bv_sltu = (fun width a b ->
    (* Unsigned less than - returns 1 or 0 *)
    let mask = make_z_mask width in
    let a_u = ZA.logand (to_z a) mask in
    let b_u = ZA.logand (to_z b) mask in
    of_z (if ZA.compare a_u b_u < 0 then ZA.one else ZA.zero));

  bv_shiftl = (fun width a b ->
    let mask = make_z_mask width in
    let shift = ZA.to_int (to_z b) in
    of_z (ZA.logand (ZA.shift_left (to_z a) shift) mask));

  bv_shiftr = (fun width a b ->
    (* Logical shift right - treat as unsigned *)
    let mask = make_z_mask width in
    let a_u = ZA.logand (to_z a) mask in
    let shift = ZA.to_int (to_z b) in
    of_z (ZA.shift_right a_u shift));

  bv_ashiftr = (fun width a b ->
    (* Arithmetic shift right - preserves sign *)
    let w = ZA.to_int width in
    let a_signed = z_sign_extend w (to_z a) in
    let shift = ZA.to_int (to_z b) in
    let result = ZA.shift_right a_signed shift in
    (* Mask to width *)
    let mask = make_z_mask width in
    of_z (ZA.logand result mask));

  bv_equal = (fun width a b ->
    let mask = make_z_mask width in
    let a_m = ZA.logand (to_z a) mask in
    let b_m = ZA.logand (to_z b) mask in
    ZA.equal a_m b_m);

  bv_lt = (fun width a b ->
    (* Signed less than - returns bool *)
    let w = ZA.to_int width in
    let a_signed = z_sign_extend w (to_z a) in
    let b_signed = z_sign_extend w (to_z b) in
    ZA.compare a_signed b_signed < 0);

  bv_ltu = (fun width a b ->
    (* Unsigned less than - returns bool *)
    let mask = make_z_mask width in
    let a_u = ZA.logand (to_z a) mask in
    let b_u = ZA.logand (to_z b) mask in
    ZA.compare a_u b_u < 0);

  bv_concat = (fun w1 w2 w_total a b ->
    let w1_int = ZA.to_int w1 in
    let w2_int = ZA.to_int w2 in
    let w_total_int = ZA.to_int w_total in
    let mask1 = ZA.pred (ZA.shift_left ZA.one w1_int) in
    let mask2 = ZA.pred (ZA.shift_left ZA.one w2_int) in
    let a_m = ZA.logand (to_z a) mask1 in
    let b_m = ZA.logand (to_z b) mask2 in
    let result = ZA.logor (ZA.shift_left a_m w2_int) b_m in
    (* For RV64 lui/auipc: when w_total=64 and data fits in 32 bits, sign-extend from bit 31 *)
    if w_total_int >= 64 && (w1_int + w2_int) <= 32 then begin
      let sign_bit = ZA.shift_left ZA.one 31 in
      if not (ZA.equal (ZA.logand result sign_bit) ZA.zero) then
        (* Sign extend: set bits [63:32] to 1 *)
        of_z (ZA.logor result (ZA.shift_left (ZA.pred (ZA.shift_left ZA.one 32)) 32))
      else
        of_z result
    end
    else
      let mask_total = ZA.pred (ZA.shift_left ZA.one w_total_int) in
      of_z (ZA.logand result mask_total));

  coq_Z_to_bv = (fun width z ->
    let mask = make_z_mask width in
    of_z (ZA.logand z mask));

  bv_to_Z = (fun _ v -> to_z v);

  bv_to_N = (fun _ v -> to_z v);

  bv_extract = (fun _n lo len v ->
    let mask = make_z_mask len in
    let lo_int = ZA.to_int lo in
    of_z (ZA.logand (ZA.shift_right (to_z v) lo_int) mask));

  bv_test_bit = (fun _n v idx ->
    ZA.testbit (to_z v) (ZA.to_int idx));

  bv_mul = (fun width a b ->
    (* ZA.mul supports arbitrary precision - enables 128-bit multiplication *)
    let mask = make_z_mask width in
    of_z (ZA.logand (ZA.mul (to_z a) (to_z b)) mask));

  bv_divu = (fun width a b ->
    let mask = make_z_mask width in
    let a_u = ZA.logand (to_z a) mask in
    let b_u = ZA.logand (to_z b) mask in
    if ZA.equal b_u ZA.zero then
      of_z mask  (* Division by zero returns all 1s *)
    else
      of_z (ZA.div a_u b_u));

  bv_modu = (fun width a b ->
    let mask = make_z_mask width in
    let a_u = ZA.logand (to_z a) mask in
    let b_u = ZA.logand (to_z b) mask in
    if ZA.equal b_u ZA.zero then
      of_z a_u  (* Modulo by zero returns dividend *)
    else
      of_z (ZA.rem a_u b_u));

  bv_quots = (fun width a b ->
    (* Signed division *)
    let w = ZA.to_int width in
    let mask = make_z_mask width in
    let a_signed = z_sign_extend w (to_z a) in
    let b_signed = z_sign_extend w (to_z b) in
    if ZA.equal b_signed ZA.zero then
      of_z mask  (* Division by zero returns all 1s (-1 in two's complement) *)
    else
      let result = ZA.div a_signed b_signed in
      of_z (ZA.logand result mask));

  bv_rems = (fun width a b ->
    (* Signed remainder *)
    let w = ZA.to_int width in
    let mask = make_z_mask width in
    let a_signed = z_sign_extend w (to_z a) in
    let b_signed = z_sign_extend w (to_z b) in
    if ZA.equal b_signed ZA.zero then
      of_z (ZA.logand (to_z a) mask)  (* Remainder by zero returns dividend *)
    else
      let result = ZA.rem a_signed b_signed in
      of_z (ZA.logand result mask));
}

(** Module alias for extracted state *)
module State32 = RV32I.RV32I_interp.Coq_state_mod
module State64 = RV64I.RV64I_interp.Coq_state_mod

(* For compatibility, keep State as alias to State32 *)
module State = State32

(** Apply a single CSR configuration entry to the state *)
let apply_csr_entry (s : State.state) (entry : csr_config_entry) : State.state =
  let addr = ZA.of_int entry.csr_addr in
  let value = Obj.magic entry.csr_value in
  (* Use the vec_interpreter's write_csr which handles mstatus/satp specially *)
  RV32I.RV32I_interp.Coq_vec_interp.write_csr addr value s

(** Apply CSR configuration entries to the state *)
let apply_csr_config (entries : csr_config_entry list) (state : State.state) : State.state =
  List.fold_left apply_csr_entry state entries

(** Create initial state *)
let make_initial_state ~(pc : int) : State.state =
  State.initial_regs
    (Obj.magic pc)           (* pc *)
    (Obj.magic pc)           (* next_pc *)
    (fun _ -> Obj.magic 0)   (* gp_regs init function *)
    (Obj.magic 0)            (* zero register *)
    (Obj.magic 0)            (* satp *)
    (Obj.magic 0)            (* mstatus *)
    (ZA.of_int 3)            (* priv = machine mode (3) *)

(** Write a word to memory *)
let write_word_to_state (state : State.state) (addr : int) (value : int) : State.state =
  RV32I.RV32I_interp.Coq_vec_interp.write_word (ZA.of_int addr) (Obj.magic value) state

(** Get register value from state *)
let get_reg (state : State.state) (idx : int) : int =
  let gp_regs = State.gp_regs state in
  let fin_idx = Fin.of_nat_lt idx RV32I.RISCV32.num_regs in
  Obj.magic (Base.lookup_total (Vector0.vector_lookup_total RV32I.RISCV32.num_regs) fin_idx gp_regs)

(** Get PC value from state *)
let get_pc (state : State.state) : int =
  Obj.magic (State.pc state)

(** Convert int to unsigned Int64 for proper display *)
let to_unsigned_int64 (v : int) : int64 =
  if v >= 0 then Int64.of_int v
  else Int64.add (Int64.of_int v) 0x100000000L

(** Print all register values *)
let print_registers (state : State.state) =
  Printf.printf "\n=== Registers ===\n";
  Printf.printf "pc  = 0x%08Lx\n" (to_unsigned_int64 (get_pc state));
  for i = 0 to 31 do
    let value = get_reg state i in
    Printf.printf "x%-2d (%-4s) = 0x%08Lx (%Ld)\n" i reg_names.(i)
      (to_unsigned_int64 value) (to_unsigned_int64 value)
  done

(** Get memory as list using extracted map_to_list *)
let memory_to_list memory =
  (* Create MapFold instance by wrapping gmap_fold *)
  let fold_inst : (ZA.t, _, _) Fin_maps.coq_MapFold =
    fun _ f init m -> Gmap.gmap_fold BinInt.Z.eq_dec Countable.coq_Z_countable f init m in
  let entries : (ZA.t * Obj.t) list = Obj.magic (Fin_maps.map_to_list fold_inst memory) in
  List.map (fun (addr, v) -> (ZA.to_int addr, (Obj.magic v : int))) entries

(** Print memory as 32-bit words at 4-byte aligned addresses *)
let print_memory state =
  let memory = State.memory state in
  let entries = memory_to_list memory in
  (* Only keep word-aligned addresses (addr % 4 == 0) - these contain the actual word values *)
  let entries = List.filter (fun (addr, _) -> addr mod 4 = 0) entries in
  let entries = List.sort (fun (a, _) (b, _) -> compare a b) entries in
  Printf.printf "\n=== Memory (%d words) ===\n" (List.length entries);
  List.iter (fun (addr, value) ->
    Printf.printf "0x%08Lx: %08Lx\n" (to_unsigned_int64 addr) (to_unsigned_int64 value)
  ) entries

(** Check if memory has byte at address *)
let has_byte_at (state : State.state) (addr : int) : bool =
  let memory = State.memory state in
  match Gmap.gmap_lookup BinInt.Z.eq_dec Countable.coq_Z_countable (ZA.of_int addr) (Obj.magic memory) with
  | Some _ -> true
  | None -> false

(** Read a single byte from memory - returns raw value stored *)
let read_byte_from_state (state : State.state) (addr : int) : int option =
  let memory = State.memory state in
  match Gmap.gmap_lookup BinInt.Z.eq_dec Countable.coq_Z_countable (ZA.of_int addr) (Obj.magic memory) with
  | Some v -> Some (Obj.magic v : int)
  | None -> None

(** Read a word from memory *)
let read_word_from_state (state : State.state) (addr : int) : int option =
  match RV32I.RV32I_interp.Coq_vec_interp.read_word (ZA.of_int addr) state with
  | Some v -> Some (Obj.magic v)
  | None -> None

(* ========== RV64-specific functions ========== *)

(** Apply a single CSR configuration entry to RV64 state *)
let apply_csr_entry64 (s : State64.state) (entry : csr_config_entry) : State64.state =
  let addr = ZA.of_int entry.csr_addr in
  let value = Obj.magic entry.csr_value in
  RV64I.RV64I_interp.Coq_vec_interp.write_csr addr value s

(** Apply CSR configuration entries to RV64 state *)
let apply_csr_config64 (entries : csr_config_entry list) (state : State64.state) : State64.state =
  List.fold_left apply_csr_entry64 state entries

(** Create initial RV64 state *)
let make_initial_state64 ~(pc : int) : State64.state =
  (* Note: Even for RV64, the state stores int values because the memory
     and gmap structures use int for indexing. The bitvector operations
     handle 64-bit arithmetic via Int64 when width >= 64. *)
  State64.initial_regs
    (Obj.magic pc)           (* pc *)
    (Obj.magic pc)           (* next_pc *)
    (fun _ -> Obj.magic 0)   (* gp_regs init function *)
    (Obj.magic 0)            (* zero register *)
    (Obj.magic 0)            (* satp *)
    (Obj.magic 0)            (* mstatus *)
    (ZA.of_int 3)            (* priv = machine mode (3) *)

(** Write a word to RV64 memory *)
let write_word_to_state64 (state : State64.state) (addr : int) (value : int) : State64.state =
  RV64I.RV64I_interp.Coq_vec_interp.write_word (ZA.of_int addr) (Obj.magic value) state

(** Get register value from RV64 state *)
let get_reg64 (state : State64.state) (idx : int) : int =
  let gp_regs = State64.gp_regs state in
  let fin_idx = Fin.of_nat_lt idx RV64I.RISCV64.num_regs in
  Obj.magic (Base.lookup_total (Vector0.vector_lookup_total RV64I.RISCV64.num_regs) fin_idx gp_regs)

(** Get PC value from RV64 state *)
let get_pc64 (state : State64.state) : int =
  Obj.magic (State64.pc state)

(** Get privilege mode from RV64 state *)
let get_priv64 (state : State64.state) : int =
  Obj.magic (State64.priv state)

(** Print all RV64 register values *)
let print_registers64 (state : State64.state) =
  Printf.printf "\n=== Registers (RV64) ===\n";
  Printf.printf "pc  = 0x%016Lx\n" (Int64.of_int (get_pc64 state));
  for i = 0 to 31 do
    let value = get_reg64 state i in
    Printf.printf "x%-2d (%-4s) = 0x%016Lx (%Ld)\n" i reg_names.(i)
      (Int64.of_int value) (Int64.of_int value)
  done

(** Print RV64 memory *)
let print_memory64 state =
  let memory = State64.memory state in
  let entries = memory_to_list memory in
  let entries = List.filter (fun (addr, _) -> addr mod 8 = 0) entries in
  let entries = List.sort (fun (a, _) (b, _) -> compare a b) entries in
  Printf.printf "\n=== Memory (%d doublewords) ===\n" (List.length entries);
  List.iter (fun (addr, value) ->
    Printf.printf "0x%016Lx: %016Lx\n" (Int64.of_int addr) (Int64.of_int value)
  ) entries

(** Check if RV64 memory has byte at address *)
let has_byte_at64 (state : State64.state) (addr : int) : bool =
  let memory = State64.memory state in
  match Gmap.gmap_lookup BinInt.Z.eq_dec Countable.coq_Z_countable (ZA.of_int addr) (Obj.magic memory) with
  | Some _ -> true
  | None -> false

(** Read a word from RV64 memory *)
let read_word_from_state64 (state : State64.state) (addr : int) : int option =
  match RV64I.RV64I_interp.Coq_vec_interp.read_word (ZA.of_int addr) state with
  | Some v -> Some (Obj.magic v)
  | None -> None

(** Floating-point register names *)
let fp_reg_names = [|
  "ft0"; "ft1"; "ft2"; "ft3"; "ft4"; "ft5"; "ft6"; "ft7";
  "fs0"; "fs1"; "fa0"; "fa1"; "fa2"; "fa3"; "fa4"; "fa5";
  "fa6"; "fa7"; "fs2"; "fs3"; "fs4"; "fs5"; "fs6"; "fs7";
  "fs8"; "fs9"; "fs10"; "fs11"; "ft8"; "ft9"; "ft10"; "ft11"
|]

(** Disassemble instruction to string *)
let disassemble (inst : int) : string =
  let opcode = inst land 0x7F in
  let rd = (inst lsr 7) land 0x1F in
  let funct3 = (inst lsr 12) land 0x7 in
  let rs1 = (inst lsr 15) land 0x1F in
  let rs2 = (inst lsr 20) land 0x1F in
  let funct7 = (inst lsr 25) land 0x7F in
  let imm_i = (inst lsr 20) land 0xFFF in
  let imm_i_signed = if imm_i land 0x800 <> 0 then imm_i - 0x1000 else imm_i in
  let imm_s = ((inst lsr 25) land 0x7F) lsl 5 lor ((inst lsr 7) land 0x1F) in
  let imm_s_signed = if imm_s land 0x800 <> 0 then imm_s - 0x1000 else imm_s in
  let imm_b =
    (((inst lsr 31) land 1) lsl 12) lor
    (((inst lsr 7) land 1) lsl 11) lor
    (((inst lsr 25) land 0x3F) lsl 5) lor
    (((inst lsr 8) land 0xF) lsl 1) in
  let imm_b_signed = if imm_b land 0x1000 <> 0 then imm_b - 0x2000 else imm_b in
  let imm_u = inst land 0xFFFFF000 in
  let imm_j =
    (((inst lsr 31) land 1) lsl 20) lor
    (((inst lsr 12) land 0xFF) lsl 12) lor
    (((inst lsr 20) land 1) lsl 11) lor
    (((inst lsr 21) land 0x3FF) lsl 1) in
  let imm_j_signed = if imm_j land 0x100000 <> 0 then imm_j - 0x200000 else imm_j in
  let csr_addr = (inst lsr 20) land 0xFFF in
  let rs3 = (inst lsr 27) land 0x1F in
  let r n = reg_names.(n) in
  let f n = fp_reg_names.(n) in
  match opcode with
  | 0x37 -> Printf.sprintf "lui     %s, 0x%x" (r rd) (imm_u lsr 12)
  | 0x17 -> Printf.sprintf "auipc   %s, 0x%x" (r rd) (imm_u lsr 12)
  | 0x6F -> Printf.sprintf "jal     %s, %d" (r rd) imm_j_signed
  | 0x67 -> Printf.sprintf "jalr    %s, %s, %d" (r rd) (r rs1) imm_i_signed
  | 0x63 -> (* Branch *)
    (match funct3 with
     | 0 -> Printf.sprintf "beq     %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | 1 -> Printf.sprintf "bne     %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | 4 -> Printf.sprintf "blt     %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | 5 -> Printf.sprintf "bge     %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | 6 -> Printf.sprintf "bltu    %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | 7 -> Printf.sprintf "bgeu    %s, %s, %d" (r rs1) (r rs2) imm_b_signed
     | _ -> Printf.sprintf "branch? funct3=%d" funct3)
  | 0x03 -> (* Load *)
    (match funct3 with
     | 0 -> Printf.sprintf "lb      %s, %d(%s)" (r rd) imm_i_signed (r rs1)
     | 1 -> Printf.sprintf "lh      %s, %d(%s)" (r rd) imm_i_signed (r rs1)
     | 2 -> Printf.sprintf "lw      %s, %d(%s)" (r rd) imm_i_signed (r rs1)
     | 4 -> Printf.sprintf "lbu     %s, %d(%s)" (r rd) imm_i_signed (r rs1)
     | 5 -> Printf.sprintf "lhu     %s, %d(%s)" (r rd) imm_i_signed (r rs1)
     | _ -> Printf.sprintf "load?   funct3=%d" funct3)
  | 0x23 -> (* Store *)
    (match funct3 with
     | 0 -> Printf.sprintf "sb      %s, %d(%s)" (r rs2) imm_s_signed (r rs1)
     | 1 -> Printf.sprintf "sh      %s, %d(%s)" (r rs2) imm_s_signed (r rs1)
     | 2 -> Printf.sprintf "sw      %s, %d(%s)" (r rs2) imm_s_signed (r rs1)
     | _ -> Printf.sprintf "store?  funct3=%d" funct3)
  | 0x13 -> (* OP-IMM *)
    (match funct3 with
     | 0 -> Printf.sprintf "addi    %s, %s, %d" (r rd) (r rs1) imm_i_signed
     | 1 -> Printf.sprintf "slli    %s, %s, %d" (r rd) (r rs1) (imm_i land 0x1F)
     | 2 -> Printf.sprintf "slti    %s, %s, %d" (r rd) (r rs1) imm_i_signed
     | 3 -> Printf.sprintf "sltiu   %s, %s, %d" (r rd) (r rs1) imm_i
     | 4 -> Printf.sprintf "xori    %s, %s, %d" (r rd) (r rs1) imm_i_signed
     | 5 ->
       if funct7 land 0x20 <> 0 then
         Printf.sprintf "srai    %s, %s, %d" (r rd) (r rs1) (imm_i land 0x1F)
       else
         Printf.sprintf "srli    %s, %s, %d" (r rd) (r rs1) (imm_i land 0x1F)
     | 6 -> Printf.sprintf "ori     %s, %s, %d" (r rd) (r rs1) imm_i_signed
     | 7 -> Printf.sprintf "andi    %s, %s, %d" (r rd) (r rs1) imm_i_signed
     | _ -> Printf.sprintf "op-imm? funct3=%d" funct3)
  | 0x33 -> (* OP *)
    (match (funct7, funct3) with
     | (0x00, 0) -> Printf.sprintf "add     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x20, 0) -> Printf.sprintf "sub     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 1) -> Printf.sprintf "sll     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 2) -> Printf.sprintf "slt     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 3) -> Printf.sprintf "sltu    %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 4) -> Printf.sprintf "xor     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 5) -> Printf.sprintf "srl     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x20, 5) -> Printf.sprintf "sra     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 6) -> Printf.sprintf "or      %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x00, 7) -> Printf.sprintf "and     %s, %s, %s" (r rd) (r rs1) (r rs2)
     (* M extension *)
     | (0x01, 0) -> Printf.sprintf "mul     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 1) -> Printf.sprintf "mulh    %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 2) -> Printf.sprintf "mulhsu  %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 3) -> Printf.sprintf "mulhu   %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 4) -> Printf.sprintf "div     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 5) -> Printf.sprintf "divu    %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 6) -> Printf.sprintf "rem     %s, %s, %s" (r rd) (r rs1) (r rs2)
     | (0x01, 7) -> Printf.sprintf "remu    %s, %s, %s" (r rd) (r rs1) (r rs2)
     | _ -> Printf.sprintf "op?     funct7=0x%x funct3=%d" funct7 funct3)
  | 0x0F -> (* MISC-MEM *)
    (match funct3 with
     | 0 -> "fence"
     | 1 -> "fence.i"
     | _ -> Printf.sprintf "fence?  funct3=%d" funct3)
  | 0x73 -> (* SYSTEM *)
    (match funct3 with
     | 0 ->
       if imm_i = 0 then "ecall"
       else if imm_i = 1 then "ebreak"
       else if imm_i = 0x302 then "mret"
       else if imm_i = 0x102 then "sret"
       else if imm_i = 0x002 then "uret"
       else if imm_i = 0x105 then "wfi"
       else Printf.sprintf "system? imm=0x%x" imm_i
     | 1 -> Printf.sprintf "csrrw   %s, 0x%03x, %s" (r rd) csr_addr (r rs1)
     | 2 -> Printf.sprintf "csrrs   %s, 0x%03x, %s" (r rd) csr_addr (r rs1)
     | 3 -> Printf.sprintf "csrrc   %s, 0x%03x, %s" (r rd) csr_addr (r rs1)
     | 5 -> Printf.sprintf "csrrwi  %s, 0x%03x, %d" (r rd) csr_addr rs1
     | 6 -> Printf.sprintf "csrrsi  %s, 0x%03x, %d" (r rd) csr_addr rs1
     | 7 -> Printf.sprintf "csrrci  %s, 0x%03x, %d" (r rd) csr_addr rs1
     | _ -> Printf.sprintf "system? funct3=%d" funct3)
  | 0x2F -> (* AMO *)
    let funct5 = funct7 lsr 2 in
    (match funct5 with
     | 0x02 -> Printf.sprintf "lr.w    %s, (%s)" (r rd) (r rs1)
     | 0x03 -> Printf.sprintf "sc.w    %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x01 -> Printf.sprintf "amoswap.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x00 -> Printf.sprintf "amoadd.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x04 -> Printf.sprintf "amoxor.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x0C -> Printf.sprintf "amoand.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x08 -> Printf.sprintf "amoor.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x10 -> Printf.sprintf "amomin.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x14 -> Printf.sprintf "amomax.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x18 -> Printf.sprintf "amominu.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | 0x1C -> Printf.sprintf "amomaxu.w %s, %s, (%s)" (r rd) (r rs2) (r rs1)
     | _ -> Printf.sprintf "amo?    funct5=0x%x" funct5)
  | 0x07 -> (* LOAD-FP *)
    (match funct3 with
     | 2 -> Printf.sprintf "flw     %s, %d(%s)" (f rd) imm_i_signed (r rs1)
     | 3 -> Printf.sprintf "fld     %s, %d(%s)" (f rd) imm_i_signed (r rs1)
     | _ -> Printf.sprintf "load-fp? funct3=%d" funct3)
  | 0x27 -> (* STORE-FP *)
    (match funct3 with
     | 2 -> Printf.sprintf "fsw     %s, %d(%s)" (f rs2) imm_s_signed (r rs1)
     | 3 -> Printf.sprintf "fsd     %s, %d(%s)" (f rs2) imm_s_signed (r rs1)
     | _ -> Printf.sprintf "store-fp? funct3=%d" funct3)
  | 0x43 -> (* FMADD.S/D *)
    Printf.sprintf "fmadd   %s, %s, %s, %s" (f rd) (f rs1) (f rs2) (f rs3)
  | 0x47 -> (* FMSUB.S/D *)
    Printf.sprintf "fmsub   %s, %s, %s, %s" (f rd) (f rs1) (f rs2) (f rs3)
  | 0x4B -> (* FNMSUB.S/D *)
    Printf.sprintf "fnmsub  %s, %s, %s, %s" (f rd) (f rs1) (f rs2) (f rs3)
  | 0x4F -> (* FNMADD.S/D *)
    Printf.sprintf "fnmadd  %s, %s, %s, %s" (f rd) (f rs1) (f rs2) (f rs3)
  | 0x53 -> (* OP-FP *)
    (match funct7 with
     | 0x00 -> Printf.sprintf "fadd.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x01 -> Printf.sprintf "fadd.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x04 -> Printf.sprintf "fsub.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x05 -> Printf.sprintf "fsub.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x08 -> Printf.sprintf "fmul.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x09 -> Printf.sprintf "fmul.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x0C -> Printf.sprintf "fdiv.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x0D -> Printf.sprintf "fdiv.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
     | 0x2C -> Printf.sprintf "fsqrt.s %s, %s" (f rd) (f rs1)
     | 0x2D -> Printf.sprintf "fsqrt.d %s, %s" (f rd) (f rs1)
     | 0x10 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fsgnj.s %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "fsgnjn.s %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 2 -> Printf.sprintf "fsgnjx.s %s, %s, %s" (f rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fsgnj.s? funct3=%d" funct3)
     | 0x11 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fsgnj.d %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "fsgnjn.d %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 2 -> Printf.sprintf "fsgnjx.d %s, %s, %s" (f rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fsgnj.d? funct3=%d" funct3)
     | 0x14 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fmin.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "fmax.s  %s, %s, %s" (f rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fminmax.s? funct3=%d" funct3)
     | 0x15 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fmin.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "fmax.d  %s, %s, %s" (f rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fminmax.d? funct3=%d" funct3)
     | 0x60 ->
       (match rs2 with
        | 0 -> Printf.sprintf "fcvt.w.s %s, %s" (r rd) (f rs1)
        | 1 -> Printf.sprintf "fcvt.wu.s %s, %s" (r rd) (f rs1)
        | _ -> Printf.sprintf "fcvt.?.s funct3=%d" rs2)
     | 0x61 ->
       (match rs2 with
        | 0 -> Printf.sprintf "fcvt.w.d %s, %s" (r rd) (f rs1)
        | 1 -> Printf.sprintf "fcvt.wu.d %s, %s" (r rd) (f rs1)
        | _ -> Printf.sprintf "fcvt.?.d funct3=%d" rs2)
     | 0x68 ->
       (match rs2 with
        | 0 -> Printf.sprintf "fcvt.s.w %s, %s" (f rd) (r rs1)
        | 1 -> Printf.sprintf "fcvt.s.wu %s, %s" (f rd) (r rs1)
        | _ -> Printf.sprintf "fcvt.s.? funct3=%d" rs2)
     | 0x69 ->
       (match rs2 with
        | 0 -> Printf.sprintf "fcvt.d.w %s, %s" (f rd) (r rs1)
        | 1 -> Printf.sprintf "fcvt.d.wu %s, %s" (f rd) (r rs1)
        | _ -> Printf.sprintf "fcvt.d.? funct3=%d" rs2)
     | 0x70 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fmv.x.w %s, %s" (r rd) (f rs1)
        | 1 -> Printf.sprintf "fclass.s %s, %s" (r rd) (f rs1)
        | _ -> Printf.sprintf "fmv/class.s? funct3=%d" funct3)
     | 0x71 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fmv.x.d %s, %s" (r rd) (f rs1)
        | 1 -> Printf.sprintf "fclass.d %s, %s" (r rd) (f rs1)
        | _ -> Printf.sprintf "fmv/class.d? funct3=%d" funct3)
     | 0x78 -> Printf.sprintf "fmv.w.x %s, %s" (f rd) (r rs1)
     | 0x79 -> Printf.sprintf "fmv.d.x %s, %s" (f rd) (r rs1)
     | 0x50 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fle.s   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "flt.s   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | 2 -> Printf.sprintf "feq.s   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fcmp.s? funct3=%d" funct3)
     | 0x51 ->
       (match funct3 with
        | 0 -> Printf.sprintf "fle.d   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | 1 -> Printf.sprintf "flt.d   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | 2 -> Printf.sprintf "feq.d   %s, %s, %s" (r rd) (f rs1) (f rs2)
        | _ -> Printf.sprintf "fcmp.d? funct3=%d" funct3)
     | 0x20 -> Printf.sprintf "fcvt.s.d %s, %s" (f rd) (f rs1)
     | 0x21 -> Printf.sprintf "fcvt.d.s %s, %s" (f rd) (f rs1)
     | _ -> Printf.sprintf "op-fp?  funct7=0x%02x" funct7)
  | _ -> Printf.sprintf "???     opcode=0x%02x" opcode

(** Convert privilege level to string *)
let priv_to_string = function
  | 0 -> "U"  (* User *)
  | 1 -> "S"  (* Supervisor *)
  | 3 -> "M"  (* Machine *)
  | n -> Printf.sprintf "?%d" n

(** Get privilege level from state *)
let get_priv (state : State.state) : int =
  ZA.to_int (State.priv state)

(** Get memory access info for load/store instructions *)
let get_mem_access_info (inst : int) state : string =
  let opcode = inst land 0x7F in
  let rs1 = (inst lsr 15) land 0x1F in
  let rs2 = (inst lsr 20) land 0x1F in
  let funct3 = (inst lsr 12) land 0x7 in
  let imm_i = (inst lsr 20) land 0xFFF in
  let imm_i_signed = if imm_i land 0x800 <> 0 then imm_i - 0x1000 else imm_i in
  let imm_s = ((inst lsr 25) land 0x7F) lsl 5 lor ((inst lsr 7) land 0x1F) in
  let imm_s_signed = if imm_s land 0x800 <> 0 then imm_s - 0x1000 else imm_s in
  let base_val = get_reg state rs1 in
  match opcode with
  | 0x03 -> (* Load: lb, lh, lw, lbu, lhu *)
    let addr = base_val + imm_i_signed in
    let width_name, align_mask = match funct3 with
      | 0 -> "byte", 0 | 1 -> "half", 1 | 2 -> "word", 3
      | 4 -> "ubyte", 0 | 5 -> "uhalf", 1 | _ -> "?", 0 in
    let is_aligned = (addr land align_mask) = 0 in
    let byte0_exists = has_byte_at state addr in
    let byte1_exists = has_byte_at state (addr + 1) in
    (* Show detailed byte info for byte loads *)
    let byte_info = match funct3 with
      | 0 | 4 -> (* lb or lbu - show actual byte value stored *)
        let byte_val = match read_byte_from_state state addr with
          | Some v -> Printf.sprintf "byte@0x%Lx=0x%Lx" (to_unsigned_int64 addr) (to_unsigned_int64 v)
          | None -> "byte=???" in
        " [DEBUG: " ^ byte_val ^ "]"
      | _ -> "" in
    let value = match funct3 with
      | 2 -> (match read_word_from_state state addr with
              | Some v -> Printf.sprintf "0x%08Lx" (to_unsigned_int64 v)
              | None -> "???")
      | _ -> (match read_word_from_state state (addr land (lnot 3)) with
              | Some v -> Printf.sprintf "0x%08Lx" (to_unsigned_int64 v)
              | None -> "???") in
    Printf.sprintf " ; load %s [0x%08Lx] = %s (aligned=%b, bytes@[%b,%b])%s"
      width_name (to_unsigned_int64 addr) value is_aligned byte0_exists byte1_exists byte_info
  | 0x23 -> (* Store: sb, sh, sw *)
    let addr = base_val + imm_s_signed in
    let data = get_reg state rs2 in
    let width_name = match funct3 with
      | 0 -> "byte" | 1 -> "half" | 2 -> "word" | _ -> "?" in
    Printf.sprintf " ; store %s [0x%08Lx] <- 0x%08Lx" width_name (to_unsigned_int64 addr) (to_unsigned_int64 data)
  | 0x07 -> (* Load-FP: flw, fld *)
    let addr = base_val + imm_i_signed in
    Printf.sprintf " ; fload [0x%08Lx]" (to_unsigned_int64 addr)
  | 0x27 -> (* Store-FP: fsw, fsd *)
    let addr = base_val + imm_s_signed in
    Printf.sprintf " ; fstore [0x%08Lx]" (to_unsigned_int64 addr)
  | _ -> ""

(** Trace callback for simulation - called before each step *)
let trace_step (step_num : int) (state : State.state) =
  let pc = get_pc state in
  let priv = get_priv state in
  match read_word_from_state state pc with
  | Some inst ->
    let mem_info = get_mem_access_info inst state in
    Printf.printf "[%5d] %s 0x%08Lx: %08Lx  %s%s\n%!"
      step_num (priv_to_string priv) (to_unsigned_int64 pc) (to_unsigned_int64 inst) (disassemble inst) mem_info
  | None ->
    Printf.printf "[%5d] %s 0x%08Lx: <fetch failed>\n%!"
      step_num (priv_to_string priv) (to_unsigned_int64 pc)

(** Run RV32 simulation with tracing - executes step by step *)
let run_sim_with_trace32 config state =
  Printf.printf "\n=== Execution Trace (RV32) ===\n%!";
  let rec loop step_count current_state =
    if step_count >= config.max_steps then begin
      Printf.printf "Max steps (%d) reached\n" config.max_steps;
      current_state
    end else begin
      (* Print trace info *)
      trace_step step_count current_state;
      (* Execute one step *)
      let exec_itree = RV32I.RV32I_step.try_step int_bitvec in
      let prog = Interpreter.run_risc_program
        (fun _ -> Extract.combined_handler_rv32)
        exec_itree
        current_state in
      match Interpreter.run_itree config.fuel prog with
      | None ->
        Printf.printf "TIMEOUT during step %d\n" step_count;
        current_state
      | Some result ->
        let (new_state, is_done) : Obj.t * bool = Obj.magic result in
        let new_state : State.state = Obj.magic new_state in
        if is_done then begin
          Printf.printf "Simulation stopped (waiting/halted)\n";
          new_state
        end else
          loop (step_count + 1) new_state
    end
  in
  loop 0 state

(** Run RV64 simulation with tracing - executes step by step *)
let run_sim_with_trace64 config state =
  Printf.printf "\n=== Execution Trace (RV64) ===\n%!";
  let rec loop step_count current_state =
    if step_count >= config.max_steps then begin
      Printf.printf "Max steps (%d) reached\n" config.max_steps;
      current_state
    end else begin
      (* Print trace info for RV64 *)
      let pc = get_pc64 current_state in
      let priv = get_priv64 current_state in
      (match read_word_from_state64 current_state pc with
      | Some inst ->
        (* Extract rd, rs1, rs2 from instruction *)
        let rd = (inst lsr 7) land 0x1F in
        let rs1 = (inst lsr 15) land 0x1F in
        let rs2 = (inst lsr 20) land 0x1F in
        let rs1_val = get_reg64 current_state rs1 in
        let rs2_val = get_reg64 current_state rs2 in
        Printf.printf "[%5d] %s 0x%016Lx: %08Lx  %s\n%!"
          step_count (priv_to_string priv) (Int64.of_int pc) (to_unsigned_int64 inst) (disassemble inst);
        Printf.printf "        rs1(x%d)=0x%016Lx rs2(x%d)=0x%016Lx rd=x%d\n%!"
          rs1 (Int64.of_int rs1_val) rs2 (Int64.of_int rs2_val) rd
      | None ->
        Printf.printf "[%5d] %s 0x%016Lx: <fetch failed>\n%!"
          step_count (priv_to_string priv) (Int64.of_int pc));
      (* Execute one step *)
      let exec_itree = RV64I.RV64I_step.try_step int_bitvec in
      let prog = Interpreter.run_risc_program
        (fun _ -> Extract.combined_handler_rv64)
        exec_itree
        current_state in
      (* Get rd before execution to show result after *)
      let rd_before = match read_word_from_state64 current_state pc with
        | Some inst -> (inst lsr 7) land 0x1F
        | None -> 0 in
      match Interpreter.run_itree config.fuel prog with
      | None ->
        Printf.printf "TIMEOUT during step %d\n" step_count;
        current_state
      | Some result ->
        let (new_state, is_done) : Obj.t * bool = Obj.magic result in
        let new_state : State64.state = Obj.magic new_state in
        (* Show rd result after execution *)
        let rd_val = get_reg64 new_state rd_before in
        Printf.printf "        -> rd(x%d)=0x%016Lx\n%!" rd_before (Int64.of_int rd_val);
        if is_done then begin
          Printf.printf "Simulation stopped (waiting/halted)\n";
          new_state
        end else
          loop (step_count + 1) new_state
    end
  in
  loop 0 state

(** Backwards-compatible wrapper *)
let run_sim_with_trace config state = run_sim_with_trace32 config state

(** Run RV32 simulation *)
let run_sim32 config =
  (* Load ELF file *)
  if config.verbose then
    Printf.printf "Loading ELF file: %s\n%!" config.elf_file;

  let (entry, elf_class, instrs) = load_elf config.elf_file in

  (* Check architecture match *)
  let is_elf64 = (elf_class = ELF64) in
  if is_elf64 then
    Printf.printf "Warning: ELF class (ELF64) doesn't match requested mode (RV32)\n";

  Printf.printf "Entry point: 0x%08Lx\n" entry;
  Printf.printf "Loaded %d instructions\n%!" (List.length instrs);

  if config.verbose then begin
    Printf.printf "\nLoaded instructions:\n";
    List.iter (fun (addr, instr) ->
      Printf.printf "  0x%08Lx: 0x%08lx\n" addr instr
    ) instrs
  end;

  let mask_addr x = x land 0xFFFFFFFF in
  let state = make_initial_state ~pc:(mask_addr (Int64.to_int entry)) in

  let state = List.fold_left (fun s (addr, instr) ->
    write_word_to_state s (mask_addr (Int64.to_int addr)) (Int32.to_int instr)
  ) state instrs in

  let state = match config.csr_config_file with
    | Some filename ->
      if config.verbose then
        Printf.printf "Loading CSR config from: %s\n%!" filename;
      let csr_entries = parse_csr_config_file filename in
      if config.verbose then
        List.iter (fun e ->
          Printf.printf "  CSR 0x%03x = 0x%08x\n" e.csr_addr e.csr_value
        ) csr_entries;
      apply_csr_config csr_entries state
    | None -> state
  in

  if config.verbose then begin
    Printf.printf "\nVerifying memory (first 10 word addresses):\n";
    List.iteri (fun i (addr, _) ->
      if i < 10 then begin
        let addr_int = mask_addr (Int64.to_int addr) in
        let has0 = has_byte_at state addr_int in
        let has1 = has_byte_at state (addr_int + 1) in
        let has2 = has_byte_at state (addr_int + 2) in
        let has3 = has_byte_at state (addr_int + 3) in
        Printf.printf "  0x%08Lx: bytes present = [%b, %b, %b, %b]\n"
          addr has0 has1 has2 has3
      end
    ) instrs
  end;

  Printf.printf "Running RV32 for max %d steps with fuel %d...\n%!" config.max_steps config.fuel;

  let final_state =
    if config.trace then
      run_sim_with_trace32 config state
    else begin
      let exec_itree = RV32I.RV32I_step.loop int_bitvec config.max_steps in
      let prog = Interpreter.run_risc_program
        (fun _ -> Extract.combined_handler_rv32)
        exec_itree
        state in
      match Interpreter.run_itree config.fuel prog with
      | None ->
        Printf.printf "TIMEOUT: Simulation did not complete with given fuel\n";
        state
      | Some result ->
        let (final_state, _) : Obj.t * unit = Obj.magic result in
        Obj.magic final_state
    end
  in

  Printf.printf "\nSimulation completed.\n";
  print_registers final_state;
  print_memory final_state;
  0

(** Run RV64 simulation *)
let run_sim64 config =
  (* Load ELF file *)
  if config.verbose then
    Printf.printf "Loading ELF file: %s\n%!" config.elf_file;

  let (entry, elf_class, instrs) = load_elf config.elf_file in

  (* Check architecture match *)
  let is_elf64 = (elf_class = ELF64) in
  if not is_elf64 then
    Printf.printf "Warning: ELF class (ELF32) doesn't match requested mode (RV64)\n";

  Printf.printf "Entry point: 0x%016Lx\n" entry;
  Printf.printf "Loaded %d instructions\n%!" (List.length instrs);

  if config.verbose then begin
    Printf.printf "\nLoaded instructions:\n";
    List.iter (fun (addr, instr) ->
      Printf.printf "  0x%016Lx: 0x%08lx\n" addr instr
    ) instrs
  end;

  let state = make_initial_state64 ~pc:(Int64.to_int entry) in

  let state = List.fold_left (fun s (addr, instr) ->
    write_word_to_state64 s (Int64.to_int addr) (Int32.to_int instr)
  ) state instrs in

  let state = match config.csr_config_file with
    | Some filename ->
      if config.verbose then
        Printf.printf "Loading CSR config from: %s\n%!" filename;
      let csr_entries = parse_csr_config_file filename in
      if config.verbose then
        List.iter (fun e ->
          Printf.printf "  CSR 0x%03x = 0x%08x\n" e.csr_addr e.csr_value
        ) csr_entries;
      apply_csr_config64 csr_entries state
    | None -> state
  in

  if config.verbose then begin
    Printf.printf "\nVerifying memory (first 10 word addresses):\n";
    List.iteri (fun i (addr, _) ->
      if i < 10 then begin
        let addr_int = Int64.to_int addr in
        let has0 = has_byte_at64 state addr_int in
        let has1 = has_byte_at64 state (addr_int + 1) in
        let has2 = has_byte_at64 state (addr_int + 2) in
        let has3 = has_byte_at64 state (addr_int + 3) in
        Printf.printf "  0x%016Lx: bytes present = [%b, %b, %b, %b]\n"
          addr has0 has1 has2 has3
      end
    ) instrs
  end;

  Printf.printf "Running RV64 for max %d steps with fuel %d...\n%!" config.max_steps config.fuel;

  let final_state =
    if config.trace then
      run_sim_with_trace64 config state
    else begin
      let exec_itree = RV64I.RV64I_step.loop int_bitvec config.max_steps in
      let prog = Interpreter.run_risc_program
        (fun _ -> Extract.combined_handler_rv64)
        exec_itree
        state in
      match Interpreter.run_itree config.fuel prog with
      | None ->
        Printf.printf "TIMEOUT: Simulation did not complete with given fuel\n";
        state
      | Some result ->
        let (final_state, _) : Obj.t * unit = Obj.magic result in
        Obj.magic final_state
    end
  in

  Printf.printf "\nSimulation completed.\n";
  print_registers64 final_state;
  print_memory64 final_state;
  0

(** Run simulation - dispatches to RV32 or RV64 based on config *)
let run_sim config =
  if config.is_rv64 then
    run_sim64 config
  else
    run_sim32 config

(** Main entry point *)
let () =
  let config = parse_args () in
  let exit_code = run_sim config in
  exit exit_code
