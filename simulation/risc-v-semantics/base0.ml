open BinInt
open BinNat
open Fin
open RecordSet
open Vector
open Arch
open Base
open Countable
open Data
open Decidable
open Fin0
open Fin_maps
open Gmap
open Numbers
open Register
open Stdpp_impl
open Vector0

module State =
 functor (Coq_a:Coq_config) ->
 struct
  type regidx = Fin.t

  type state = { pc : bv; next_pc : bv; gp_regs : bv t;
                 fp_regs : (regidx, bv) gmap; zero : bv;
                 memory : (Big_int_Z.big_int, bv) gmap; satp : bv;
                 mstatus : bv; priv : Big_int_Z.big_int;
                 reservation : (Big_int_Z.big_int * coq_WIDTH) option;
                 csrs : (Big_int_Z.big_int, bv) gmap }

  (** val pc : state -> bv **)

  let pc s =
    s.pc

  (** val next_pc : state -> bv **)

  let next_pc s =
    s.next_pc

  (** val gp_regs : state -> bv t **)

  let gp_regs s =
    s.gp_regs

  (** val fp_regs : state -> (regidx, bv) gmap **)

  let fp_regs s =
    s.fp_regs

  (** val zero : state -> bv **)

  let zero s =
    s.zero

  (** val memory : state -> (Big_int_Z.big_int, bv) gmap **)

  let memory s =
    s.memory

  (** val satp : state -> bv **)

  let satp s =
    s.satp

  (** val mstatus : state -> bv **)

  let mstatus s =
    s.mstatus

  (** val priv : state -> Big_int_Z.big_int **)

  let priv s =
    s.priv

  (** val reservation : state -> (Big_int_Z.big_int * coq_WIDTH) option **)

  let reservation s =
    s.reservation

  (** val csrs : state -> (Big_int_Z.big_int, bv) gmap **)

  let csrs s =
    s.csrs

  (** val coq_RiscVBaseRegs : (regidx, state, bv) coq_BaseRegisters **)

  let coq_RiscVBaseRegs =
    { get_gp = (fun i s ->
      lookup_total (vector_lookup_total Coq_a.num_regs) i s.gp_regs);
      get_pc = (fun s -> s.pc); get_next_pc = (fun s -> s.next_pc);
      get_zero = (fun s -> s.zero); set_gp = (fun i v s ->
      set (fun s0 -> s0.gp_regs) (fun f ->
        let t0 = fun r -> f r.gp_regs in
        (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = (t0 x);
        fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
        mstatus = x.mstatus; priv = x.priv; reservation = x.reservation;
        csrs = x.csrs })) (fun gps -> vinsert Coq_a.num_regs i v gps) s);
      set_pc = (fun v s ->
      set (fun s0 -> s0.pc) (fun f ->
        let b = fun r -> f r.pc in
        (fun x -> { pc = (b x); next_pc = x.next_pc; gp_regs = x.gp_regs;
        fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
        mstatus = x.mstatus; priv = x.priv; reservation = x.reservation;
        csrs = x.csrs })) (fun _ -> v) s);
      set_next_pc = (fun v s ->
      set (fun s0 -> s0.next_pc) (fun f ->
        let b = fun r -> f r.next_pc in
        (fun x -> { pc = x.pc; next_pc = (b x); gp_regs = x.gp_regs;
        fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
        mstatus = x.mstatus; priv = x.priv; reservation = x.reservation;
        csrs = x.csrs })) (fun _ -> v) s);
      set_zero = (fun v s ->
      set (fun s0 -> s0.zero) (fun f ->
        let b = fun r -> f r.zero in
        (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
        fp_regs = x.fp_regs; zero = (b x); memory = x.memory; satp = x.satp;
        mstatus = x.mstatus; priv = x.priv; reservation = x.reservation;
        csrs = x.csrs })) (fun _ -> v) s);
      get_mem_byte = (fun addr s ->
      lookup (gmap_lookup Z.eq_dec coq_Z_countable) addr s.memory);
      set_mem_byte = (fun addr byte s ->
      set (fun s0 -> s0.memory) (fun f ->
        let g = fun r -> f r.memory in
        (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
        fp_regs = x.fp_regs; zero = x.zero; memory = (g x); satp = x.satp;
        mstatus = x.mstatus; priv = x.priv; reservation = x.reservation;
        csrs = x.csrs })) (fun m ->
        insert (map_insert (gmap_partial_alter Z.eq_dec coq_Z_countable))
          addr byte m)
        s) }

  (** val initial_regs :
      bv -> bv -> (Fin.t -> bv) -> bv -> bv -> bv -> Big_int_Z.big_int ->
      state **)

  let initial_regs pc_init_val next_pc_init_val gp_init_val zero_init_val satp_init_val mstatus_init_val priv_init_val =
    { pc = pc_init_val; next_pc = next_pc_init_val; gp_regs =
      (fun_to_vec Coq_a.num_regs gp_init_val); fp_regs =
      (empty
        (gmap_empty (fin_dec Coq_a.num_regs) (fin_countable Coq_a.num_regs)));
      zero = zero_init_val; memory =
      (empty (gmap_empty Z.eq_dec coq_Z_countable)); satp = satp_init_val;
      mstatus = mstatus_init_val; priv = priv_init_val; reservation = None;
      csrs = (empty (gmap_empty Z.eq_dec coq_Z_countable)) }

  (** val csr_read : Big_int_Z.big_int -> state -> bv option **)

  let csr_read addr s =
    lookup (gmap_lookup Z.eq_dec coq_Z_countable) addr s.csrs

  (** val csr_write : Big_int_Z.big_int -> bv -> state -> state **)

  let csr_write addr val0 s =
    set (fun s0 -> s0.csrs) (fun f ->
      let g = fun r -> f r.csrs in
      (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
      fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
      mstatus = x.mstatus; priv = x.priv; reservation = x.reservation; csrs =
      (g x) })) (fun m ->
      insert (map_insert (gmap_partial_alter Z.eq_dec coq_Z_countable)) addr
        val0 m)
      s

  (** val get_fp : regidx -> state -> bv **)

  let get_fp i s =
    match lookup
            (gmap_lookup (fin_dec Coq_a.num_regs)
              (fin_countable Coq_a.num_regs))
            i s.fp_regs with
    | Some v -> v
    | None ->
      coq_StdppBV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int

  (** val set_fp : regidx -> bv -> state -> state **)

  let set_fp i v s =
    set (fun s0 -> s0.fp_regs) (fun f ->
      let g = fun r -> f r.fp_regs in
      (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
      fp_regs = (g x); zero = x.zero; memory = x.memory; satp = x.satp;
      mstatus = x.mstatus; priv = x.priv; reservation = x.reservation; csrs =
      x.csrs })) (fun m ->
      insert
        (map_insert
          (gmap_partial_alter (fin_dec Coq_a.num_regs)
            (fin_countable Coq_a.num_regs)))
        i v m)
      s

  (** val csr_min_priv : Big_int_Z.big_int -> Big_int_Z.big_int **)

  let csr_min_priv addr =
    BinInt.Z.to_N
      (BinInt.Z.modulo
        (BinInt.Z.div addr (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))

  (** val csr_is_readonly : Big_int_Z.big_int -> bool **)

  let csr_is_readonly addr =
    BinInt.Z.eqb
      (BinInt.Z.modulo
        (BinInt.Z.div addr (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)

  (** val reg' : int -> regidx **)

  let reg' n =
    of_nat_lt n Coq_a.num_regs

  (** val get_mxr : state -> bool **)

  let get_mxr s =
    coq_StdppBV.bv_test_bit Coq_a.coq_XLEN s.mstatus
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int))))

  (** val get_sum : state -> bool **)

  let get_sum s =
    coq_StdppBV.bv_test_bit Coq_a.coq_XLEN s.mstatus
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int))))

  (** val get_satp : state -> bv **)

  let get_satp s =
    s.satp

  (** val get_priv : state -> Big_int_Z.big_int **)

  let get_priv s =
    s.priv

  (** val get_vm_mode : state -> Big_int_Z.big_int **)

  let get_vm_mode s =
    if BinNat.N.eqb Coq_a.coq_XLEN (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))
    then if coq_StdppBV.bv_test_bit Coq_a.coq_XLEN s.satp
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int))))
         then Big_int_Z.unit_big_int
         else Big_int_Z.zero_big_int
    else let mode_bits =
           coq_StdppBV.bv_extract Coq_a.coq_XLEN
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) s.satp
         in
         BinInt.Z.to_N
           (coq_StdppBV.bv_to_Z (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) mode_bits)

  (** val get_reservation :
      state -> (Big_int_Z.big_int * coq_WIDTH) option **)

  let get_reservation s =
    s.reservation

  (** val set_reservation :
      Big_int_Z.big_int -> coq_WIDTH -> state -> state **)

  let set_reservation addr width s =
    set (fun s0 -> s0.reservation) (fun f ->
      let o = fun r -> f r.reservation in
      (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
      fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
      mstatus = x.mstatus; priv = x.priv; reservation = (o x); csrs =
      x.csrs })) (fun _ -> Some (addr, width)) s

  (** val clear_reservation : state -> state **)

  let clear_reservation s =
    set (fun s0 -> s0.reservation) (fun f ->
      let o = fun r -> f r.reservation in
      (fun x -> { pc = x.pc; next_pc = x.next_pc; gp_regs = x.gp_regs;
      fp_regs = x.fp_regs; zero = x.zero; memory = x.memory; satp = x.satp;
      mstatus = x.mstatus; priv = x.priv; reservation = (o x); csrs =
      x.csrs })) (fun _ -> None) s

  (** val check_reservation :
      Big_int_Z.big_int -> coq_WIDTH -> state -> bool **)

  let check_reservation addr width s =
    match s.reservation with
    | Some p ->
      let (res_addr, res_width) = p in
      (&&) (BinInt.Z.eqb addr res_addr)
        (match width with
         | Word -> (match res_width with
                    | Word -> true
                    | _ -> false)
         | Doubleword ->
           (match res_width with
            | Doubleword -> true
            | _ -> false)
         | _ -> false)
    | None -> false

  (** val fin_eq : int -> Fin.t -> Fin.t -> bool **)

  let fin_eq n a b =
    bool_decide (decide_rel (fin_dec n) a b)
 end
