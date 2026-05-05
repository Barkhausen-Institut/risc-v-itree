open Basics0
open BinInt
open BinNat
open Datatypes
open Fin
open ITreeDefinition
open Monad
open PageTableWalk
open RecordSet
open Vector
open Arch
open Base0
open Base
open Csr_addrs
open Data
open Fin0
open Gmap
open Option
open Register
open Stdpp_impl

type __ = Obj.t

module Vec_Interpreter =
 functor (Coq_a:Coq_config) ->
 struct
  module Coq_state_mod = State(Coq_a)

  module Coq_events = Events.Events(Coq_a)

  type 'a stateT = (Coq_state_mod.state, (__, __) itree, 'a) Monads.stateT

  type regidx = reg_id

  (** val check_csr_privilege :
      Big_int_Z.big_int -> Coq_state_mod.state -> bool **)

  let check_csr_privilege addr_z s =
    let min_priv = Coq_state_mod.csr_min_priv addr_z in
    let cur_priv = Coq_state_mod.get_priv s in negb (N.ltb cur_priv min_priv)

  (** val read_fcsr_internal : Coq_state_mod.state -> Big_int_Z.big_int **)

  let read_fcsr_internal s =
    match Coq_state_mod.csr_read coq_CSR_FCSR s with
    | Some v -> coq_StdppBV.bv_to_Z Coq_a.coq_XLEN v
    | None -> Big_int_Z.zero_big_int

  (** val read_csr : Big_int_Z.big_int -> Coq_state_mod.state -> bv **)

  let read_csr addr_z s =
    if Z.eqb addr_z coq_CSR_MSTATUS
    then Coq_state_mod.mstatus s
    else if Z.eqb addr_z coq_CSR_SATP
         then Coq_state_mod.satp s
         else if Z.eqb addr_z coq_CSR_FFLAGS
              then coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN
                     (Z.coq_land (read_fcsr_internal s)
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int)))))
              else if Z.eqb addr_z coq_CSR_FRM
                   then coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN
                          (Z.shiftr
                            (Z.coq_land (read_fcsr_internal s)
                              (Big_int_Z.mult_int_big_int 2
                              (Big_int_Z.mult_int_big_int 2
                              (Big_int_Z.mult_int_big_int 2
                              (Big_int_Z.mult_int_big_int 2
                              (Big_int_Z.mult_int_big_int 2
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              Big_int_Z.unit_big_int))))))))
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int)))
                   else if Z.eqb addr_z coq_CSR_FCSR
                        then coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN
                               (Z.coq_land (read_fcsr_internal s)
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int))))))))
                        else (match Coq_state_mod.csr_read addr_z s with
                              | Some v -> v
                              | None ->
                                coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN
                                  Big_int_Z.zero_big_int)

  (** val write_csr :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state **)

  let write_csr addr_z val0 s =
    if Z.eqb addr_z coq_CSR_MSTATUS
    then set Coq_state_mod.mstatus (fun f ->
           let b = fun r -> f (Coq_state_mod.mstatus r) in
           (fun x -> { Coq_state_mod.pc = (Coq_state_mod.pc x);
           Coq_state_mod.next_pc = (Coq_state_mod.next_pc x);
           Coq_state_mod.gp_regs = (Coq_state_mod.gp_regs x);
           Coq_state_mod.fp_regs = (Coq_state_mod.fp_regs x);
           Coq_state_mod.zero = (Coq_state_mod.zero x);
           Coq_state_mod.memory = (Coq_state_mod.memory x);
           Coq_state_mod.satp = (Coq_state_mod.satp x);
           Coq_state_mod.mstatus = (b x); Coq_state_mod.priv =
           (Coq_state_mod.priv x); Coq_state_mod.reservation =
           (Coq_state_mod.reservation x); Coq_state_mod.csrs =
           (Coq_state_mod.csrs x) })) (fun _ -> val0) s
    else if Z.eqb addr_z coq_CSR_SATP
         then set Coq_state_mod.satp (fun f ->
                let b = fun r -> f (Coq_state_mod.satp r) in
                (fun x -> { Coq_state_mod.pc = (Coq_state_mod.pc x);
                Coq_state_mod.next_pc = (Coq_state_mod.next_pc x);
                Coq_state_mod.gp_regs = (Coq_state_mod.gp_regs x);
                Coq_state_mod.fp_regs = (Coq_state_mod.fp_regs x);
                Coq_state_mod.zero = (Coq_state_mod.zero x);
                Coq_state_mod.memory = (Coq_state_mod.memory x);
                Coq_state_mod.satp = (b x); Coq_state_mod.mstatus =
                (Coq_state_mod.mstatus x); Coq_state_mod.priv =
                (Coq_state_mod.priv x); Coq_state_mod.reservation =
                (Coq_state_mod.reservation x); Coq_state_mod.csrs =
                (Coq_state_mod.csrs x) })) (fun _ -> val0) s
         else if Z.eqb addr_z coq_CSR_FFLAGS
              then let old_fcsr = read_fcsr_internal s in
                   let new_fflags =
                     Z.coq_land (coq_StdppBV.bv_to_Z Coq_a.coq_XLEN val0)
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int))))
                   in
                   let new_fcsr =
                     Z.coq_lor
                       (Z.coq_land old_fcsr (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                         Big_int_Z.unit_big_int))))))))
                       new_fflags
                   in
                   Coq_state_mod.csr_write coq_CSR_FCSR
                     (coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN new_fcsr) s
              else if Z.eqb addr_z coq_CSR_FRM
                   then let old_fcsr = read_fcsr_internal s in
                        let new_frm =
                          Z.shiftl
                            (Z.coq_land
                              (coq_StdppBV.bv_to_Z Coq_a.coq_XLEN val0)
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              Big_int_Z.unit_big_int)))
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int))
                        in
                        let new_fcsr =
                          Z.coq_lor
                            (Z.coq_land old_fcsr
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              Big_int_Z.unit_big_int)))))
                            new_frm
                        in
                        Coq_state_mod.csr_write coq_CSR_FCSR
                          (coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN new_fcsr) s
                   else if Z.eqb addr_z coq_CSR_FCSR
                        then let masked_val =
                               Z.coq_land
                                 (coq_StdppBV.bv_to_Z Coq_a.coq_XLEN val0)
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int)))))))
                             in
                             Coq_state_mod.csr_write coq_CSR_FCSR
                               (coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN
                                 masked_val)
                               s
                        else Coq_state_mod.csr_write addr_z val0 s

  (** val processor_event_handler :
      'a1 Coq_events.coq_ProcessorE -> (Coq_state_mod.state, (__, __) itree,
      'a1) Monads.stateT **)

  let processor_event_handler e s =
    match e with
    | Coq_events.RegRead r ->
      if (=) (fin_to_nat Coq_a.num_regs r) 0
      then ret coq_Monad_itree (s,
             (coq_StdppBV.coq_Z_to_bv Coq_a.coq_XLEN Big_int_Z.zero_big_int))
      else ret coq_Monad_itree (s,
             (Coq_state_mod.coq_RiscVBaseRegs.get_gp r s))
    | Coq_events.RegWrite (r, v) ->
      if (=) (fin_to_nat Coq_a.num_regs r) 0
      then ret coq_Monad_itree (s, ())
      else ret coq_Monad_itree
             ((Coq_state_mod.coq_RiscVBaseRegs.set_gp r v s), ())
    | Coq_events.FPRegRead r ->
      ret coq_Monad_itree (s, (Coq_state_mod.get_fp r s))
    | Coq_events.FPRegWrite (r, v) ->
      ret coq_Monad_itree ((Coq_state_mod.set_fp r v s), ())
    | Coq_events.NextPCWrite i ->
      ret coq_Monad_itree ((Coq_state_mod.coq_RiscVBaseRegs.set_next_pc i s),
        ())
    | Coq_events.NextPCRead ->
      ret coq_Monad_itree (s, (Coq_state_mod.coq_RiscVBaseRegs.get_next_pc s))
    | Coq_events.PCRead ->
      ret coq_Monad_itree (s, (Coq_state_mod.coq_RiscVBaseRegs.get_pc s))
    | Coq_events.PCWrite addr ->
      ret coq_Monad_itree ((Coq_state_mod.coq_RiscVBaseRegs.set_pc addr s),
        ())
    | Coq_events.CSRRead addr ->
      let addr_z =
        coq_StdppBV.bv_to_Z (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))) addr
      in
      if check_csr_privilege addr_z s
      then ret coq_Monad_itree (s, (Ok (read_csr addr_z s)))
      else ret coq_Monad_itree (s, (Err Illegal_Instruction))
    | Coq_events.CSRWrite (addr, val0) ->
      let addr_z =
        coq_StdppBV.bv_to_Z (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))) addr
      in
      if check_csr_privilege addr_z s
      then if Coq_state_mod.csr_is_readonly addr_z
           then ret coq_Monad_itree (s, (Err Illegal_Instruction))
           else ret coq_Monad_itree ((write_csr addr_z val0 s), (Ok ()))
      else ret coq_Monad_itree (s, (Err Illegal_Instruction))
    | Coq_events.PrivRead ->
      ret coq_Monad_itree (s, (Coq_state_mod.get_priv s))
    | Coq_events.PrivWrite new_priv ->
      ret coq_Monad_itree
        ((set Coq_state_mod.priv (fun f ->
           let n = fun r -> f (Coq_state_mod.priv r) in
           (fun x -> { Coq_state_mod.pc = (Coq_state_mod.pc x);
           Coq_state_mod.next_pc = (Coq_state_mod.next_pc x);
           Coq_state_mod.gp_regs = (Coq_state_mod.gp_regs x);
           Coq_state_mod.fp_regs = (Coq_state_mod.fp_regs x);
           Coq_state_mod.zero = (Coq_state_mod.zero x);
           Coq_state_mod.memory = (Coq_state_mod.memory x);
           Coq_state_mod.satp = (Coq_state_mod.satp x);
           Coq_state_mod.mstatus = (Coq_state_mod.mstatus x);
           Coq_state_mod.priv = (n x); Coq_state_mod.reservation =
           (Coq_state_mod.reservation x); Coq_state_mod.csrs =
           (Coq_state_mod.csrs x) })) (fun _ -> new_priv) s),
        ())

  (** val width_to_bytes : coq_WIDTH -> Big_int_Z.big_int **)

  let width_to_bytes = function
  | Byte -> Big_int_Z.unit_big_int
  | Half -> (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
  | Word ->
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int))
  | Doubleword ->
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

  (** val is_aligned : Big_int_Z.big_int -> coq_WIDTH -> bool **)

  let is_aligned addr = function
  | Byte -> true
  | Half ->
    Z.eqb
      (Z.modulo addr (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
      Big_int_Z.zero_big_int
  | Word ->
    Z.eqb
      (Z.modulo addr (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      Big_int_Z.zero_big_int
  | Doubleword ->
    Z.eqb
      (Z.modulo addr (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))
      Big_int_Z.zero_big_int

  (** val read_byte :
      Big_int_Z.big_int -> Coq_state_mod.state -> bv option **)

  let read_byte addr s =
    Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte addr s

  (** val read_half :
      Big_int_Z.big_int -> Coq_state_mod.state -> bv option **)

  let read_half addr s =
    mbind (fun _ _ -> option_bind) (fun byte0 ->
      mbind (fun _ _ -> option_bind) (fun byte1 -> Some
        (coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))) byte1
          byte0))
        (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
          (Z.add addr Big_int_Z.unit_big_int) s))
      (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte addr s)

  (** val read_word :
      Big_int_Z.big_int -> Coq_state_mod.state -> bv option **)

  let read_word addr s =
    mbind (fun _ _ -> option_bind) (fun byte0 ->
      mbind (fun _ _ -> option_bind) (fun byte1 ->
        mbind (fun _ _ -> option_bind) (fun byte2 ->
          mbind (fun _ _ -> option_bind) (fun byte3 ->
            let half0 =
              coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
                byte1 byte0
            in
            let half1 =
              coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
                byte3 byte2
            in
            Some
            (coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              Big_int_Z.unit_big_int))))) half1 half0))
            (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
              (Z.add addr
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int))
              s))
          (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
            (Z.add addr (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
            s))
        (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
          (Z.add addr Big_int_Z.unit_big_int) s))
      (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte addr s)

  (** val read_doubleword :
      Big_int_Z.big_int -> Coq_state_mod.state -> bv option **)

  let read_doubleword addr s =
    mbind (fun _ _ -> option_bind) (fun byte0 ->
      mbind (fun _ _ -> option_bind) (fun byte1 ->
        mbind (fun _ _ -> option_bind) (fun byte2 ->
          mbind (fun _ _ -> option_bind) (fun byte3 ->
            mbind (fun _ _ -> option_bind) (fun byte4 ->
              mbind (fun _ _ -> option_bind) (fun byte5 ->
                mbind (fun _ _ -> option_bind) (fun byte6 ->
                  mbind (fun _ _ -> option_bind) (fun byte7 ->
                    let half0 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))) byte1 byte0
                    in
                    let half1 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))) byte3 byte2
                    in
                    let half2 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))) byte5 byte4
                    in
                    let half3 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int)))) byte7 byte6
                    in
                    let word0 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))) half1 half0
                    in
                    let word1 =
                      coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))) half3 half2
                    in
                    Some
                    (coq_StdppBV.bv_concat (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      Big_int_Z.unit_big_int)))))
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      Big_int_Z.unit_big_int)))))
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      (Big_int_Z.mult_int_big_int 2
                      Big_int_Z.unit_big_int)))))) word1 word0))
                    (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
                      (Z.add addr
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int)))
                      s))
                  (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
                    (Z.add addr (Big_int_Z.mult_int_big_int 2
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      Big_int_Z.unit_big_int)))
                    s))
                (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
                  (Z.add addr
                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
                  s))
              (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
                (Z.add addr (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
                s))
            (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
              (Z.add addr
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int))
              s))
          (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
            (Z.add addr (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
            s))
        (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte
          (Z.add addr Big_int_Z.unit_big_int) s))
      (Coq_state_mod.coq_RiscVBaseRegs.get_mem_byte addr s)

  (** val write_byte :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state **)

  let write_byte addr data s =
    Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte addr data s

  (** val write_half :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state **)

  let write_half addr data s =
    let byte0 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
        Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte1 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let s' = Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte addr byte0 s in
    Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
      (Z.add addr Big_int_Z.unit_big_int) byte1 s'

  (** val write_word :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state **)

  let write_word addr data s =
    let byte0 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let byte1 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte2 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let byte3 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let s' = Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte addr byte0 s in
    let s'0 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr Big_int_Z.unit_big_int) byte1 s'
    in
    let s'1 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
        byte2 s'0
    in
    Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
      (Z.add addr
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))
      byte3 s'1

  (** val write_doubleword :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state **)

  let write_doubleword addr data s =
    let byte0 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte1 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let byte2 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte3 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte4 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let byte5 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) data
    in
    let byte6 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let byte7 =
      coq_StdppBV.bv_extract (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) data
    in
    let s' = Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte addr byte0 s in
    let s'0 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr Big_int_Z.unit_big_int) byte1 s'
    in
    let s'1 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
        byte2 s'0
    in
    let s'2 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))
        byte3 s'1
    in
    let s'3 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
        byte4 s'2
    in
    let s'4 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
        byte5 s'3
    in
    let s'5 =
      Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
        (Z.add addr (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int)))
        byte6 s'4
    in
    Coq_state_mod.coq_RiscVBaseRegs.set_mem_byte
      (Z.add addr
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))
      byte7 s'5

  (** val coq_N_to_privilege : Big_int_Z.big_int -> coq_Privilege **)

  let coq_N_to_privilege n =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> User)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun p0 ->
        (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
          (fun _ -> User)
          (fun _ -> User)
          (fun _ -> Machine)
          p0)
        (fun _ -> User)
        (fun _ -> Supervisor)
        p)
      n

  (** val pmem_event_handler :
      Big_int_Z.big_int -> 'a1 Events.coq_PMemE -> (Coq_state_mod.state, (__,
      __) itree, 'a1) Monads.stateT **)

  let pmem_event_handler paddr_width e s =
    match e with
    | Events.PMemRead (paddr, width, res) ->
      let addr_z = coq_StdppBV.bv_to_Z paddr_width paddr in
      let s1 = if res then Coq_state_mod.set_reservation addr_z width s else s
      in
      if is_aligned addr_z width
      then (match width with
            | Byte ->
              (match read_byte addr_z s1 with
               | Some data -> ret coq_Monad_itree (s1, (Ok data))
               | None -> ret coq_Monad_itree (s1, (Err Illegal_Instruction)))
            | Half ->
              (match read_half addr_z s1 with
               | Some data -> ret coq_Monad_itree (s1, (Ok data))
               | None -> ret coq_Monad_itree (s1, (Err Illegal_Instruction)))
            | Word ->
              (match read_word addr_z s1 with
               | Some data -> ret coq_Monad_itree (s1, (Ok data))
               | None -> ret coq_Monad_itree (s1, (Err Illegal_Instruction)))
            | Doubleword ->
              (match read_doubleword addr_z s1 with
               | Some data -> ret coq_Monad_itree (s1, (Ok data))
               | None -> ret coq_Monad_itree (s1, (Err Illegal_Instruction))))
      else ret coq_Monad_itree (s1, (Err Illegal_Instruction))
    | Events.PMemWrite (paddr, width, data, res) ->
      let addr_z = coq_StdppBV.bv_to_Z paddr_width paddr in
      if res
      then if Coq_state_mod.check_reservation addr_z width s
           then let s1 = Coq_state_mod.clear_reservation s in
                if is_aligned addr_z width
                then (match width with
                      | Byte ->
                        let byte_data =
                          coq_StdppBV.bv_extract (width_to_bits width)
                            Big_int_Z.zero_big_int
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int))) data
                        in
                        let s' = write_byte addr_z byte_data s1 in
                        ret coq_Monad_itree (s', (Ok ()))
                      | Half ->
                        let half_data =
                          coq_StdppBV.bv_extract (width_to_bits width)
                            Big_int_Z.zero_big_int
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int)))) data
                        in
                        let s' = write_half addr_z half_data s1 in
                        ret coq_Monad_itree (s', (Ok ()))
                      | Word ->
                        let word_data =
                          coq_StdppBV.bv_extract (width_to_bits width)
                            Big_int_Z.zero_big_int
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int))))) data
                        in
                        let s' = write_word addr_z word_data s1 in
                        ret coq_Monad_itree (s', (Ok ()))
                      | Doubleword ->
                        let dword_data =
                          coq_StdppBV.bv_extract (width_to_bits width)
                            Big_int_Z.zero_big_int
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int)))))) data
                        in
                        let s' = write_doubleword addr_z dword_data s1 in
                        ret coq_Monad_itree (s', (Ok ())))
                else ret coq_Monad_itree (s1, (Err Illegal_Instruction))
           else let s1 = Coq_state_mod.clear_reservation s in
                ret coq_Monad_itree (s1, (Err Illegal_Instruction))
      else if is_aligned addr_z width
           then (match width with
                 | Byte ->
                   let byte_data =
                     coq_StdppBV.bv_extract (width_to_bits width)
                       Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int))) data
                   in
                   let s' = write_byte addr_z byte_data s in
                   ret coq_Monad_itree (s', (Ok ()))
                 | Half ->
                   let half_data =
                     coq_StdppBV.bv_extract (width_to_bits width)
                       Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))) data
                   in
                   let s' = write_half addr_z half_data s in
                   ret coq_Monad_itree (s', (Ok ()))
                 | Word ->
                   let word_data =
                     coq_StdppBV.bv_extract (width_to_bits width)
                       Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int))))) data
                   in
                   let s' = write_word addr_z word_data s in
                   ret coq_Monad_itree (s', (Ok ()))
                 | Doubleword ->
                   let dword_data =
                     coq_StdppBV.bv_extract (width_to_bits width)
                       Big_int_Z.zero_big_int (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int)))))) data
                   in
                   let s' = write_doubleword addr_z dword_data s in
                   ret coq_Monad_itree (s', (Ok ())))
           else ret coq_Monad_itree (s, (Err Illegal_Instruction))
 end
