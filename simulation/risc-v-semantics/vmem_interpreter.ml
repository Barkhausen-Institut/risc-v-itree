open Basics0
open BinNat
open CategoryOps
open Datatypes
open Fin
open Function
open ITreeDefinition
open PageTableWalk
open SATP
open State
open Subevent
open Translation
open VMConfig
open Vector
open Arch
open Data
open Gmap
open Register
open Stdpp_impl
open Vec_interpreter

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module VMem_Interpreter =
 functor (Coq_a:Coq_config) ->
 struct
  module Coq_vec_interp = Vec_Interpreter(Coq_a)

  module Coq_state_mod = Coq_vec_interp.Coq_state_mod

  module Coq_events = Coq_vec_interp.Coq_events

  type state = Coq_state_mod.state

  type ('e, 'x) stateT = (state, ('e, __) itree, 'x) Monads.stateT

  type regidx = reg_id

  (** val processor_event_handler :
      'a1 Coq_vec_interp.Coq_events.coq_ProcessorE ->
      (Coq_vec_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT **)

  let processor_event_handler =
    Coq_vec_interp.processor_event_handler

  (** val canonical_mode : vm_mode **)

  let canonical_mode =
    if N.eqb Coq_a.coq_XLEN (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))
    then Sv32
    else Sv39

  (** val canonical_vm_cfg : coq_VMConfig **)

  let canonical_vm_cfg =
    if N.eqb Coq_a.coq_XLEN (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))
    then coq_Sv32Config
    else coq_Sv39Config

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

  (** val satp_bv_to_mode_size : vm_mode -> bv -> bv **)

  let satp_bv_to_mode_size mode satp_bv =
    coq_StdppBV.bv_extract Coq_a.coq_XLEN Big_int_Z.zero_big_int
      (satp_reg_size mode) satp_bv

  (** val addr_bv_to_vaddr_size : vm_mode -> coq_VMConfig -> bv -> bv **)

  let addr_bv_to_vaddr_size _ vm_cfg addr_bv =
    coq_StdppBV.bv_extract Coq_a.coq_XLEN Big_int_Z.zero_big_int
      vm_cfg.vaddr_width addr_bv

  (** val vmemaddr_event_handler :
      vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemAddrE -> (state, (__
      Events.coq_PMemE, __) itree, 'a1) Monads.stateT **)

  let vmemaddr_event_handler mode hC e s =
    match e with
    | Coq_events.VMemReadAddr (vaddr, offset, width, access, _, _, res) ->
      let eff_vaddr_bv = coq_StdppBV.bv_add Coq_a.coq_XLEN vaddr offset in
      let priv0 = coq_N_to_privilege (Coq_state_mod.get_priv s) in
      let mxr = Coq_state_mod.get_mxr s in
      let sum = Coq_state_mod.get_sum s in
      let satp_bv = Coq_state_mod.get_satp s in
      let satp0 = satp_bv_to_mode_size mode satp_bv in
      let va = addr_bv_to_vaddr_size mode hC eff_vaddr_bv in
      ITree.bind
        (translate coq_StdppBV mode hC va access priv0 satp0 mxr sum true)
        (fun trans_result ->
        match trans_result with
        | Coq_inl pa ->
          let pa_bv =
            coq_StdppBV.bv_extract hC.paddr_width Big_int_Z.zero_big_int
              hC.paddr_width pa
          in
          ITree.bind
            (ITree.trigger
              (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
                (Events.PMemRead (pa_bv, width, res))))
            (fun data_result ->
            match data_result with
            | Ok data ->
              let xlen_data =
                coq_StdppBV.zero_extend (width_to_bits width) Coq_a.coq_XLEN
                  data
              in
              lazy (Coq_go (RetF (Obj.magic (s, (Ok xlen_data)))))
            | Err err -> lazy (Coq_go (RetF (Obj.magic (s, (Err err))))))
        | Coq_inr _ ->
          lazy (Coq_go (RetF (Obj.magic (s, (Err Illegal_Instruction))))))
    | Coq_events.VMemWriteAddr (vaddr, offset, width, data, access, _, _, res) ->
      let eff_vaddr_bv = coq_StdppBV.bv_add Coq_a.coq_XLEN vaddr offset in
      let priv0 = coq_N_to_privilege (Coq_state_mod.get_priv s) in
      let mxr = Coq_state_mod.get_mxr s in
      let sum = Coq_state_mod.get_sum s in
      let satp_bv = Coq_state_mod.get_satp s in
      let satp0 = satp_bv_to_mode_size mode satp_bv in
      let va = addr_bv_to_vaddr_size mode hC eff_vaddr_bv in
      ITree.bind
        (translate coq_StdppBV mode hC va access priv0 satp0 mxr sum true)
        (fun trans_result ->
        match trans_result with
        | Coq_inl pa ->
          let pa_bv =
            coq_StdppBV.bv_extract hC.paddr_width Big_int_Z.zero_big_int
              hC.paddr_width pa
          in
          let data_bits =
            coq_StdppBV.bv_extract Coq_a.coq_XLEN Big_int_Z.zero_big_int
              (width_to_bits width) data
          in
          ITree.bind
            (ITree.trigger
              (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
                (Events.PMemWrite (pa_bv, width, data_bits, res))))
            (fun write_result -> lazy (Coq_go (RetF
            (Obj.magic (s, write_result)))))
        | Coq_inr _ ->
          lazy (Coq_go (RetF (Obj.magic (s, (Err Illegal_Instruction))))))
    | Coq_events.VMemAddrInstrFetch addr ->
      let priv0 = coq_N_to_privilege (Coq_state_mod.get_priv s) in
      let mxr = Coq_state_mod.get_mxr s in
      let sum = Coq_state_mod.get_sum s in
      let satp_bv = Coq_state_mod.get_satp s in
      let satp0 = satp_bv_to_mode_size mode satp_bv in
      let va = addr_bv_to_vaddr_size mode hC addr in
      ITree.bind
        (translate coq_StdppBV mode hC va Events.Execute priv0 satp0 mxr sum
          true)
        (fun trans_result ->
        match trans_result with
        | Coq_inl pa ->
          ITree.bind
            (ITree.trigger
              (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
                (Events.PMemRead (pa, Word, false))))
            (fun instr_result -> lazy (Coq_go (RetF
            (Obj.magic (s, instr_result)))))
        | Coq_inr _ ->
          lazy (Coq_go (RetF (Obj.magic (s, (Err Illegal_Instruction))))))

  (** val vmem_event_handler :
      'a1 Coq_events.coq_VMemE -> (state, (__ Coq_events.coq_VMemAddrE, __)
      itree, 'a1) Monads.stateT **)

  let vmem_event_handler e s =
    match e with
    | Coq_events.VMemRead (vaddr, offset, width, res) ->
      ITree.bind
        (ITree.trigger
          (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
            (Coq_events.VMemReadAddr (vaddr, offset, width, Events.Read,
            false, false, res))))
        (fun result -> lazy (Coq_go (RetF (Obj.magic (s, result)))))
    | Coq_events.VMemWrite (vaddr, offset, width, data, res) ->
      ITree.bind
        (ITree.trigger
          (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
            (Coq_events.VMemWriteAddr (vaddr, offset, width, data,
            Events.Write, false, false, res))))
        (fun result -> lazy (Coq_go (RetF (Obj.magic (s, result)))))
    | Coq_events.VMemInstrFetch addr ->
      ITree.bind
        (ITree.trigger
          (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __)
            (Coq_events.VMemAddrInstrFetch addr)))
        (fun result -> lazy (Coq_go (RetF (Obj.magic (s, result)))))

  (** val combined_vmem_handler :
      vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemE -> (state, (__, __)
      itree, 'a1) Monads.stateT **)

  let combined_vmem_handler mode hC e s =
    let t1 = vmem_event_handler e s in
    let t2 =
      interp_state coq_Functor_itree coq_Monad_itree (fun _ _ ->
        coq_MonadIter_itree) (fun _ -> vmemaddr_event_handler mode hC) t1 s
    in
    let t3 =
      interp_state coq_Functor_itree coq_Monad_itree (fun _ _ ->
        coq_MonadIter_itree) (fun _ ->
        Coq_vec_interp.pmem_event_handler hC.paddr_width) t2 s
    in
    ITree.map (fun pat ->
      let (s3, y) = Obj.magic pat in
      let (_, y1) = y in let (_, r) = y1 in Obj.magic (s3, r)) t3
 end
