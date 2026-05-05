open Address
open BinNat
open CategoryOps
open Function
open ITreeDefinition
open PTE
open Subevent
open VMConfig
open Arch
open Data

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val read_pte :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PhysAddr -> (__
    Events.coq_PMemE, coq_PTE option) itree **)

let read_pte h _ hC pa =
  let width =
    if N.eqb hC.pte_size (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))
    then Word
    else Doubleword
  in
  ITree.bind
    (ITree.trigger
      (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __) (Events.PMemRead
        (pa, width, false))))
    (fun result ->
    match result with
    | Ok data ->
      let pte_bits_ext = h.zero_extend (width_to_bits width) hC.pte_size data
      in
      lazy (Coq_go (RetF (Some pte_bits_ext)))
    | Err _ -> lazy (Coq_go (RetF None)))

(** val write_pte :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PhysAddr -> coq_PTE -> (__
    Events.coq_PMemE, unit option) itree **)

let write_pte h _ hC pa pte =
  let width =
    if N.eqb hC.pte_size (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))
    then Word
    else Doubleword
  in
  let pte_data =
    h.bv_extract hC.pte_size Big_int_Z.zero_big_int (width_to_bits width) pte
  in
  ITree.bind
    (ITree.trigger
      (subevent (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __) (Events.PMemWrite
        (pa, width, pte_data, false))))
    (fun result ->
    match result with
    | Ok _ -> lazy (Coq_go (RetF (Some ())))
    | Err _ -> lazy (Coq_go (RetF None)))
