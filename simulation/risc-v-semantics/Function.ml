open Sum

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type ('e, 'f) coq_IFun = __ -> 'e -> 'f

(** val coq_Id_IFun : __ -> __ **)

let coq_Id_IFun e =
  e

(** val coq_Cat_IFun : (__, __) coq_IFun -> (__, __) coq_IFun -> __ -> __ **)

let coq_Cat_IFun f1 f2 e =
  f2 __ (f1 __ e)

(** val case_sum1 :
    (__ -> 'a1 -> 'a3) -> (__ -> 'a2 -> 'a3) -> ('a1, 'a2, 'a4) sum1 -> 'a3 **)

let case_sum1 f g = function
| Coq_inl1 a -> f __ a
| Coq_inr1 b -> g __ b

(** val coq_Case_sum1 : (__, __) coq_IFun -> (__, __) coq_IFun -> __ -> __ **)

let coq_Case_sum1 x x0 x1 =
  case_sum1 x x0 (Obj.magic x1)

(** val coq_Inl_sum1 : __ -> __ **)

let coq_Inl_sum1 x =
  Obj.magic (Coq_inl1 x)

(** val coq_Inr_sum1 : __ -> __ **)

let coq_Inr_sum1 x =
  Obj.magic (Coq_inr1 x)
