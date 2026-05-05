open Sum

type __ = Obj.t

type ('e, 'f) coq_IFun = __ -> 'e -> 'f

val coq_Id_IFun : __ -> __

val coq_Cat_IFun : (__, __) coq_IFun -> (__, __) coq_IFun -> __ -> __

val case_sum1 :
  (__ -> 'a1 -> 'a3) -> (__ -> 'a2 -> 'a3) -> ('a1, 'a2, 'a4) sum1 -> 'a3

val coq_Case_sum1 : (__, __) coq_IFun -> (__, __) coq_IFun -> __ -> __

val coq_Inl_sum1 : __ -> __

val coq_Inr_sum1 : __ -> __
