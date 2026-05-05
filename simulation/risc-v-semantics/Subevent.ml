open CategoryOps
open Function

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val subevent : (__, (__, __) coq_IFun) coq_ReSum -> 'a1 -> 'a2 **)

let subevent h x =
  resum __ __ (Obj.magic h) __ x
