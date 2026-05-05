open Basics0
open Datatypes
open Functor
open ITreeDefinition
open Monad

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val interp :
    'a2 coq_Functor -> 'a2 coq_Monad -> 'a2 coq_MonadIter -> (__ -> 'a1 ->
    'a2) -> ('a1, 'a3) itree -> 'a2 **)

let interp fM mM iM h =
  iter iM (fun t ->
    match observe t with
    | RetF r -> ret mM (Coq_inr r)
    | TauF t0 -> ret mM (Coq_inl t0)
    | VisF (e, k) -> fmap fM (fun x -> Coq_inl (k x)) (h __ e))
