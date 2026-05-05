open Datatypes
open Functor
open Monad

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module Monads =
 struct
  type ('s, 'm, 'a) stateT = 's -> 'm

  (** val coq_Functor_stateT :
      'a1 coq_Functor -> ('a2, 'a1, __) stateT coq_Functor **)

  let coq_Functor_stateT fm _ _ f run s =
    fmap fm (fun sa -> ((fst sa), (f (snd sa)))) (run s)

  (** val coq_Monad_stateT :
      'a1 coq_Monad -> ('a2, 'a1, __) stateT coq_Monad **)

  let coq_Monad_stateT fm =
    { ret = (fun _ a s -> ret fm (s, a)); bind = (fun _ _ t k s ->
      bind fm (t s) (fun sa -> k (snd sa) (fst sa))) }
 end

type 'm coq_MonadIter = __ -> __ -> (__ -> 'm) -> __ -> 'm

(** val iter : 'a1 coq_MonadIter -> ('a3 -> 'a1) -> 'a3 -> 'a1 **)

let iter monadIter x x0 =
  Obj.magic monadIter __ __ x x0

(** val coq_MonadIter_stateT0 :
    'a1 coq_Monad -> 'a1 coq_MonadIter -> (__ -> ('a2, 'a1, __)
    Monads.stateT) -> __ -> ('a2, 'a1, __) Monads.stateT **)

let coq_MonadIter_stateT0 mM aM step i s =
  iter aM (fun si ->
    let s0 = fst si in
    let i0 = snd si in
    bind mM (step i0 s0) (fun si' ->
      ret mM
        (match snd si' with
         | Coq_inl i' -> Coq_inl ((fst si'), i')
         | Coq_inr r -> Coq_inr ((fst si'), r))))
    (s, i)
