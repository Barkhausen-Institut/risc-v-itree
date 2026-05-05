open Datatypes
open Functor
open Monad

type __ = Obj.t

module Monads :
 sig
  type ('s, 'm, 'a) stateT = 's -> 'm

  val coq_Functor_stateT :
    'a1 coq_Functor -> ('a2, 'a1, __) stateT coq_Functor

  val coq_Monad_stateT : 'a1 coq_Monad -> ('a2, 'a1, __) stateT coq_Monad
 end

type 'm coq_MonadIter = __ -> __ -> (__ -> 'm) -> __ -> 'm

val iter : 'a1 coq_MonadIter -> ('a3 -> 'a1) -> 'a3 -> 'a1

val coq_MonadIter_stateT0 :
  'a1 coq_Monad -> 'a1 coq_MonadIter -> (__ -> ('a2, 'a1, __) Monads.stateT)
  -> __ -> ('a2, 'a1, __) Monads.stateT
