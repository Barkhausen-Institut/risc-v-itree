open Basics0
open Datatypes
open Functor
open ITreeDefinition
open Monad

type __ = Obj.t

val interp :
  'a2 coq_Functor -> 'a2 coq_Monad -> 'a2 coq_MonadIter -> (__ -> 'a1 -> 'a2)
  -> ('a1, 'a3) itree -> 'a2
