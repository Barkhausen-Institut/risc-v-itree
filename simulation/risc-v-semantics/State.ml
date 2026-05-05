open Basics0
open Functor
open ITreeDefinition
open Interp
open Monad

type __ = Obj.t

(** val interp_state :
    'a2 coq_Functor -> 'a2 coq_Monad -> 'a2 coq_MonadIter -> (__ -> 'a1 ->
    ('a3, 'a2, __) Monads.stateT) -> ('a1, 'a4) itree -> ('a3, 'a2, 'a4)
    Monads.stateT **)

let interp_state fM mM iM h x x0 =
  interp (Monads.coq_Functor_stateT fM) (Monads.coq_Monad_stateT mM)
    (fun _ _ -> coq_MonadIter_stateT0 mM iM) h x x0
