open Basics0
open ITreeDefinition
open Interp

type __ = Obj.t

(** val run_risc_program :
    (__ -> 'a1 -> ('a2, (__, __) itree, __) Monads.stateT) -> ('a1, 'a3)
    itree -> ('a2, (__, __) itree, 'a3) Monads.stateT **)

let run_risc_program handler x x0 =
  interp (Monads.coq_Functor_stateT coq_Functor_itree)
    (Monads.coq_Monad_stateT coq_Monad_itree) (fun _ _ ->
    coq_MonadIter_stateT0 coq_Monad_itree (fun _ _ -> coq_MonadIter_itree))
    handler x x0

(** val get_result : (__, 'a1) itree -> 'a1 option **)

let get_result t =
  match observe t with
  | RetF r -> Some r
  | _ -> None

(** val run_itree : int -> (__, 'a1) itree -> 'a1 option **)

let run_itree fuel t =
  get_result (burn fuel t)
