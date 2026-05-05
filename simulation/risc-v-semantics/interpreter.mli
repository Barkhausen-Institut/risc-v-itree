open Basics0
open ITreeDefinition
open Interp

type __ = Obj.t

val run_risc_program :
  (__ -> 'a1 -> ('a2, (__, __) itree, __) Monads.stateT) -> ('a1, 'a3) itree
  -> ('a2, (__, __) itree, 'a3) Monads.stateT

val get_result : (__, 'a1) itree -> 'a1 option

val run_itree : int -> (__, 'a1) itree -> 'a1 option
