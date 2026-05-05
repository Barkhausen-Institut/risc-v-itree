open Fin
open Base

(** val fin_to_nat : int -> t -> int **)

let rec fin_to_nat _ = function
| F1 _ -> 0
| FS (n0, i0) -> Stdlib.Int.succ (fin_to_nat n0 i0)

(** val fin_dec : int -> (t, t) coq_RelDecision **)

let fin_dec n =
  rect2 (fun _ -> true) (fun _ _ -> false) (fun _ _ -> false) (fun _ _ _ h ->
    h) n
