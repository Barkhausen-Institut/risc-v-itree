
type t =
| F1 of int
| FS of int * t

val caseS' : int -> t -> 'a1 -> (t -> 'a1) -> 'a1

val rect2 :
  (int -> 'a1) -> (int -> t -> 'a1) -> (int -> t -> 'a1) -> (int -> t -> t ->
  'a1 -> 'a1) -> int -> t -> t -> 'a1

val of_nat_lt : int -> int -> t
