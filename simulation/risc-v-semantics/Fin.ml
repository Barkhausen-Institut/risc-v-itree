
type t =
| F1 of int
| FS of int * t

(** val caseS' : int -> t -> 'a1 -> (t -> 'a1) -> 'a1 **)

let caseS' _ p p1 pS =
  match p with
  | F1 _ -> p1
  | FS (_, pp) -> pS pp

(** val rect2 :
    (int -> 'a1) -> (int -> t -> 'a1) -> (int -> t -> 'a1) -> (int -> t -> t
    -> 'a1 -> 'a1) -> int -> t -> t -> 'a1 **)

let rec rect2 h0 h1 h2 hS _ a b =
  match a with
  | F1 m -> caseS' m b (h0 m) (h1 m)
  | FS (m, a') ->
    caseS' m b (h2 m a') (fun b' -> hS m a' b' (rect2 h0 h1 h2 hS m a' b'))

(** val of_nat_lt : int -> int -> t **)

let rec of_nat_lt p n =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> assert false (* absurd case *))
    (fun n' ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> F1 n')
      (fun p' -> FS (n', (of_nat_lt p' n')))
      p)
    n
