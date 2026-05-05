
type ('obj, 'c) coq_Id_ = 'obj -> 'c

(** val id_ : ('a1, 'a2) coq_Id_ -> 'a1 -> 'a2 **)

let id_ id_0 =
  id_0

type ('obj, 'c) coq_Cat = 'obj -> 'obj -> 'obj -> 'c -> 'c -> 'c

(** val cat : ('a1, 'a2) coq_Cat -> 'a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2 **)

let cat cat0 =
  cat0

type ('obj, 'c) coq_Case = 'obj -> 'obj -> 'obj -> 'c -> 'c -> 'c

(** val case_ :
    ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Case -> 'a1 -> 'a1 -> 'a1 -> 'a2 ->
    'a2 -> 'a2 **)

let case_ _ case =
  case

type ('obj, 'c) coq_Inl = 'obj -> 'obj -> 'c

(** val inl_ :
    ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Inl -> 'a1 -> 'a1 -> 'a2 **)

let inl_ _ inl =
  inl

type ('obj, 'c) coq_Inr = 'obj -> 'obj -> 'c

(** val inr_ :
    ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Inr -> 'a1 -> 'a1 -> 'a2 **)

let inr_ _ inr =
  inr

type ('obj, 'c) coq_ReSum = 'c

(** val resum : 'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> 'a2 **)

let resum _ _ reSum =
  reSum

(** val coq_ReSum_id : ('a1, 'a2) coq_Id_ -> 'a1 -> ('a1, 'a2) coq_ReSum **)

let coq_ReSum_id =
  id_

(** val coq_ReSum_inl :
    ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Cat -> ('a1, 'a2) coq_Inl -> 'a1 ->
    'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> ('a1, 'a2) coq_ReSum **)

let coq_ReSum_inl bif h0 h2 a b c h4 =
  cat h0 a b (bif b c) (resum a b h4) (inl_ bif h2 b c)

(** val coq_ReSum_inr :
    ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Cat -> ('a1, 'a2) coq_Inr -> 'a1 ->
    'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> ('a1, 'a2) coq_ReSum **)

let coq_ReSum_inr bif h0 h3 a b c h4 =
  cat h0 a b (bif c b) (resum a b h4) (inr_ bif h3 c b)
