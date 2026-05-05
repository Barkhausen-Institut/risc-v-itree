
type ('obj, 'c) coq_Id_ = 'obj -> 'c

val id_ : ('a1, 'a2) coq_Id_ -> 'a1 -> 'a2

type ('obj, 'c) coq_Cat = 'obj -> 'obj -> 'obj -> 'c -> 'c -> 'c

val cat : ('a1, 'a2) coq_Cat -> 'a1 -> 'a1 -> 'a1 -> 'a2 -> 'a2 -> 'a2

type ('obj, 'c) coq_Case = 'obj -> 'obj -> 'obj -> 'c -> 'c -> 'c

val case_ :
  ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Case -> 'a1 -> 'a1 -> 'a1 -> 'a2 ->
  'a2 -> 'a2

type ('obj, 'c) coq_Inl = 'obj -> 'obj -> 'c

val inl_ : ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Inl -> 'a1 -> 'a1 -> 'a2

type ('obj, 'c) coq_Inr = 'obj -> 'obj -> 'c

val inr_ : ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Inr -> 'a1 -> 'a1 -> 'a2

type ('obj, 'c) coq_ReSum = 'c

val resum : 'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> 'a2

val coq_ReSum_id : ('a1, 'a2) coq_Id_ -> 'a1 -> ('a1, 'a2) coq_ReSum

val coq_ReSum_inl :
  ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Cat -> ('a1, 'a2) coq_Inl -> 'a1 ->
  'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> ('a1, 'a2) coq_ReSum

val coq_ReSum_inr :
  ('a1 -> 'a1 -> 'a1) -> ('a1, 'a2) coq_Cat -> ('a1, 'a2) coq_Inr -> 'a1 ->
  'a1 -> 'a1 -> ('a1, 'a2) coq_ReSum -> ('a1, 'a2) coq_ReSum
