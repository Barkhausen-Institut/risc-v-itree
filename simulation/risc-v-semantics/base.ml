
type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type coq_Decision = bool

(** val decide : coq_Decision -> bool **)

let decide decision =
  decision

type ('a, 'b) coq_RelDecision = 'a -> 'b -> coq_Decision

(** val decide_rel :
    ('a1, 'a2) coq_RelDecision -> 'a1 -> 'a2 -> coq_Decision **)

let decide_rel relDecision =
  relDecision

type 'a coq_Empty = 'a

(** val empty : 'a1 coq_Empty -> 'a1 **)

let empty empty0 =
  empty0

type 'm coq_MRet = __ -> __ -> 'm

(** val mret : 'a1 coq_MRet -> 'a2 -> 'a1 **)

let mret mRet x =
  Obj.magic mRet __ x

type 'm coq_MBind = __ -> __ -> (__ -> 'm) -> 'm -> 'm

(** val mbind : 'a1 coq_MBind -> ('a2 -> 'a1) -> 'a1 -> 'a1 **)

let mbind mBind x x0 =
  Obj.magic mBind __ __ x x0

type 'm coq_FMap = __ -> __ -> (__ -> __) -> 'm -> 'm

(** val fmap : 'a1 coq_FMap -> ('a2 -> 'a3) -> 'a1 -> 'a1 **)

let fmap fMap x x0 =
  Obj.magic fMap __ __ x x0

type ('e, 'm) coq_MThrow = __ -> 'e -> 'm

(** val mthrow : ('a1, 'a2) coq_MThrow -> 'a1 -> 'a2 **)

let mthrow mThrow x =
  mThrow __ x

(** val guard_or :
    'a1 -> ('a1, 'a2) coq_MThrow -> 'a2 coq_MRet -> coq_Decision -> 'a2 **)

let guard_or e h h0 h1 =
  if decide h1 then mret h0 __ else mthrow h e

type ('k, 'a, 'm) coq_Lookup = 'k -> 'm -> 'a option

(** val lookup : ('a1, 'a2, 'a3) coq_Lookup -> 'a1 -> 'a3 -> 'a2 option **)

let lookup lookup0 =
  lookup0

type ('k, 'a, 'm) coq_LookupTotal = 'k -> 'm -> 'a

(** val lookup_total :
    ('a1, 'a2, 'a3) coq_LookupTotal -> 'a1 -> 'a3 -> 'a2 **)

let lookup_total lookupTotal =
  lookupTotal

type ('k, 'a, 'm) coq_Insert = 'k -> 'a -> 'm -> 'm

(** val insert : ('a1, 'a2, 'a3) coq_Insert -> 'a1 -> 'a2 -> 'a3 -> 'a3 **)

let insert insert0 =
  insert0

type ('k, 'a, 'm) coq_PartialAlter =
  ('a option -> 'a option) -> 'k -> 'm -> 'm

(** val partial_alter :
    ('a1, 'a2, 'a3) coq_PartialAlter -> ('a2 option -> 'a2 option) -> 'a1 ->
    'a3 -> 'a3 **)

let partial_alter partialAlter =
  partialAlter
