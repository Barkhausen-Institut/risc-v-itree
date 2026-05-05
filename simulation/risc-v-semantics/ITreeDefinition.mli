open Datatypes
open Functor
open Monad

type __ = Obj.t

type ('e, 'r, 'itree) itreeF =
| RetF of 'r
| TauF of 'itree
| VisF of 'e * (__ -> 'itree)

type ('e, 'r) itree = ('e, 'r) __itree Lazy.t
and ('e, 'r) __itree =
| Coq_go of ('e, 'r, ('e, 'r) itree) itreeF

val observe : ('a1, 'a2) itree -> ('a1, 'a2, ('a1, 'a2) itree) itreeF

module ITree :
 sig
  val subst :
    ('a2 -> ('a1, 'a3) itree) -> ('a1, 'a2) itree -> ('a1, 'a3) itree

  val bind : ('a1, 'a2) itree -> ('a2 -> ('a1, 'a3) itree) -> ('a1, 'a3) itree

  val iter : ('a3 -> ('a1, ('a3, 'a2) sum) itree) -> 'a3 -> ('a1, 'a2) itree

  val map : ('a2 -> 'a3) -> ('a1, 'a2) itree -> ('a1, 'a3) itree

  val trigger : 'a1 -> ('a1, 'a2) itree
 end

val coq_Functor_itree : ('a1, __) itree coq_Functor

val coq_Monad_itree : ('a1, __) itree coq_Monad

val coq_MonadIter_itree : (__ -> ('a1, __) itree) -> __ -> ('a1, __) itree

val burn : int -> ('a1, 'a2) itree -> ('a1, 'a2) itree
