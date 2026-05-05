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

(** val observe : ('a1, 'a2) itree -> ('a1, 'a2, ('a1, 'a2) itree) itreeF **)

let observe t =
  let Coq_go _observe = Lazy.force t in _observe

module ITree =
 struct
  (** val subst :
      ('a2 -> ('a1, 'a3) itree) -> ('a1, 'a2) itree -> ('a1, 'a3) itree **)

  let rec subst k u =
    match observe u with
    | RetF r -> k r
    | TauF t -> lazy (Coq_go (TauF (subst k t)))
    | VisF (e, h) -> lazy (Coq_go (VisF (e, (fun x -> subst k (h x)))))

  (** val bind :
      ('a1, 'a2) itree -> ('a2 -> ('a1, 'a3) itree) -> ('a1, 'a3) itree **)

  let bind u k =
    subst k u

  (** val iter :
      ('a3 -> ('a1, ('a3, 'a2) sum) itree) -> 'a3 -> ('a1, 'a2) itree **)

  let rec iter step i =
    bind (step i) (fun lr ->
      match lr with
      | Coq_inl l -> lazy (Coq_go (TauF (iter step l)))
      | Coq_inr r -> lazy (Coq_go (RetF r)))

  (** val map : ('a2 -> 'a3) -> ('a1, 'a2) itree -> ('a1, 'a3) itree **)

  let map f t =
    bind t (fun x -> lazy (Coq_go (RetF (f x))))

  (** val trigger : 'a1 -> ('a1, 'a2) itree **)

  let trigger e =
    lazy (Coq_go (VisF (e, (fun x -> lazy (Coq_go (RetF (Obj.magic x)))))))
 end

(** val coq_Functor_itree : ('a1, __) itree coq_Functor **)

let coq_Functor_itree _ _ =
  ITree.map

(** val coq_Monad_itree : ('a1, __) itree coq_Monad **)

let coq_Monad_itree =
  { ret = (fun _ x -> lazy (Coq_go (RetF x))); bind = (fun _ _ ->
    ITree.bind) }

(** val coq_MonadIter_itree :
    (__ -> ('a1, __) itree) -> __ -> ('a1, __) itree **)

let coq_MonadIter_itree =
  Obj.magic ITree.iter

(** val burn : int -> ('a1, 'a2) itree -> ('a1, 'a2) itree **)

let rec burn n t =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> t)
    (fun n0 ->
    match observe t with
    | TauF t' -> burn n0 t'
    | x -> lazy (Coq_go x))
    n
