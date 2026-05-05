open BinNat
open BinPos
open Fin
open Base
open Fin0
open Numbers
open Option

type 'a coq_Countable = { encode : ('a -> Big_int_Z.big_int);
                          decode : (Big_int_Z.big_int -> 'a option) }

(** val inj_countable :
    ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a2, 'a2)
    coq_RelDecision -> ('a2 -> 'a1) -> ('a1 -> 'a2 option) -> 'a2
    coq_Countable **)

let inj_countable _ h _ f g =
  { encode = (fun y -> h.encode (f y)); decode = (fun p ->
    mbind (Obj.magic (fun _ _ -> option_bind)) g ((Obj.magic h).decode p)) }

(** val coq_N_countable : Big_int_Z.big_int coq_Countable **)

let coq_N_countable =
  { encode = (fun x ->
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Big_int_Z.unit_big_int)
      (fun p -> BinPos.Pos.succ p)
      x);
    decode = (fun p ->
    if decide (decide_rel Pos.eq_dec p Big_int_Z.unit_big_int)
    then Some Big_int_Z.zero_big_int
    else Some (BinPos.Pos.pred p)) }

(** val coq_Z_countable : Big_int_Z.big_int coq_Countable **)

let coq_Z_countable =
  { encode = (fun x ->
    (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
      (fun _ -> Big_int_Z.unit_big_int)
      (fun p -> Big_int_Z.mult_int_big_int 2 p)
      (fun p ->
      (fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x)) p)
      x);
    decode = (fun p -> Some
    ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
       (fun p0 -> Big_int_Z.minus_big_int p0)
       (fun p0 -> p0)
       (fun _ -> Big_int_Z.zero_big_int)
       p)) }

(** val nat_countable : int coq_Countable **)

let nat_countable =
  { encode = (fun x -> coq_N_countable.encode (BinNat.N.of_nat x)); decode =
    (fun p ->
    fmap (Obj.magic (fun _ _ -> option_fmap)) BinNat.N.to_nat
      ((Obj.magic coq_N_countable).decode p)) }

(** val fin_countable : int -> t coq_Countable **)

let fin_countable n =
  inj_countable Nat.eq_dec nat_countable (fin_dec n) (fin_to_nat n) (fun m ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun _ -> Some
      (of_nat_lt m n))
      (guard_or () (Obj.magic (fun _ -> option_mfail))
        (Obj.magic (fun _ -> option_ret)) (decide_rel Nat.lt_dec m n)))
