
type __ = Obj.t

type coq_BitVec = { sign_extend : (Big_int_Z.big_int -> Big_int_Z.big_int ->
                                  __ -> __);
                    bv_add : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_sub : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_and : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_or : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_xor : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_not : (Big_int_Z.big_int -> __ -> __);
                    zero_extend : (Big_int_Z.big_int -> Big_int_Z.big_int ->
                                  __ -> __);
                    bv_slt : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_sltu : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_shiftl : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_shiftr : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_ashiftr : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_equal : (Big_int_Z.big_int -> __ -> __ -> bool);
                    bv_lt : (Big_int_Z.big_int -> __ -> __ -> bool);
                    bv_ltu : (Big_int_Z.big_int -> __ -> __ -> bool);
                    bv_concat : (Big_int_Z.big_int -> Big_int_Z.big_int ->
                                Big_int_Z.big_int -> __ -> __ -> __);
                    coq_Z_to_bv : (Big_int_Z.big_int -> Big_int_Z.big_int ->
                                  __);
                    bv_to_Z : (Big_int_Z.big_int -> __ -> Big_int_Z.big_int);
                    bv_to_N : (Big_int_Z.big_int -> __ -> Big_int_Z.big_int);
                    bv_extract : (Big_int_Z.big_int -> Big_int_Z.big_int ->
                                 Big_int_Z.big_int -> __ -> __);
                    bv_test_bit : (Big_int_Z.big_int -> __ ->
                                  Big_int_Z.big_int -> bool);
                    bv_mul : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_divu : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_modu : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_quots : (Big_int_Z.big_int -> __ -> __ -> __);
                    bv_rems : (Big_int_Z.big_int -> __ -> __ -> __) }

type bv = __
