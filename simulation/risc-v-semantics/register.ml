open Data

type ('reg_id, 'state, 'word) coq_BaseRegisters = { get_gp : ('reg_id ->
                                                             'state -> 'word);
                                                    get_pc : ('state ->
                                                             'word);
                                                    get_next_pc : ('state ->
                                                                  'word);
                                                    get_zero : ('state ->
                                                               'word);
                                                    set_gp : ('reg_id ->
                                                             'word -> 'state
                                                             -> 'state);
                                                    set_pc : ('word -> 'state
                                                             -> 'state);
                                                    set_next_pc : ('word ->
                                                                  'state ->
                                                                  'state);
                                                    set_zero : ('word ->
                                                               'state ->
                                                               'state);
                                                    get_mem_byte : (Big_int_Z.big_int
                                                                   -> 'state
                                                                   -> bv
                                                                   option);
                                                    set_mem_byte : (Big_int_Z.big_int
                                                                   -> bv ->
                                                                   'state ->
                                                                   'state) }

(** val get_gp :
    coq_BitVec -> ('a1, 'a2, 'a3) coq_BaseRegisters -> 'a1 -> 'a2 -> 'a3 **)

let get_gp _ baseRegisters =
  baseRegisters.get_gp
