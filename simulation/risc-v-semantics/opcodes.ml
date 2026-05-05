
(** val coq_OP : Big_int_Z.big_int **)

let coq_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))

(** val coq_OP_IMM : Big_int_Z.big_int **)

let coq_OP_IMM =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))

(** val coq_LOAD_OP : Big_int_Z.big_int **)

let coq_LOAD_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_STORE_OP : Big_int_Z.big_int **)

let coq_STORE_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))

(** val coq_BRANCH : Big_int_Z.big_int **)

let coq_BRANCH =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_LUI_OP : Big_int_Z.big_int **)

let coq_LUI_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))

(** val coq_AUIPC_OP : Big_int_Z.big_int **)

let coq_AUIPC_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))

(** val coq_JAL_OP : Big_int_Z.big_int **)

let coq_JAL_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_JALR_OP : Big_int_Z.big_int **)

let coq_JALR_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_OP_32 : Big_int_Z.big_int **)

let coq_OP_32 =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))

(** val coq_OP_IMM_32 : Big_int_Z.big_int **)

let coq_OP_IMM_32 =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val coq_F3_ADD : Big_int_Z.big_int **)

let coq_F3_ADD =
  Big_int_Z.zero_big_int

(** val coq_F3_SLT : Big_int_Z.big_int **)

let coq_F3_SLT =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_SLTU : Big_int_Z.big_int **)

let coq_F3_SLTU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F3_AND : Big_int_Z.big_int **)

let coq_F3_AND =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_OR : Big_int_Z.big_int **)

let coq_F3_OR =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_XOR : Big_int_Z.big_int **)

let coq_F3_XOR =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F3_SLL : Big_int_Z.big_int **)

let coq_F3_SLL =
  Big_int_Z.unit_big_int

(** val coq_F3_SR : Big_int_Z.big_int **)

let coq_F3_SR =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val coq_F3_BEQ : Big_int_Z.big_int **)

let coq_F3_BEQ =
  Big_int_Z.zero_big_int

(** val coq_F3_BNE : Big_int_Z.big_int **)

let coq_F3_BNE =
  Big_int_Z.unit_big_int

(** val coq_F3_BLT : Big_int_Z.big_int **)

let coq_F3_BLT =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F3_BGE : Big_int_Z.big_int **)

let coq_F3_BGE =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val coq_F3_BLTU : Big_int_Z.big_int **)

let coq_F3_BLTU =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_BGEU : Big_int_Z.big_int **)

let coq_F3_BGEU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_LB : Big_int_Z.big_int **)

let coq_F3_LB =
  Big_int_Z.zero_big_int

(** val coq_F3_LH : Big_int_Z.big_int **)

let coq_F3_LH =
  Big_int_Z.unit_big_int

(** val coq_F3_LW : Big_int_Z.big_int **)

let coq_F3_LW =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_LD : Big_int_Z.big_int **)

let coq_F3_LD =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F3_LBU : Big_int_Z.big_int **)

let coq_F3_LBU =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F3_LHU : Big_int_Z.big_int **)

let coq_F3_LHU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val coq_F3_LWU : Big_int_Z.big_int **)

let coq_F3_LWU =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_SB : Big_int_Z.big_int **)

let coq_F3_SB =
  Big_int_Z.zero_big_int

(** val coq_F3_SH : Big_int_Z.big_int **)

let coq_F3_SH =
  Big_int_Z.unit_big_int

(** val coq_F3_SW : Big_int_Z.big_int **)

let coq_F3_SW =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_SD : Big_int_Z.big_int **)

let coq_F3_SD =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F7_NORM : Big_int_Z.big_int **)

let coq_F7_NORM =
  Big_int_Z.zero_big_int

(** val coq_F7_ALT : Big_int_Z.big_int **)

let coq_F7_ALT =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))

(** val coq_F6_NORM : Big_int_Z.big_int **)

let coq_F6_NORM =
  Big_int_Z.zero_big_int

(** val coq_F6_ALT : Big_int_Z.big_int **)

let coq_F6_ALT =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))

(** val coq_F7_MULDIV : Big_int_Z.big_int **)

let coq_F7_MULDIV =
  Big_int_Z.unit_big_int

(** val coq_F3_MUL : Big_int_Z.big_int **)

let coq_F3_MUL =
  Big_int_Z.zero_big_int

(** val coq_F3_MULH : Big_int_Z.big_int **)

let coq_F3_MULH =
  Big_int_Z.unit_big_int

(** val coq_F3_MULHSU : Big_int_Z.big_int **)

let coq_F3_MULHSU =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_MULHU : Big_int_Z.big_int **)

let coq_F3_MULHU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F3_DIV : Big_int_Z.big_int **)

let coq_F3_DIV =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F3_DIVU : Big_int_Z.big_int **)

let coq_F3_DIVU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val coq_F3_REM : Big_int_Z.big_int **)

let coq_F3_REM =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_REMU : Big_int_Z.big_int **)

let coq_F3_REMU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_AMO_OP : Big_int_Z.big_int **)

let coq_AMO_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))

(** val coq_F3_AMO_W : Big_int_Z.big_int **)

let coq_F3_AMO_W =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_AMO_D : Big_int_Z.big_int **)

let coq_F3_AMO_D =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F5_LR : Big_int_Z.big_int **)

let coq_F5_LR =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F5_SC : Big_int_Z.big_int **)

let coq_F5_SC =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F5_AMOSWAP : Big_int_Z.big_int **)

let coq_F5_AMOSWAP =
  Big_int_Z.unit_big_int

(** val coq_F5_AMOADD : Big_int_Z.big_int **)

let coq_F5_AMOADD =
  Big_int_Z.zero_big_int

(** val coq_F5_AMOXOR : Big_int_Z.big_int **)

let coq_F5_AMOXOR =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F5_AMOAND : Big_int_Z.big_int **)

let coq_F5_AMOAND =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))

(** val coq_F5_AMOOR : Big_int_Z.big_int **)

let coq_F5_AMOOR =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val coq_F5_AMOMIN : Big_int_Z.big_int **)

let coq_F5_AMOMIN =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))

(** val coq_F5_AMOMAX : Big_int_Z.big_int **)

let coq_F5_AMOMAX =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))

(** val coq_F5_AMOMINU : Big_int_Z.big_int **)

let coq_F5_AMOMINU =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val coq_F5_AMOMAXU : Big_int_Z.big_int **)

let coq_F5_AMOMAXU =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val coq_SYSTEM_OP : Big_int_Z.big_int **)

let coq_SYSTEM_OP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_F3_CSRRW : Big_int_Z.big_int **)

let coq_F3_CSRRW =
  Big_int_Z.unit_big_int

(** val coq_F3_CSRRS : Big_int_Z.big_int **)

let coq_F3_CSRRS =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_CSRRC : Big_int_Z.big_int **)

let coq_F3_CSRRC =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_F3_CSRRWI : Big_int_Z.big_int **)

let coq_F3_CSRRWI =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))

(** val coq_F3_CSRRSI : Big_int_Z.big_int **)

let coq_F3_CSRRSI =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_CSRRCI : Big_int_Z.big_int **)

let coq_F3_CSRRCI =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_F3_PRIV : Big_int_Z.big_int **)

let coq_F3_PRIV =
  Big_int_Z.zero_big_int

(** val coq_F12_MRET : Big_int_Z.big_int **)

let coq_F12_MRET =
  (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))))))

(** val coq_MISC_MEM : Big_int_Z.big_int **)

let coq_MISC_MEM =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))

(** val coq_F3_FENCE : Big_int_Z.big_int **)

let coq_F3_FENCE =
  Big_int_Z.zero_big_int

(** val coq_LOAD_FP : Big_int_Z.big_int **)

let coq_LOAD_FP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))

(** val coq_STORE_FP : Big_int_Z.big_int **)

let coq_STORE_FP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int)))))

(** val coq_MADD : Big_int_Z.big_int **)

let coq_MADD =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))

(** val coq_MSUB : Big_int_Z.big_int **)

let coq_MSUB =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))

(** val coq_NMSUB : Big_int_Z.big_int **)

let coq_NMSUB =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))

(** val coq_NMADD : Big_int_Z.big_int **)

let coq_NMADD =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))))

(** val coq_OP_FP : Big_int_Z.big_int **)

let coq_OP_FP =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))

(** val coq_F3_FLW : Big_int_Z.big_int **)

let coq_F3_FLW =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_FSW : Big_int_Z.big_int **)

let coq_F3_FSW =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F7_FADD_S : Big_int_Z.big_int **)

let coq_F7_FADD_S =
  Big_int_Z.zero_big_int

(** val coq_F7_FSUB_S : Big_int_Z.big_int **)

let coq_F7_FSUB_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))

(** val coq_F7_FMUL_S : Big_int_Z.big_int **)

let coq_F7_FMUL_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val coq_F7_FDIV_S : Big_int_Z.big_int **)

let coq_F7_FDIV_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))

(** val coq_F7_FSQRT_S : Big_int_Z.big_int **)

let coq_F7_FSQRT_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))

(** val coq_F7_FSGNJ_S : Big_int_Z.big_int **)

let coq_F7_FSGNJ_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))))

(** val coq_F7_FMINMAX_S : Big_int_Z.big_int **)

let coq_F7_FMINMAX_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))

(** val coq_F7_FCVT_W_S : Big_int_Z.big_int **)

let coq_F7_FCVT_W_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_F7_FMV_X_W : Big_int_Z.big_int **)

let coq_F7_FMV_X_W =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_F7_FCMP_S : Big_int_Z.big_int **)

let coq_F7_FCMP_S =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))

(** val coq_F7_FCVT_S_W : Big_int_Z.big_int **)

let coq_F7_FCVT_S_W =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_F7_FMV_W_X : Big_int_Z.big_int **)

let coq_F7_FMV_W_X =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))

(** val coq_F3_FSGNJ_S : Big_int_Z.big_int **)

let coq_F3_FSGNJ_S =
  Big_int_Z.zero_big_int

(** val coq_F3_FSGNJN_S : Big_int_Z.big_int **)

let coq_F3_FSGNJN_S =
  Big_int_Z.unit_big_int

(** val coq_F3_FSGNJX_S : Big_int_Z.big_int **)

let coq_F3_FSGNJX_S =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_FMIN_S : Big_int_Z.big_int **)

let coq_F3_FMIN_S =
  Big_int_Z.zero_big_int

(** val coq_F3_FMAX_S : Big_int_Z.big_int **)

let coq_F3_FMAX_S =
  Big_int_Z.unit_big_int

(** val coq_F3_FLE_S : Big_int_Z.big_int **)

let coq_F3_FLE_S =
  Big_int_Z.zero_big_int

(** val coq_F3_FLT_S : Big_int_Z.big_int **)

let coq_F3_FLT_S =
  Big_int_Z.unit_big_int

(** val coq_F3_FEQ_S : Big_int_Z.big_int **)

let coq_F3_FEQ_S =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_F3_FMV_X_W : Big_int_Z.big_int **)

let coq_F3_FMV_X_W =
  Big_int_Z.zero_big_int

(** val coq_F3_FCLASS_S : Big_int_Z.big_int **)

let coq_F3_FCLASS_S =
  Big_int_Z.unit_big_int

(** val coq_RS2_FCVT_W : Big_int_Z.big_int **)

let coq_RS2_FCVT_W =
  Big_int_Z.zero_big_int

(** val coq_RS2_FCVT_WU : Big_int_Z.big_int **)

let coq_RS2_FCVT_WU =
  Big_int_Z.unit_big_int

(** val coq_RS2_FCVT_L : Big_int_Z.big_int **)

let coq_RS2_FCVT_L =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val coq_RS2_FCVT_LU : Big_int_Z.big_int **)

let coq_RS2_FCVT_LU =
  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)

(** val coq_FMT_S : Big_int_Z.big_int **)

let coq_FMT_S =
  Big_int_Z.zero_big_int
