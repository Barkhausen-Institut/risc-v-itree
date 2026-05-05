(lang dune 3.14)
(using menhir 3.0)

(name coq-risc-v-itree)

(using coq 0.8)

(maintainers "shuanglong.kan@barkhauseninstitut.org")
(authors "shuanglong.kan@barkhauseninstitut.org"
	"sebastian.ertel@barkhauseninstitut.org")

(version dev)

(package
  (name coq-risc-v-itree)
  (synopsis "RISC-V specification with ITree semantics")
  (description "RISC-V specification with ITree semantics Rocq Formalization")
  (depends
    coq
    coq-itree
    coq-stdpp
    coq-record-update
    coq-flocq))

(package
  (name coq-risc-v-itree-app)
  (synopsis "RISC-V ITree case studies and applications")
  (description "Case studies using RISC-V ITree semantics (LLVM bisimulation, macro fusion)")
  (depends
    coq
    coq-risc-v-itree))

