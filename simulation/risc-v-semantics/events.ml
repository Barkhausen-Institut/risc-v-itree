open Fin
open Arch
open Data

type coq_AccessType =
| Read
| Write
| Execute
| ReadWrite

module Events =
 functor (Coq_c:Coq_config) ->
 struct
  type regidx = t

  type 'x coq_ProcessorE =
  | RegRead of regidx
  | RegWrite of regidx * bv
  | FPRegRead of regidx
  | FPRegWrite of regidx * bv
  | NextPCWrite of bv
  | NextPCRead
  | PCRead
  | PCWrite of bv
  | CSRRead of bv
  | CSRWrite of bv * bv
  | PrivRead
  | PrivWrite of Big_int_Z.big_int

  type 'x coq_VMemE =
  | VMemRead of bv * bv * coq_WIDTH * bool
  | VMemWrite of bv * bv * coq_WIDTH * bv * bool
  | VMemInstrFetch of bv

  type 'x coq_VMemAddrE =
  | VMemReadAddr of bv * bv * coq_WIDTH * coq_AccessType * bool * bool * bool
  | VMemWriteAddr of bv * bv * coq_WIDTH * bv * coq_AccessType * bool * 
     bool * bool
  | VMemAddrInstrFetch of bv
 end

type 'x coq_PMemE =
| PMemRead of bv * coq_WIDTH * bool
| PMemWrite of bv * coq_WIDTH * bv * bool
