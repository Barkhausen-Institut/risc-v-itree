
type vm_mode =
| Sv32
| Sv39
| Sv48
| Sv57

type coq_VMConfig = { vaddr_width : Big_int_Z.big_int;
                      paddr_width : Big_int_Z.big_int;
                      pte_size : Big_int_Z.big_int;
                      ppn_width : Big_int_Z.big_int;
                      vpn_width : Big_int_Z.big_int;
                      page_levels : Big_int_Z.big_int;
                      vpn_bits_per_level : Big_int_Z.big_int;
                      asid_width : Big_int_Z.big_int }

val coq_Sv32Config : coq_VMConfig

val coq_Sv39Config : coq_VMConfig
