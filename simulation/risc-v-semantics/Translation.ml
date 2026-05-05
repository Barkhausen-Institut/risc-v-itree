open Address
open BinInt
open BinNat
open Datatypes
open ITreeDefinition
open PageTableWalk
open SATP
open VMConfig
open Data

type __ = Obj.t

type coq_TranslationError =
| TE_InvalidAddress
| TE_PageFault
| TE_AccessFault
| TE_PermissionFault
| TE_PTE_Update

(** val ptw_error_to_trans_error : coq_PTWError -> coq_TranslationError **)

let ptw_error_to_trans_error = function
| PTW_Access_Fault -> TE_AccessFault
| PTW_Permission_Fault -> TE_PermissionFault
| PTW_Invalid_Address -> TE_InvalidAddress
| PTW_PTE_Update -> TE_PTE_Update
| _ -> TE_PageFault

(** val check_canonical :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> bool **)

let check_canonical h mode hC va =
  match mode with
  | Sv32 -> true
  | Sv39 ->
    let sign_bit =
      h.bv_test_bit hC.vaddr_width va (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))))
    in
    let upper_bits =
      h.bv_extract hC.vaddr_width
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))) va
    in
    if sign_bit
    then h.bv_equal
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int)))) upper_bits
           (h.coq_Z_to_bv
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int))))
             (Z.ones
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               Big_int_Z.unit_big_int))))))
    else h.bv_equal
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int)))) upper_bits
           (h.coq_Z_to_bv
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int)))) Big_int_Z.zero_big_int)
  | Sv48 ->
    let sign_bit =
      h.bv_test_bit hC.vaddr_width va
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    in
    let upper_bits =
      h.bv_extract hC.vaddr_width (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))))) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))) va
    in
    if sign_bit
    then h.bv_equal (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
           upper_bits
           (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
             (Z.ones (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
    else h.bv_equal (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
           upper_bits
           (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
             Big_int_Z.zero_big_int)
  | Sv57 ->
    let sign_bit =
      h.bv_test_bit hC.vaddr_width va (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
    in
    let upper_bits =
      h.bv_extract hC.vaddr_width
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)) va
    in
    if sign_bit
    then h.bv_equal
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int)) upper_bits
           (h.coq_Z_to_bv
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int))
             (Z.ones
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               Big_int_Z.unit_big_int))))
    else h.bv_equal
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int)) upper_bits
           (h.coq_Z_to_bv
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int)) Big_int_Z.zero_big_int)

(** val translate :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr ->
    Events.coq_AccessType -> coq_Privilege -> coq_SATP -> bool -> bool ->
    bool -> (__ Events.coq_PMemE, (coq_PhysAddr, coq_TranslationError) sum)
    itree **)

let translate h mode hC va access priv satp mxr sum0 plat_enable =
  let trans_mode = extract_satp_mode h mode hC satp in
  (match trans_mode with
   | Bare ->
     lazy (Coq_go (RetF (Coq_inl
       (h.zero_extend hC.vaddr_width hC.paddr_width va))))
   | Sv32_mode ->
     if negb (check_canonical h mode hC va)
     then lazy (Coq_go (RetF (Coq_inr TE_InvalidAddress)))
     else let vpn = extract_vpn h mode hC va in
          let offset = extract_offset h mode hC va in
          let base_ppn = extract_satp_ppn h mode hC satp in
          let start_level =
            N.to_nat (N.sub hC.page_levels Big_int_Z.unit_big_int)
          in
          ITree.bind
            (pt_walk h mode hC start_level vpn base_ppn access priv mxr sum0
              plat_enable)
            (fun walk_result ->
            match walk_result with
            | Coq_inl o ->
              (match o with
               | Some result ->
                 let final_ppn = result.ptw_ppn in
                 let pa = construct_paddr h mode hC final_ppn offset in
                 lazy (Coq_go (RetF (Coq_inl pa)))
               | None -> lazy (Coq_go (RetF (Coq_inr TE_PageFault))))
            | Coq_inr err ->
              lazy (Coq_go (RetF (Coq_inr (ptw_error_to_trans_error err)))))
   | Sv39_mode ->
     if negb (check_canonical h mode hC va)
     then lazy (Coq_go (RetF (Coq_inr TE_InvalidAddress)))
     else let vpn = extract_vpn h mode hC va in
          let offset = extract_offset h mode hC va in
          let base_ppn = extract_satp_ppn h mode hC satp in
          let start_level =
            N.to_nat (N.sub hC.page_levels Big_int_Z.unit_big_int)
          in
          ITree.bind
            (pt_walk h mode hC start_level vpn base_ppn access priv mxr sum0
              plat_enable)
            (fun walk_result ->
            match walk_result with
            | Coq_inl o ->
              (match o with
               | Some result ->
                 let final_ppn = result.ptw_ppn in
                 let pa = construct_paddr h mode hC final_ppn offset in
                 lazy (Coq_go (RetF (Coq_inl pa)))
               | None -> lazy (Coq_go (RetF (Coq_inr TE_PageFault))))
            | Coq_inr err ->
              lazy (Coq_go (RetF (Coq_inr (ptw_error_to_trans_error err)))))
   | Sv48_mode ->
     if negb (check_canonical h mode hC va)
     then lazy (Coq_go (RetF (Coq_inr TE_InvalidAddress)))
     else let vpn = extract_vpn h mode hC va in
          let offset = extract_offset h mode hC va in
          let base_ppn = extract_satp_ppn h mode hC satp in
          let start_level =
            N.to_nat (N.sub hC.page_levels Big_int_Z.unit_big_int)
          in
          ITree.bind
            (pt_walk h mode hC start_level vpn base_ppn access priv mxr sum0
              plat_enable)
            (fun walk_result ->
            match walk_result with
            | Coq_inl o ->
              (match o with
               | Some result ->
                 let final_ppn = result.ptw_ppn in
                 let pa = construct_paddr h mode hC final_ppn offset in
                 lazy (Coq_go (RetF (Coq_inl pa)))
               | None -> lazy (Coq_go (RetF (Coq_inr TE_PageFault))))
            | Coq_inr err ->
              lazy (Coq_go (RetF (Coq_inr (ptw_error_to_trans_error err)))))
   | Sv57_mode ->
     if negb (check_canonical h mode hC va)
     then lazy (Coq_go (RetF (Coq_inr TE_InvalidAddress)))
     else let vpn = extract_vpn h mode hC va in
          let offset = extract_offset h mode hC va in
          let base_ppn = extract_satp_ppn h mode hC satp in
          let start_level =
            N.to_nat (N.sub hC.page_levels Big_int_Z.unit_big_int)
          in
          ITree.bind
            (pt_walk h mode hC start_level vpn base_ppn access priv mxr sum0
              plat_enable)
            (fun walk_result ->
            match walk_result with
            | Coq_inl o ->
              (match o with
               | Some result ->
                 let final_ppn = result.ptw_ppn in
                 let pa = construct_paddr h mode hC final_ppn offset in
                 lazy (Coq_go (RetF (Coq_inl pa)))
               | None -> lazy (Coq_go (RetF (Coq_inr TE_PageFault))))
            | Coq_inr err ->
              lazy (Coq_go (RetF (Coq_inr (ptw_error_to_trans_error err))))))
