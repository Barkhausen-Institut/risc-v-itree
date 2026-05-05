open Address
open BinNat
open Datatypes
open ITreeDefinition
open PTE
open PTEAccess
open VMConfig
open Data

type __ = Obj.t

type coq_Privilege =
| User
| Supervisor
| Machine

type coq_PTWError =
| PTW_Invalid_PTE
| PTW_Access_Fault
| PTW_Permission_Fault
| PTW_Misaligned
| PTW_Invalid_Address
| PTW_PTE_Update

(** val extract_vpn_level :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VPN -> Big_int_Z.big_int ->
    bv **)

let extract_vpn_level h _ h0 vpn level =
  let low_bit = N.mul level h0.vpn_bits_per_level in
  h.bv_extract h0.vpn_width low_bit h0.vpn_bits_per_level vpn

(** val compute_pte_address :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> bv -> coq_PhysAddr **)

let compute_pte_address h mode h0 base_ppn vpn_i =
  match mode with
  | Sv32 ->
    let zeros =
      h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
        Big_int_Z.zero_big_int
    in
    let offset =
      h.bv_concat h0.vpn_bits_per_level (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))) vpn_i zeros
    in
    h.bv_concat h0.ppn_width (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))) h0.paddr_width base_ppn offset
  | _ ->
    let zeros =
      h.coq_Z_to_bv
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int) Big_int_Z.zero_big_int
    in
    let offset =
      h.bv_concat h0.vpn_bits_per_level
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))) vpn_i zeros
    in
    h.bv_concat h0.ppn_width (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))) h0.paddr_width base_ppn offset

(** val check_permissions :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> Events.coq_AccessType
    -> coq_Privilege -> bool -> bool -> bool **)

let check_permissions h mode h0 pte access priv mxr sum0 =
  let flags = extract_flags h mode h0 pte in
  let priv_ok =
    match priv with
    | User -> flags.flag_U
    | Supervisor ->
      (||) (negb flags.flag_U)
        ((&&) sum0
          (negb (match access with
                 | Events.Execute -> true
                 | _ -> false)))
    | Machine -> true
  in
  let access_ok =
    match access with
    | Events.Read -> (||) flags.flag_R ((&&) flags.flag_X mxr)
    | Events.Write -> flags.flag_W
    | Events.Execute -> flags.flag_X
    | Events.ReadWrite ->
      (&&) flags.flag_W ((||) flags.flag_R ((&&) flags.flag_X mxr))
  in
  (&&) priv_ok access_ok

(** val handle_superpage :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_VPN ->
    Big_int_Z.big_int -> coq_PPN **)

let handle_superpage h _ h0 pte_ppn vpn level =
  (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
    (fun _ -> pte_ppn)
    (fun _ ->
    let low_bits = N.mul level h0.vpn_bits_per_level in
    let ppn_high_width = N.sub h0.ppn_width low_bits in
    let ppn_upper = h.bv_extract h0.ppn_width low_bits ppn_high_width pte_ppn
    in
    let vpn_lower =
      h.bv_extract h0.vpn_width Big_int_Z.zero_big_int low_bits vpn
    in
    h.bv_concat ppn_high_width low_bits h0.ppn_width ppn_upper vpn_lower)
    level

(** val update_PTE_Bits :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> Events.coq_AccessType
    -> coq_PTE option **)

let update_PTE_Bits h mode h0 pte access =
  let flags = extract_flags h mode h0 pte in
  let update_d =
    (&&) (negb flags.flag_D)
      (match access with
       | Events.Read -> false
       | Events.Execute -> false
       | _ -> true)
  in
  let update_a = negb flags.flag_A in
  if (||) update_d update_a
  then let new_flags = { flag_V = flags.flag_V; flag_R = flags.flag_R;
         flag_W = flags.flag_W; flag_X = flags.flag_X; flag_U = flags.flag_U;
         flag_G = flags.flag_G; flag_A = true; flag_D =
         ((||) flags.flag_D update_d) }
       in
       Some
       (make_pte h mode h0 (extract_ppn h mode h0 pte) new_flags
         (extract_rsw h mode h0 pte))
  else None

type coq_PTWResult = { ptw_ppn : coq_PPN; ptw_pte : coq_PTE;
                       ptw_level : Big_int_Z.big_int;
                       ptw_pte_addr : coq_PhysAddr }

(** val pt_walk :
    coq_BitVec -> vm_mode -> coq_VMConfig -> int -> coq_VPN -> coq_PPN ->
    Events.coq_AccessType -> coq_Privilege -> bool -> bool -> bool -> (__
    Events.coq_PMemE, (coq_PTWResult option, coq_PTWError) sum) itree **)

let rec pt_walk h mode h0 level vpn base_ppn access priv mxr sum0 plat_enable_dirty_update =
  let level_N = N.of_nat level in
  let vpn_i = extract_vpn_level h mode h0 vpn level_N in
  let pte_addr = compute_pte_address h mode h0 base_ppn vpn_i in
  ITree.bind (read_pte h mode h0 pte_addr) (fun pte_opt ->
    match pte_opt with
    | Some pte ->
      if negb (pte_is_valid h mode h0 pte)
      then lazy (Coq_go (RetF (Coq_inr PTW_Invalid_PTE)))
      else if pte_is_leaf h mode h0 pte
           then if negb (check_permissions h mode h0 pte access priv mxr sum0)
                then lazy (Coq_go (RetF (Coq_inr PTW_Permission_Fault)))
                else if negb
                          (ppn_is_superpage_aligned h mode h0
                            (extract_ppn h mode h0 pte) level_N)
                     then lazy (Coq_go (RetF (Coq_inr PTW_Misaligned)))
                     else let final_ppn =
                            handle_superpage h mode h0
                              (extract_ppn h mode h0 pte) vpn level_N
                          in
                          (match update_PTE_Bits h mode h0 pte access with
                           | Some pte' ->
                             if negb plat_enable_dirty_update
                             then lazy (Coq_go (RetF (Coq_inr
                                    PTW_PTE_Update)))
                             else ITree.bind
                                    (write_pte h mode h0 pte_addr pte')
                                    (fun write_result ->
                                    match write_result with
                                    | Some _ ->
                                      lazy (Coq_go (RetF (Coq_inl (Some
                                        { ptw_ppn = final_ppn; ptw_pte =
                                        pte'; ptw_level = level_N;
                                        ptw_pte_addr = pte_addr }))))
                                    | None ->
                                      lazy (Coq_go (RetF (Coq_inr
                                        PTW_Access_Fault))))
                           | None ->
                             lazy (Coq_go (RetF (Coq_inl (Some { ptw_ppn =
                               final_ppn; ptw_pte = pte; ptw_level = level_N;
                               ptw_pte_addr = pte_addr })))))
           else ((fun fO fS n -> if n=0 then fO () else fS (n-1))
                   (fun _ -> lazy (Coq_go (RetF (Coq_inr
                   PTW_Invalid_PTE))))
                   (fun level' ->
                   let next_ppn = extract_ppn h mode h0 pte in
                   pt_walk h mode h0 level' vpn next_ppn access priv mxr sum0
                     plat_enable_dirty_update)
                   level)
    | None -> lazy (Coq_go (RetF (Coq_inr PTW_Access_Fault))))
