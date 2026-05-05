(** ELF Loader for RISC-V binaries

    This module parses ELF files and extracts instruction bytes
    for use with the extracted RISC-V ITree semantics.

    Supports both ELF32 (RV32) and ELF64 (RV64) formats.
*)

(** ELF Magic number *)
let elf_magic = "\x7fELF"

(** ELF class *)
type elf_class = ELF32 | ELF64

(** ELF header info *)
type elf_info = {
  elf_class : elf_class;
  entry_point : int64;
  phoff : int64;      (* Program header offset *)
  shoff : int64;      (* Section header offset *)
  phentsize : int;    (* Program header entry size *)
  phnum : int;        (* Number of program headers *)
  shentsize : int;    (* Section header entry size *)
  shnum : int;        (* Number of section headers *)
  shstrndx : int;     (* Section header string table index *)
}

(** Program header types *)
let pt_load = 1l

(** Program header *)
type program_header = {
  p_type : int32;
  p_offset : int64;
  p_vaddr : int64;
  p_paddr : int64;
  p_filesz : int64;
  p_memsz : int64;
  p_flags : int32;
  p_align : int64;
}

(** Section header *)
type section_header = {
  sh_name : int32;
  sh_type : int32;
  sh_flags : int64;
  sh_addr : int64;
  sh_offset : int64;
  sh_size : int64;
  sh_link : int32;
  sh_info : int32;
  sh_addralign : int64;
  sh_entsize : int64;
}

(** Read bytes from channel *)
let read_bytes ic n =
  let buf = Bytes.create n in
  really_input ic buf 0 n;
  buf

(** Read little-endian integers *)
let read_u16_le buf off =
  (Char.code (Bytes.get buf (off + 1)) lsl 8) lor
  (Char.code (Bytes.get buf off))

let read_u32_le buf off =
  Int32.logor
    (Int32.shift_left (Int32.of_int (Char.code (Bytes.get buf (off + 3)))) 24)
    (Int32.logor
      (Int32.shift_left (Int32.of_int (Char.code (Bytes.get buf (off + 2)))) 16)
      (Int32.logor
        (Int32.shift_left (Int32.of_int (Char.code (Bytes.get buf (off + 1)))) 8)
        (Int32.of_int (Char.code (Bytes.get buf off)))))

let read_u64_le buf off =
  Int64.logor
    (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 7)))) 56)
    (Int64.logor
      (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 6)))) 48)
      (Int64.logor
        (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 5)))) 40)
        (Int64.logor
          (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 4)))) 32)
          (Int64.logor
            (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 3)))) 24)
            (Int64.logor
              (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 2)))) 16)
              (Int64.logor
                (Int64.shift_left (Int64.of_int (Char.code (Bytes.get buf (off + 1)))) 8)
                (Int64.of_int (Char.code (Bytes.get buf off)))))))))

(** Unsigned 32-to-64 bit conversion (no sign extension) *)
let u32_to_u64 x = Int64.logand (Int64.of_int32 x) 0xFFFFFFFFL

(** Parse ELF header *)
let parse_elf_header ic =
  let ehdr = read_bytes ic 64 in
  (* Check magic *)
  if Bytes.sub_string ehdr 0 4 <> elf_magic then
    failwith "Not an ELF file";
  (* Get class *)
  let elf_class = match Char.code (Bytes.get ehdr 4) with
    | 1 -> ELF32
    | 2 -> ELF64
    | _ -> failwith "Unknown ELF class"
  in
  (* Parse based on class *)
  match elf_class with
  | ELF32 ->
    {
      elf_class;
      entry_point = u32_to_u64 (read_u32_le ehdr 24);
      phoff = u32_to_u64 (read_u32_le ehdr 28);
      shoff = u32_to_u64 (read_u32_le ehdr 32);
      phentsize = read_u16_le ehdr 42;
      phnum = read_u16_le ehdr 44;
      shentsize = read_u16_le ehdr 46;
      shnum = read_u16_le ehdr 48;
      shstrndx = read_u16_le ehdr 50;
    }
  | ELF64 ->
    {
      elf_class;
      entry_point = read_u64_le ehdr 24;
      phoff = read_u64_le ehdr 32;
      shoff = read_u64_le ehdr 40;
      phentsize = read_u16_le ehdr 54;
      phnum = read_u16_le ehdr 56;
      shentsize = read_u16_le ehdr 58;
      shnum = read_u16_le ehdr 60;
      shstrndx = read_u16_le ehdr 62;
    }

(** Parse program header (ELF32) *)
let parse_phdr32 buf =
  {
    p_type = read_u32_le buf 0;
    p_offset = u32_to_u64 (read_u32_le buf 4);
    p_vaddr = u32_to_u64 (read_u32_le buf 8);
    p_paddr = u32_to_u64 (read_u32_le buf 12);
    p_filesz = u32_to_u64 (read_u32_le buf 16);
    p_memsz = u32_to_u64 (read_u32_le buf 20);
    p_flags = read_u32_le buf 24;
    p_align = u32_to_u64 (read_u32_le buf 28);
  }

(** Parse program header (ELF64) *)
let parse_phdr64 buf =
  {
    p_type = read_u32_le buf 0;
    p_flags = read_u32_le buf 4;
    p_offset = read_u64_le buf 8;
    p_vaddr = read_u64_le buf 16;
    p_paddr = read_u64_le buf 24;
    p_filesz = read_u64_le buf 32;
    p_memsz = read_u64_le buf 40;
    p_align = read_u64_le buf 48;
  }

(** Load PT_LOAD segments from ELF file *)
let load_segments filename =
  let ic = open_in_bin filename in
  let info = parse_elf_header ic in
  let segments = ref [] in

  (* Read program headers *)
  for i = 0 to info.phnum - 1 do
    let offset = Int64.add info.phoff (Int64.of_int (i * info.phentsize)) in
    seek_in ic (Int64.to_int offset);
    let phdr_buf = read_bytes ic info.phentsize in
    let phdr = match info.elf_class with
      | ELF32 -> parse_phdr32 phdr_buf
      | ELF64 -> parse_phdr64 phdr_buf
    in
    (* Load PT_LOAD segments *)
    if phdr.p_type = pt_load && Int64.compare phdr.p_filesz 0L > 0 then begin
      seek_in ic (Int64.to_int phdr.p_offset);
      let data = read_bytes ic (Int64.to_int phdr.p_filesz) in
      segments := (phdr.p_vaddr, data) :: !segments
    end
  done;
  close_in ic;
  (info, List.rev !segments)

(** Extract 32-bit instructions from a byte buffer (little-endian) *)
let extract_instructions bytes start_addr =
  let len = Bytes.length bytes in
  let num_instrs = len / 4 in
  let instrs = Array.make num_instrs (start_addr, 0l) in
  for i = 0 to num_instrs - 1 do
    let off = i * 4 in
    let instr = read_u32_le bytes off in
    let addr = Int64.add start_addr (Int64.of_int off) in
    instrs.(i) <- (addr, instr)
  done;
  Array.to_list instrs

(** Load ELF file and return (entry_point, [(addr, instruction)]) *)
let load_elf filename =
  let (info, segments) = load_segments filename in
  let all_instrs = List.concat_map (fun (vaddr, data) ->
    extract_instructions data vaddr
  ) segments in
  (info.entry_point, info.elf_class, all_instrs)

(** Pretty print instruction *)
let pp_instr (addr, instr) =
  Printf.sprintf "0x%08Lx: 0x%08lx" addr instr

(** Test: print all instructions from ELF file *)
let dump_elf filename =
  let (entry, elf_class, instrs) = load_elf filename in
  let class_str = match elf_class with ELF32 -> "ELF32" | ELF64 -> "ELF64" in
  Printf.printf "ELF file: %s\n" filename;
  Printf.printf "Class: %s\n" class_str;
  Printf.printf "Entry point: 0x%Lx\n" entry;
  Printf.printf "Instructions (%d):\n" (List.length instrs);
  List.iter (fun i -> Printf.printf "  %s\n" (pp_instr i)) instrs
