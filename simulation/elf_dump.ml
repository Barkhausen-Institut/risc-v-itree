(** ELF Dump Utility

    Simple tool to inspect ELF files and dump their contents.
    Useful for debugging and verifying ELF loading.

    Usage: elf_dump <elf_file>
*)

let () =
  if Array.length Sys.argv < 2 then begin
    Printf.eprintf "Usage: %s <elf_file>\n" Sys.argv.(0);
    exit 1
  end;
  let filename = Sys.argv.(1) in
  try
    Elf_loader.dump_elf filename
  with
  | Sys_error msg ->
    Printf.eprintf "Error: %s\n" msg;
    exit 1
  | Failure msg ->
    Printf.eprintf "Error: %s\n" msg;
    exit 1
