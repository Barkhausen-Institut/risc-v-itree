{
  description = "A denotational specification for RISC-V using Interaction Trees";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils, ... }: let

    risc-v-itree-fun = { lib, mkCoqDerivation, coq, ITree, stdpp, coq-record-update, flocq,
                         ExtLib, paco, mathcomp-ssreflect,
                         simple-io, QuickChick, ceres, hierarchy-builder, coq-elpi }: mkCoqDerivation rec {
      pname = "risc-v-itree";
      propagatedBuildInputs = [ ITree stdpp coq-record-update flocq
                                ExtLib paco flocq mathcomp-ssreflect
                                simple-io QuickChick ceres hierarchy-builder coq-elpi ];
      defaultVersion = "0.0.1";
      release."0.0.1" = {
      	sha256 = "";
        src = (lib.cleanSourceWith {
          src = lib.cleanSource ./.;
          filter = let inherit (lib) hasSuffix; in path: type:
            (! hasSuffix ".gitignore" path)
            && (! hasSuffix "flake.nix" path)
            && (! hasSuffix "flake.lock" path)
            && (! hasSuffix "_build" path)
            && (! hasSuffix "vellvm" path)
            && (! hasSuffix "koika" path);
        });
      };

#      dontDetectOcamlConflicts = true;
      useDune = true;

      meta = {
          description = "Coq formalisation of RISC-V semantics via ITrees";
      };
    };

  in flake-utils.lib.eachDefaultSystem (system: let
    pkgs = import nixpkgs {
      inherit system;
      overlays = [ self.overlays.default ];
    };

    # Just use the default coqPackages_9_0 which has OCaml 4.14.2
    # We'll document that Vellvm needs to be rebuilt with this version
    customCoqPackages = pkgs.coqPackages_9_0;
  in {
    devShells = rec {
      # Shell for rebuilding Vellvm with OCaml 4.14.2
      vellvm = pkgs.mkShell {
        buildInputs = with pkgs; [
          customCoqPackages.coq.ocaml
          opam
          gnused
          clang
          git
        ];
        shellHook = ''
          # Disable opam sandboxing entirely
          export OPAMNOSANDBOX=1

          # Remove /usr/bin from PATH to avoid the git stub
          export PATH=$(echo "$PATH" | tr ':' '\n' | grep -v '^/usr/bin$' | tr '\n' ':' | sed 's/:$//')

          # Add nix git to the front of PATH
          export PATH="${pkgs.git}/bin:$PATH"

          echo "=== Vellvm rebuild environment with OCaml 4.14.2 ==="
          echo ""
          echo "OCaml version: $(ocaml -version)"
          echo "Git: $(which git)"
          echo "Git version: $(git --version)"
          echo ""
          echo "Steps to rebuild Vellvm:"
          echo "1. cd vellvm"
          echo "2. opam switch create . ocaml-base-compiler.4.14.2 --no-install"
          echo "3. eval \$(opam env)"
          echo "4. opam repo add rocq-released https://rocq-prover.org/opam/released"
          echo "5. opam install -y --deps-only ."
          echo "6. cd src && make clean && make all -j\$(sysctl -n hw.ncpu)"
        '';
      };

      default = pkgs.mkShell {
        inputsFrom = [ self.packages.${system}.risc-v-itree ];
        buildInputs = with customCoqPackages; [
          coq
        ];
        shellHook = ''
          # Create Koika symlink for ROCQPATH (ROCQPATH expects Koika/ subdir)
          mkdir -p $PWD/koika/_build/default/rocq
          ln -sfn $PWD/koika/_build/default/coq $PWD/koika/_build/default/rocq/Koika
          ln -sfn $PWD/koika/_build/default/examples/rv $PWD/koika/_build/default/rocq/rv
          export ROCQPATH="${customCoqPackages.coq}/lib/coq/user-contrib:$PWD/vellvm/src/rocq:$PWD/koika/_build/default/rocq"
          export COQPATH="$PWD/vellvm/src/rocq:$PWD/koika/_build/default/rocq:$COQPATH"
        '';
      };
    };

    packages = {
      risc-v-itree = customCoqPackages.risc-v-itree;
      default = self.packages.${system}.risc-v-itree;
    };
  }) // {
    # NOTE: To use this flake, apply the following overlay to nixpkgs and use
    # the injected package from its respective coqPackages_VER attribute set!
    overlays.default = final: prev: let
      injectPkg = name: set:
        prev.${name}.overrideScope (self: _: {
          risc-v-itree = self.callPackage risc-v-itree-fun {};
        });
    in (nixpkgs.lib.mapAttrs injectPkg {
      inherit (final) coqPackages_9_0;
    });
  };
}
