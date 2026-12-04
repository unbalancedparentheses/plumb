{
  description = "Plumb: Formally verified, cycle-exact protocol emulator ASIC in Lean 4 + LambdaHDL";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system:
          f {
            pkgs = import nixpkgs { inherit system; };
          });
    in {
      devShells = forAllSystems ({ pkgs }:
        let
          leanRelease =
            let
              sys = pkgs.stdenv.hostPlatform.system;
              asset = {
                "x86_64-linux" = {
                  name = "linux";
                  sha256 = "0l0vjmyvnzv3hm2wj3vxqdhz9pr4l557188ilpxydfmllric1map";
                };
              }.${sys} or (throw "Unsupported system ${sys}; add sha256 for Lean v4.32.1");
            in pkgs.stdenv.mkDerivation {
              pname = "lean4-release";
              version = "4.32.1";
              src = pkgs.fetchurl {
                url = "https://github.com/leanprover/lean4/releases/download/v4.32.1/lean-4.32.1-${asset.name}.tar.zst";
                sha256 = asset.sha256;
              };
              nativeBuildInputs = [ pkgs.zstd ]
                ++ pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.autoPatchelfHook ];
              buildInputs = pkgs.lib.optionals pkgs.stdenv.isLinux [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
              autoPatchelfIgnoreMissingDeps = true;
              dontConfigure = true;
              dontBuild = true;
              dontStrip = true;
              dontFixup = pkgs.stdenv.isDarwin;
              unpackPhase = "tar --zstd -xf $src";
              installPhase = "mkdir -p $out && cp -R lean-4.32.1-${asset.name}/. $out/";
            };
          pythonEnv = pkgs.python3.withPackages (ps: [
            ps.cocotb
            ps.pytest
            ps.apycula   # gowin_pack: Tang Nano 20K bitstreams
          ]);
        in {
          default = pkgs.mkShell {
            packages = with pkgs; [
              leanRelease
              clang
              gcc
              gnumake
              git
              verilator
              iverilog
              yosys
              sby
              z3
              nextpnr
              trellis      # ecppll / ecppack: ULX3S PLL and bitstreams
              openfpgaloader
              openroad     # OpenSTA (`sta`): routed-netlist timing + SDF (test/run_timed_gl.sh)
              pythonEnv
            ];
            shellHook = ''
              export CC=cc
              export CXX=c++
            '';
          };
        });
    };
}
