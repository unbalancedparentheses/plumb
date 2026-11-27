import Lake
open Lake DSL

package «plumb» where
  version := v!"0.1.0"

require «sparkle» from git
  "https://github.com/Verilean/sparkle.git" @ "161e821ee1f1c2b37da578f4f26c55d1315c1651"

@[default_target]
lean_lib «Plumb» where
  srcDir := "lean"
  roots := #[`Plumb]

lean_exe «plumb-golden» where
  srcDir := "lean"
  root := `Plumb.GoldenMain

lean_exe «plumb-smoke» where
  srcDir := "lean"
  root := `Plumb.SmokeMain
