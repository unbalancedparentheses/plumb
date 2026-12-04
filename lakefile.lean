import Lake
open Lake DSL

package «plumb» where
  version := v!"0.2.0"

require «lambda-hdl» from git
  "https://github.com/unbalancedparentheses/lambda-hdl.git" @ "4df7c56b6a6451cc86fb2cb5cc0822537fa44c99"

@[default_target]
lean_lib «Plumb» where
  srcDir := "lean"
  roots := #[`Plumb]

lean_exe «plumb-emit» where
  srcDir := "lean"
  root := `Plumb.EmitMain

lean_exe «plumb-golden» where
  srcDir := "lean"
  root := `Plumb.GoldenMain

lean_exe «plumb-firmware» where
  srcDir := "lean"
  root := `Plumb.FirmwareMain

lean_exe «plumb-timing» where
  srcDir := "lean"
  root := `Plumb.TimingMain

lean_exe «plumb-smoke» where
  srcDir := "lean"
  root := `Plumb.SmokeMain
