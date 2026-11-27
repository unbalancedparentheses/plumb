import Lake
open Lake DSL

package «plumb» where
  version := v!"0.2.0"

require «lambda-hdl» from git
  "https://github.com/unbalancedparentheses/lambda-hdl.git" @ "9fa7c3bae30b4b9c50eeff41285340f3c97c27e6"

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

lean_exe «plumb-smoke» where
  srcDir := "lean"
  root := `Plumb.SmokeMain
