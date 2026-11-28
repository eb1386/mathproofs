import Lake
open Lake DSL

package mathproofs where
  leanOptions := #[⟨`warningAsError, true⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

@[default_target]
lean_lib «esperet-stehlik-transversal» where
  roots := #[`«esperet-stehlik-transversal».Proof]

@[default_target]
lean_lib «erz-three-patterns» where
  roots := #[`«erz-three-patterns».Proof]
