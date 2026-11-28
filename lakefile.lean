import Lake
open Lake DSL

package mathproofs where
  leanOptions := #[⟨`warningAsError, true⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

@[default_target]
lean_lib «esperet-stehlik-transversal» where
  roots := #[`«esperet-stehlik-transversal».Proof]
