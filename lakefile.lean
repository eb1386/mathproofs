import Lake
open Lake DSL

package mathproofs where
  leanOptions := #[⟨`warningAsError, true⟩]

require "leanprover-community" / "mathlib" @ git "v4.36.0"
