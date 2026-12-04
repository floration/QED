import Lake
open Lake DSL

-- Keep the package key used by the pinned manifest and verified checkpoint.
package lean2me where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib Solutions where
  globs := #[.submodules `Solutions.QEDE060]
