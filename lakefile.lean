import Lake
open Lake DSL

package «Teorema295NormCertificateMod625» where
  moreServerArgs := #["-DautoImplicit=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema295NormCertificateMod625» where
  roots := #[`Teorema295NormCertificateMod625, `Teorema295NormCertificateMod625Verificado]
