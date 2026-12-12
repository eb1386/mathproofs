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

@[default_target]
lean_lib «parking-excedance-zero-limit» where
  roots := #[`«parking-excedance-zero-limit».Proof]

@[default_target]
lean_lib «xie-xu-eight-points» where
  roots := #[`«xie-xu-eight-points».Proof]

@[default_target]
lean_lib «nakamoto-ozeki-projective-coloring» where
  roots := #[`«nakamoto-ozeki-projective-coloring».Proof]

@[default_target]
lean_lib «perfect-binary-33895686» where
  roots := #[`«perfect-binary-33895686».Proof]

@[default_target]
lean_lib «nakamoto-ozeki-four-color-obstruction» where
  roots := #[`«nakamoto-ozeki-four-color-obstruction».Proof]

@[default_target]
lean_lib «cyclic-hadamard-8835» where
  roots := #[`«cyclic-hadamard-8835».Proof]

@[default_target]
lean_lib «cyclic-hadamard-9423» where
  roots := #[`«cyclic-hadamard-9423».Proof]

@[default_target]
lean_lib «nakamoto-ozeki-nonorientable-coloring» where
  roots := #[`«nakamoto-ozeki-nonorientable-coloring».Proof]

@[default_target]
lean_lib «cyclic-hadamard-9215» where
  roots := #[`«cyclic-hadamard-9215».Proof]

@[default_target]
lean_lib «cyclic-hadamard-4355» where
  roots := #[`«cyclic-hadamard-4355».Proof]

@[default_target]
lean_lib «twin-prime-power-automorphisms» where
  roots := #[`«twin-prime-power-automorphisms».Proof]

@[default_target]
lean_lib «cfh-smaller-counterexample» where
  roots := #[`«cfh-smaller-counterexample».Proof]

@[default_target]
lean_lib «ternary-skew-difference-sets» where
  roots := #[`«ternary-skew-difference-sets».Proof]

@[default_target]
lean_lib «difference-cube-reconstruction» where
  roots := #[`«difference-cube-reconstruction».Proof]

@[default_target]
lean_lib «dickson-order-155» where
  roots := #[`«dickson-order-155».Proof]

@[default_target]
lean_lib «non-group-cubes» where
  roots := #[`«non-group-cubes».Proof]

@[default_target]
lean_lib «krlt-rank-seven-specializations» where
  roots := #[`«krlt-rank-seven-specializations».Proof]

@[default_target]
lean_lib «dickson-seven-even» where
  roots := #[`«dickson-seven-even».Proof]

@[default_target]
lean_lib «garcia-skew-p-groups» where
  roots := #[`«garcia-skew-p-groups».Proof]

@[default_target]
lean_lib «garcia-skew-exponent» where
  roots := #[`«garcia-skew-exponent».Proof]

@[default_target]
lean_lib «russo-356-equivalence» where
  roots := #[`«russo-356-equivalence».Proof]

@[default_target]
lean_lib «djokovic-base-map» where
  roots := #[`«djokovic-base-map».Proof]

@[default_target]
lean_lib «dao-nair-bad-vertices» where
  roots := #[`«dao-nair-bad-vertices».Proof]

@[default_target]
lean_lib «dao-nair-mixed-complement» where
  roots := #[`«dao-nair-mixed-complement».Proof]

@[default_target]
lean_lib «ficarra-iterated-gradients» where
  roots := #[`«ficarra-iterated-gradients».Proof]

@[default_target]
lean_lib «ficarra-complementary-powers» where
  roots := #[`«ficarra-complementary-powers».Proof]

@[default_target]
lean_lib «khan-paley44-erasures» where
  roots := #[`«khan-paley44-erasures».Proof]

@[default_target]
lean_lib «cocyclic-hadamard-5-1a» where
  roots := #[`«cocyclic-hadamard-5-1a».Proof]

@[default_target]
lean_lib «cocyclic-hadamard-68» where
  roots := #[`«cocyclic-hadamard-68».Proof]

@[default_target]
lean_lib «cocyclic-hadamard-76» where
  roots := #[`«cocyclic-hadamard-76».Proof]

@[default_target]
lean_lib «fitzpatrick-okeeffe-prime-squares» where
  roots := #[`«fitzpatrick-okeeffe-prime-squares».Proof]

@[default_target]
lean_lib «khan-paley44-ordinary» where
  roots := #[`«khan-paley44-ordinary».Proof]

@[default_target]
lean_lib «shi-tang-paley-type» where
  roots := #[`«shi-tang-paley-type».Proof]

@[default_target]
lean_lib «jiang-wang-sun-index-one» where
  roots := #[`«jiang-wang-sun-index-one».Proof]

@[default_target]
lean_lib «chen-soa-index-divisibility» where
  roots := #[`«chen-soa-index-divisibility».Proof]

@[default_target]
lean_lib «paired-levels-32» where
  roots := #[`«paired-levels-32».Proof]

@[default_target]
lean_lib «morgan-uddin-order-eight» where
  roots := #[`«morgan-uddin-order-eight».Proof]

@[default_target]
lean_lib «morgan-order-five» where
  roots := #[`«morgan-order-five».Proof]

@[default_target]
lean_lib «boura-five-minimum» where
  roots := #[`«boura-five-minimum».Proof]

@[default_target]
lean_lib «carlet-thornburgh-semibent» where
  roots := #[`«carlet-thornburgh-semibent».Proof]

@[default_target]
lean_lib «carlet-thornburgh-adjoint-zero» where
  roots := #[`«carlet-thornburgh-adjoint-zero».Proof]

@[default_target]
lean_lib «carlet-thornburgh-switched-lift» where
  roots := #[`«carlet-thornburgh-switched-lift».Proof]

@[default_target]
lean_lib «carlet-thornburgh-self-adjoint» where
  roots := #[`«carlet-thornburgh-self-adjoint».Proof]

@[default_target]
lean_lib «bcl-adjoint-dynamics» where
  roots := #[`«bcl-adjoint-dynamics».Proof]

@[default_target]
lean_lib «bcl-four-layer» where
  roots := #[`«bcl-four-layer».Proof]

@[default_target]
lean_lib «bcl-equivalence» where
  roots := #[`«bcl-equivalence».Proof]

@[default_target]
lean_lib «apn-binomial-census» where
  roots := #[`«apn-binomial-census».Proof]

@[default_target]
lean_lib «ekp-binomial» where
  roots := #[`«ekp-binomial».Proof]

@[default_target]
lean_lib «apn-large-order» where
  roots := #[`«apn-large-order».Proof]

@[default_target]
lean_lib «apn-sparse-orders» where
  roots := #[`«apn-sparse-orders».Proof]

@[default_target]
lean_lib «bellini-hermitian» where
  roots := #[`«bellini-hermitian».Proof]

@[default_target]
lean_lib «bellini-gold-radius» where
  roots := #[`«bellini-gold-radius».Proof]

@[default_target]
lean_lib «bellini-gold-component» where
  roots := #[`«bellini-gold-component».Proof]

@[default_target]
lean_lib «tz-hermitian» where
  roots := #[`«tz-hermitian».Proof]

@[default_target]
lean_lib «tz-alternating» where
  roots := #[`«tz-alternating».Proof]

@[default_target]
lean_lib «tz-full-distance» where
  roots := #[`«tz-full-distance».Proof]

@[default_target]
lean_lib «tz-eight» where
  roots := #[`«tz-eight».Proof]

@[default_target]
lean_lib «tz-factors» where
  roots := #[`«tz-factors».Proof]

@[default_target]
lean_lib «bellini-norm» where
  roots := #[`«bellini-norm».Proof]

@[default_target]
lean_lib «norm-cover» where
  roots := #[`«norm-cover».Proof]

@[default_target]
lean_lib «norm-geometry» where
  roots := #[`«norm-geometry».Proof]
