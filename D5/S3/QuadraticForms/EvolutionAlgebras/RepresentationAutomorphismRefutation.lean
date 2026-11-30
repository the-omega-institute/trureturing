/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/RepresentationAutomorphismRefutation.claim
   digest: A perfect evolution algebra with nontrivial automorphisms admits no faithful representation. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import D5.S3.QuadraticForms.EvolutionAlgebras.TightPAlgebraHopfRefutation

/-!
# Faithful representations and automorphisms

The second sentence of Question 38 proposes an equivalence. A perfect evolution
algebra over the field with two elements has a nonidentity automorphism and a
subalgebra whose representation equations prevent injectivity.
-/

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.RepresentationAutomorphismRefutation

open DerivationAnnihilatorObstruction (IsEvolutionAlgebra)
open DerivationAnnihilatorObstruction.Annihilator (square)
open TightPAlgebraHopfRefutation (Involution pProduct)

universe u

/-- The four terms in the representation law, with the starred arguments explicit. -/
private def fourTerm {K B : Type*} [SMul K B] [Mul B] [Add B]
    (l m n r : K) (X Z Y T : B) : B :=
  l • (X * Y) + m • (X * T) + n • (Z * Y) + r • (Z * T)

private theorem pProduct_expansion {K : Type} {B : Type u} [Field K] [NonUnitalCommRing B] [Module K B]
    (p : Fin 4 → K) (s : Involution K B) (X Y : B) :
    pProduct p s X Y = fourTerm (p 0) (p 1) (p 2) (p 3) X (s.hom X) Y (s.hom Y) :=
  rfl

/-- Every multiplicative linear automorphism is the identity. -/
def TrivialAut {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ g : V ≃ₗ[K] V, (∀ a b, g (μ a b) = μ (g a) (g b)) → g = LinearEquiv.refl K V

/-- Exclude every faithful representation, including into nonunital targets. -/
def NoFaithfulRepresentation.{v, w} {K : Type} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ (B : Type w) [NonUnitalCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B]
    (p : Fin 4 → K) (s : Involution K B) (ρ : V →ₗ[K] B), Function.Injective ρ →
    (∀ a b, ρ (μ a b) = pProduct p s (ρ a) (ρ b)) → False

/-- The proposed equivalence for perfect finite-dimensional evolution algebras. -/
def claim : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (μ : V →ₗ[K] V →ₗ[K] V),
    IsEvolutionAlgebra μ → square μ = ⊤ →
    (TrivialAut μ ↔ NoFaithfulRepresentation.{0, 0} μ)

local notation "𝔽" => ZMod 2

section Obstruction

variable {B : Type u} [NonUnitalCommRing B] [Module 𝔽 B]

private theorem coeff_cases : ∀ q : 𝔽, q = 0 ∨ q = 1 := by decide

private theorem coeff_add_self (q : 𝔽) : q + q = 0 :=
  (show ∀ a : 𝔽, a + a = 0 from by decide) q

private theorem add_self_zero (U : B) : U + U = 0 := by
  calc
    U + U = ((1 : 𝔽) + 1) • U := by rw [add_smul, one_smul]
    _ = 0 := by rw [coeff_add_self, zero_smul]

private theorem eq_of_add_eq_zero {U V : B} (h : U + V = 0) : U = V :=
  add_right_cancel (h.trans (add_self_zero V).symm)

omit [Module 𝔽 B] in
private theorem zero_of_idempotent_orthogonal {X Y W : B}
    (hX : X * X = X) (hY : Y * Y = X + W)
    (hXY : X * Y = 0) (hXW : X * W = 0) : X = 0 := by
  have h := congrArg (fun z => X * z) hY
  change X * (Y * Y) = X * (X + W) at h
  rwa [← mul_assoc, hXY, zero_mul, mul_add, hX, hXW, add_zero, eq_comm] at h

private theorem square_of_equal_mixed {U V W S : B}
    (hmix : U * V = U * W) (hV : V * V + V * W = U + S) : U * U = U * S := by
  apply eq_of_add_eq_zero
  calc
    U * U + U * S = U * (U + S) := (mul_add U U S).symm
    _ = U * (V * V + V * W) := congrArg (fun z => U * z) hV.symm
    _ = 0 := by
      rw [mul_add, ← mul_assoc U V V, mul_comm V W, ← mul_assoc U W V,
        ← hmix, add_self_zero]

private theorem obstruction_equal_outer (a b c : 𝔽) (X Z Y T : B)
    (hX : fourTerm a b c a X Z X Z = X)
    (hZ : fourTerm a b c a Z X Z X = Z)
    (hY : fourTerm a b c a Y T Y T = X + Y)
    (hT : fourTerm a b c a T Y T Y = Z + T)
    (hXY : fourTerm a b c a X Z Y T = 0) : X = 0 := by
  have diagSwap (U V : B) : fourTerm a b c a U V U V = fourTerm a b c a V U V U := by
    unfold fourTerm
    rw [mul_comm V U]
    abel
  have hXZ : X = Z := hX.symm.trans ((diagSwap X Z).trans hZ)
  subst Z
  have hYT : Y = T := add_left_cancel (hY.symm.trans ((diagSwap Y T).trans hT))
  subst T
  have collapse (U V : B) : fourTerm a b c a U U V V = (b + c) • (U * V) := by
    calc
      fourTerm a b c a U U V V = (a + a) • (U * V) + (b + c) • (U * V) := by
        simp only [fourTerm, add_smul]
        abel
      _ = _ := by rw [coeff_add_self, zero_smul, zero_add]
  rw [collapse] at hX hY hXY
  rcases coeff_cases (b + c) with h | h
  · simpa only [h, zero_smul] using hX.symm
  · simp only [h, one_smul] at hX hY hXY
    exact zero_of_idempotent_orthogonal hX hY hXY hXY

private theorem obstruction_unequal_outer (starred : Bool) (b c : 𝔽) (X Z Y T : B)
    (hX : (if starred then Z * Z else X * X) + (b + c) • (X * Z) = X)
    (hZ : (if starred then X * X else Z * Z) + (b + c) • (Z * X) = Z)
    (hY : (if starred then T * T else Y * Y) + (b + c) • (Y * T) = X + Y)
    (hT : (if starred then Y * Y else T * T) + (b + c) • (T * Y) = Z + T)
    (hXY : fourTerm 1 b c 0 X Z Y T = 0)
    (hYX : fourTerm 1 b c 0 Y T X Z = 0)
    (hTZ : fourTerm 1 b c 0 T Y Z X = 0) : X = 0 := by
  have hxy : X * Y + b • (X * T) + c • (Z * Y) = 0 := by
    simpa only [fourTerm, one_smul, zero_smul, add_zero] using hXY
  have hyx : X * Y + c • (X * T) + b • (Z * Y) = 0 := by
    simpa only [fourTerm, one_smul, zero_smul, add_zero, mul_comm Y X, mul_comm Y Z,
      mul_comm T X, add_right_comm] using hYX
  have htz : Z * T + b • (X * T) + c • (Z * Y) = 0 := by
    simpa only [fourTerm, one_smul, zero_smul, add_zero, mul_comm T Z, mul_comm T X,
      mul_comm Y Z] using hTZ
  have hswap : X * Y = Z * T :=
    add_right_cancel (add_right_cancel (hxy.trans htz.symm))
  by_cases hbc : b = c
  · subst c
    simp only [coeff_add_self, zero_smul, add_zero] at hX hZ hY hT
    have hsquared : (X * X) * (Y * Y) = (Z * Z) * (T * T) := by
      calc
        (X * X) * (Y * Y) = (X * Y) * (X * Y) := by ac_rfl
        _ = (Z * T) * (Z * T) := by rw [hswap]
        _ = (Z * Z) * (T * T) := by ac_rfl
    have hXZ : X = Z := by
      apply add_right_cancel (b := Z * T)
      cases starred <;> simp at hX hZ hY hT <;>
        simpa only [hX, hZ, hY, hT, mul_add, hswap] using hsquared
    subst Z
    have hm : X * Y = X * T := hswap
    rw [← hm, add_assoc, add_self_zero, add_zero] at hxy
    cases starred
    · exact zero_of_idempotent_orthogonal hX hY hxy hxy
    · exact zero_of_idempotent_orthogonal hX hY (hm.symm.trans hxy) hxy
  · have hsum : b + c = 1 := by
      rcases coeff_cases b with rfl | rfl <;> rcases coeff_cases c with rfl | rfl
      · exact (hbc rfl).elim
      · decide
      · decide
      · exact (hbc rfl).elim
    have hmixed : X * Y = X * T ∧ X * Y = Z * Y := by
      rcases coeff_cases b with rfl | rfl <;> rcases coeff_cases c with rfl | rfl
      · exact (hbc rfl).elim
      · exact ⟨eq_of_add_eq_zero (by simpa using hyx), eq_of_add_eq_zero (by simpa using hxy)⟩
      · exact ⟨eq_of_add_eq_zero (by simpa using hxy), eq_of_add_eq_zero (by simpa using hyx)⟩
      · exact (hbc rfl).elim
    simp only [hsum, one_smul] at hX hZ hY hT
    have hmixZ : Z * T = Z * Y := hswap.symm.trans hmixed.2
    have hSquares : X * X = X * Y ∧ Z * Z = Z * T := by
      cases starred
      · exact ⟨square_of_equal_mixed hmixed.1 hY, square_of_equal_mixed hmixZ hT⟩
      · simp only [ite_true] at hY hT
        exact ⟨square_of_equal_mixed hmixed.1.symm (by simpa only [mul_comm T Y] using hY),
          square_of_equal_mixed hmixZ.symm (by simpa only [mul_comm Y T] using hT)⟩
    have hsq : X * X = Z * Z := hSquares.1.trans (hswap.trans hSquares.2.symm)
    have hXZ : X = Z := by
      refine hX.symm.trans (Eq.trans ?_ hZ)
      rw [mul_comm Z X]
      cases starred <;> simp [hsq]
    subst Z
    cases starred <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true, add_self_zero] using hX.symm

private theorem fourTerm_swap {K R : Type*} [SMul K R] [Mul R] [AddCommMonoid R]
    (l m n r : K) (X Z Y T : R) :
    fourTerm l m n r X Z Y T = fourTerm r n m l Z X T Y := by
  unfold fourTerm
  abel

/-- The A₃,₁ obstruction of Cabrera Casado et al., Theorem 3.10, over 𝔽₂. -/
private theorem obstruction (p : Fin 4 → 𝔽) (s : Involution 𝔽 B) (X Y : B)
    (hX : pProduct p s X X = X) (hY : pProduct p s Y Y = X + Y)
    (hXY : pProduct p s X Y = 0) (hYX : pProduct p s Y X = 0) : X = 0 := by
  have star_p (U V : B) :
      s.hom (pProduct p s U V) = pProduct p s (s.hom U) (s.hom V) := by
    simp only [pProduct, map_add, map_smul, map_mul]
  have hZ := congrArg s.hom hX
  have hT := congrArg s.hom hY
  have hZT := congrArg s.hom hXY
  have hTZ := congrArg s.hom hYX
  simp only [star_p, map_add, map_zero] at hZ hT hZT hTZ
  simp only [pProduct_expansion, s.involutive X, s.involutive Y] at hX hY hXY hYX hZ hT hZT hTZ
  generalize p 1 = m, p 2 = n at hX hY hXY hYX hZ hT hZT hTZ
  rcases coeff_cases (p 0) with h₀ | h₀ <;> rcases coeff_cases (p 3) with h₃ | h₃ <;>
    simp only [h₀, h₃] at hX hY hXY hYX hZ hT hZT hTZ
  · exact obstruction_equal_outer 0 m n X (s.hom X) Y (s.hom Y) hX hZ hY hT hXY
  · have diag (U V : B) :
        fourTerm 0 m n 1 U V U V = V * V + (n + m) • (U * V) := by
      simp only [fourTerm, zero_smul, zero_add, one_smul, mul_comm V U, add_smul]
      abel
    rw [diag] at hX hZ hY hT
    simp only [fourTerm_swap (0 : 𝔽) m n 1] at hYX hZT hTZ
    exact obstruction_unequal_outer true n m X (s.hom X) Y (s.hom Y) hX hZ hY hT hZT hTZ hYX
  · have diag (U V : B) :
        fourTerm 1 m n 0 U V U V = U * U + (m + n) • (U * V) := by
      simp only [fourTerm, one_smul, zero_smul, add_zero, mul_comm V U, add_smul, add_assoc]
    rw [diag] at hX hZ hY hT
    exact obstruction_unequal_outer false m n X (s.hom X) Y (s.hom Y) hX hZ hY hT hXY hYX hTZ
  · exact obstruction_equal_outer 1 m n X (s.hom X) Y (s.hom Y) hX hZ hY hT hXY

end Obstruction

private abbrev A := Fin 3 → 𝔽

private def multiply (u v : A) : A :=
  ![u 0 * v 0 + u 2 * v 2, u 1 * v 1 + u 2 * v 2, u 2 * v 2]

private def μ : A →ₗ[𝔽] A →ₗ[𝔽] A :=
  LinearMap.mk₂ 𝔽 multiply
    (by intro u v z; funext i; fin_cases i <;> simp [multiply] <;> ring)
    (by intro c u v; funext i; fin_cases i <;> simp [multiply, smul_eq_mul] <;> ring)
    (by intro u v z; funext i; fin_cases i <;> simp [multiply] <;> ring)
    (by intro c u v; funext i; fin_cases i <;> simp [multiply, smul_eq_mul] <;> ring)

private def e (i : Fin 3) : A := Pi.single i 1

private theorem μ_evolution : IsEvolutionAlgebra (k := 𝔽) (V := A) μ := by
  refine ⟨?_, ⟨Fin 3, Pi.basisFun 𝔽 (Fin 3), ?_⟩⟩
  · intro u v
    funext i
    fin_cases i <;> simp [μ, multiply, mul_comm]
  · intro i j hij
    simp only [Pi.basisFun_apply]
    change μ (e i) (e j) = 0
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

private theorem e₀_sq : μ (e 0) (e 0) = e 0 := by decide
private theorem e₁_sq : μ (e 1) (e 1) = e 1 := by decide
private theorem e₂_sq : μ (e 2) (e 2) = e 0 + e 1 + e 2 := by decide

private theorem μ_perfect : square (k := 𝔽) (V := A) μ = ⊤ := by
  have mem (u v : A) : μ u v ∈ square (k := 𝔽) (V := A) μ :=
    Submodule.subset_span ⟨u, v, rfl⟩
  have h₀ : e 0 ∈ square (k := 𝔽) (V := A) μ := e₀_sq ▸ mem (e 0) (e 0)
  have h₁ : e 1 ∈ square (k := 𝔽) (V := A) μ := e₁_sq ▸ mem (e 1) (e 1)
  have h₂ : e 2 ∈ square (k := 𝔽) (V := A) μ := by
    have h := (square μ).sub_mem (e₂_sq ▸ mem (e 2) (e 2)) ((square μ).add_mem h₀ h₁)
    simpa using h
  apply top_unique
  rw [← (Pi.basisFun 𝔽 (Fin 3)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  simp only [Pi.basisFun_apply]
  change e i ∈ square (k := 𝔽) (V := A) μ
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private def swap : A ≃ₗ[𝔽] A :=
  LinearEquiv.piCongrLeft' 𝔽 (fun _ : Fin 3 => 𝔽) (Equiv.swap 0 1)

private theorem swap_mul (u v : A) : swap (μ u v) = μ (swap u) (swap v) := by
  have h₂ : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  funext i
  fin_cases i <;> simp [swap, LinearEquiv.piCongrLeft'_apply, μ, multiply, h₂]

private theorem swap_ne_id : swap ≠ LinearEquiv.refl 𝔽 A := by
  intro h
  have he := congrArg (fun g : A ≃ₗ[𝔽] A => g (e 0) 0) h
  exact (by decide : swap (e 0) 0 ≠ (LinearEquiv.refl 𝔽 A) (e 0) 0) he

private theorem μ_no_faithful_representation : NoFaithfulRepresentation.{0, u} μ := by
  intro B _ _ _ _ p s ρ hρ hmap
  let x : A := e 0 + e 1
  let y : A := e 2
  have hxx : μ x x = x := by decide
  have hyy : μ y y = x + y := e₂_sq
  have hxy : μ x y = 0 := by decide
  have hyx : μ y x = 0 := by decide
  have hx : x ≠ 0 := by decide
  have hX := (hmap x x).symm
  have hY := (hmap y y).symm
  have hXY := (hmap x y).symm
  have hYX := (hmap y x).symm
  rw [hxx] at hX
  rw [hyy, map_add] at hY
  rw [hxy, map_zero] at hXY
  rw [hyx, map_zero] at hYX
  have hz := obstruction p s (ρ x) (ρ y) hX hY hXY hYX
  exact hx (hρ (hz.trans ρ.map_zero.symm))

theorem result : ¬ claim := by
  intro h
  have he := h 𝔽 A μ μ_evolution μ_perfect
  exact swap_ne_id (he.mpr μ_no_faithful_representation.{0} swap swap_mul)

end D5.S3.QuadraticForms.EvolutionAlgebras.RepresentationAutomorphismRefutation
