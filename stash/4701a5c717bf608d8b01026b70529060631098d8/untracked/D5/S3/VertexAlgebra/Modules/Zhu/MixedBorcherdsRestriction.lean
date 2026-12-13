/- GID: D5/S3/VertexAlgebra/Modules/Zhu/MixedBorcherdsRestriction
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/Zhu/MixedBorcherdsRestriction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigidity of mixed Borcherds coefficients from one nonzero input pair. -/

import D5.S3.VertexAlgebra.Modules.Zhu.ModuleOneModeTopSpan

/-! Determination of mixed intertwiner coefficients by one nonzero input pair. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.IntertwinerZhuTop

open StateFieldResidueReconstruction (integerBinomial)
open scoped BigOperators

variable {V U Y X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup X] [Module ℂ X]
  {A : Modes V U U} {C : Modes V Y Y} {B : Modes V X X}
  {I J : Modes U Y X}

/-- Agreement on every coefficient at one nonzero pair determines the intertwiner.
The iterate identity propagates vanishing in the first input, and the coefficient
commutator propagates it in the second. Cf. Abe–Dong–Li, arXiv:math/0310425,
Propositions 2.8–2.9. -/
theorem Borcherds.eq_of_pair_eq
    (jacobiI : Borcherds A C B I) (jacobiJ : Borcherds A C B J)
    (truncA : ModuleModesLowerTruncated A) (truncC : ModuleModesLowerTruncated C)
    (irreducibleA : NoProperModeStableSubmodule A)
    (irreducibleC : NoProperModeStableSubmodule C)
    {u₀ : U} {w₀ : Y} (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (agree : ∀ q : ℤ, I q u₀ w₀ = J q u₀ w₀) : I = J := by
  classical
  let D : Modes U Y X := I - J
  have D_apply (q : ℤ) (u : U) (w : Y) : D q u w = I q u w - J q u w := by
    simp only [D, Pi.sub_apply, LinearMap.sub_apply]
  have jacobiD : Borcherds A C B D := by
    intro a u w m q r
    obtain ⟨hi, hf, hs, hI⟩ := jacobiI a u w m q r
    obtain ⟨ji, jf, js, hJ⟩ := jacobiJ a u w m q r
    have iterate_sub : iterateTerm A D a u w m q r =
        fun i => iterateTerm A I a u w m q r i - iterateTerm A J a u w m q r i := by
      funext i
      simp only [iterateTerm, D_apply, smul_sub]
    have first_sub : firstTerm B D a u w m q r =
        fun i => firstTerm B I a u w m q r i - firstTerm B J a u w m q r i := by
      funext i
      simp only [firstTerm, D_apply, map_sub, smul_sub]
    have second_sub : secondTerm C D a u w m q r =
        fun i => secondTerm C I a u w m q r i - secondTerm C J a u w m q r i := by
      funext i
      simp only [secondTerm, D_apply, smul_sub]
    rw [iterate_sub, first_sub, second_sub]
    refine ⟨hi.sub ji, hf.sub jf, hs.sub js, ?_⟩
    rw [finsum_sub_distrib hi ji, finsum_sub_distrib hf jf, finsum_sub_distrib hs js, hI, hJ]
    exact sub_sub_sub_comm _ _ _ _
  let K : Submodule ℂ U := ⨅ q : ℤ, LinearMap.ker ((D q).flip w₀)
  have memK (u : U) : u ∈ K ↔ ∀ q : ℤ, D q u w₀ = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
  have stableK : ModeStable A K := by
    intro a n u hu
    have vanish := (memK u).mp hu
    obtain ⟨p, hp⟩ := truncC a w₀
    obtain ⟨N, hN⟩ := truncA a u
    have input_zero (i : ℕ) : C (p + i) a w₀ = 0 := hp _ (by omega)
    have descend (d : ℕ) : ∀ r : ℤ, (N - r).toNat = d →
        ∀ q : ℤ, D q (A r a u) w₀ = 0 := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro r hr q
        by_cases hbound : N ≤ r
        · simp [hN r hbound]
        obtain ⟨_, _, _, law⟩ := jacobiD a u w₀ p (q - p) r
        have first_zero (i : ℕ) : firstTerm B D a u w₀ p (q - p) r i = 0 := by
          simp [firstTerm, vanish]
        have second_zero (i : ℕ) : secondTerm C D a u w₀ p (q - p) r i = 0 := by
          simp [secondTerm, input_zero]
        have tail_zero (i : ℕ) (hi : i ≠ 0) :
            iterateTerm A D a u w₀ p (q - p) r i = 0 := by
          have hlt : (N - (r + (i : ℤ))).toNat < d := by omega
          simp only [iterateTerm, ih _ hlt (r + (i : ℤ)) rfl, smul_zero]
        rw [finsum_eq_single _ 0 tail_zero, finsum_eq_zero_of_forall_eq_zero first_zero,
          finsum_eq_zero_of_forall_eq_zero second_zero, sub_zero] at law
        have hindex : p + (q - p) = q := by omega
        simpa [iterateTerm, integerBinomial, hindex] using law
    exact (memK (A n a u)).mpr (descend _ n rfl)
  have K_top : K = ⊤ := by
    refine irreducibleA K stableK ?_
    intro hbot
    have hmem : u₀ ∈ K := (memK u₀).mpr fun q =>
      (D_apply q u₀ w₀).trans (sub_eq_zero.mpr (agree q))
    rw [hbot, Submodule.mem_bot] at hmem
    exact hu₀ hmem
  let L : Submodule ℂ Y := ⨅ u : U, ⨅ q : ℤ, LinearMap.ker (D q u)
  have memL (w : Y) : w ∈ L ↔ ∀ (u : U) (q : ℤ), D q u w = 0 := by
    simp only [L, Submodule.mem_iInf, LinearMap.mem_ker]
  have stableL : ModeStable C L := by
    intro a m w hw
    have vanish := (memL w).mp hw
    apply (memL (C m a w)).mpr
    intro u q
    have law := (coefficient_commutator jacobiD a u w m q).2
    have iterate_zero (i : ℕ) : iterateTerm A D a u w m q 0 i = 0 := by
      simp [iterateTerm, vanish]
    rw [vanish u q, map_zero, finsum_eq_zero_of_forall_eq_zero iterate_zero, add_zero] at law
    exact law.symm
  have L_top : L = ⊤ := by
    refine irreducibleC L stableL ?_
    intro hbot
    have hmem : w₀ ∈ L := (memL w₀).mpr fun u => by
      apply (memK u).mp
      rw [K_top]
      exact Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at hmem
    exact hw₀ hmem
  funext q
  apply LinearMap.ext₂
  intro u w
  have hw : w ∈ L := by
    rw [L_top]
    exact Submodule.mem_top
  exact sub_eq_zero.mp ((D_apply q u w).symm.trans ((memL w).mp hw u q))

end D5.S3.VertexAlgebra.IntertwinerZhuTop
