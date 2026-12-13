/- GID: D5/S3/VertexAlgebra/Modules/Zhu/IntertwinerTopDetection
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/Zhu/IntertwinerTopDetection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Top detection for graded intertwiner coefficients. -/

import D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerZhuTop

/-!
# Detection of ordinary intertwiners by their top coefficients

This is the coefficient argument in T. Abe, *Fusion rules for the free bosonic
orbifold vertex operator algebra*, arXiv:math/9907120v1, Proposition 2.10.
The two module hypotheses express one-mode generation of the second input
and the separation supplied by the restricted dual of the output in Abe's proof.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.IntertwinerZhuTop

open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

noncomputable section

variable {V U Y X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup X] [Module ℂ X]
  {GV : ℤ → Submodule ℂ V} {GU : ℤ → Submodule ℂ U}
  {GY : ℤ → Submodule ℂ Y} {GX : ℤ → Submodule ℂ X}
  {A : Modes V U U} {C : Modes V Y Y} {B : Modes V X X} {I : Modes U Y X}

/-- The second input is linearly spanned by single modes of homogeneous states
on vectors in its degree-zero summand. -/
def OneModeTopSpan (C : Modes V Y Y) (GV : ℤ → Submodule ℂ V)
    (GY : ℤ → Submodule ℂ Y) : Prop :=
  Submodule.span ℂ {v | ∃ (k m : ℤ) (a : GV k) (w : GY 0), C m a w = v} = ⊤

/-- Pairings against the graded top after one output mode separate output vectors. -/
def OneModeTopSeparation (B : Modes V X X) (GX : ℤ → Submodule ℂ X)
    [DirectSum.Decomposition GX] : Prop :=
  ∀ x : X, (∀ (a : V) (m : ℤ) (ℓ : Module.Dual ℂ (GX 0)),
    ℓ (topProjection GX (B m a x)) = 0) → x = 0

/-- The full finite commutator from mixed Jacobi at r = 0, with any integer m. -/
theorem coefficient_commutator (jacobi : Borcherds A C B I)
    (a : V) (u : U) (w : Y) (m q : ℤ) :
    Function.HasFiniteSupport (iterateTerm A I a u w m q 0) ∧
    B m a (I q u w) = I q u (C m a w) + ∑ᶠ j, iterateTerm A I a u w m q 0 j := by
  obtain ⟨hfinite, _, _, hjacobi⟩ := jacobi a u w m q 0
  have hchoose (j : ℕ) (hj : j ≠ 0) : integerBinomial 0 j = 0 := by
    have hlt : 0 < j := Nat.pos_of_ne_zero hj
    rw [integerBinomial, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt hlt]
    simp
  have hfirst : (∑ᶠ j, firstTerm B I a u w m q 0 j) = B m a (I q u w) := by
    rw [finsum_eq_single _ 0]
    · simp [firstTerm, integerBinomial]
    · intro j hj
      simp [firstTerm, hchoose j hj]
  have hsecond : (∑ᶠ j, secondTerm C I a u w m q 0 j) = I q u (C m a w) := by
    rw [finsum_eq_single _ 0]
    · simp [secondTerm, integerBinomial, epsilon]
    · intro j hj
      simp [secondTerm, hchoose j hj]
  rw [hfirst, hsecond] at hjacobi
  exact ⟨hfinite, (eq_add_of_sub_eq hjacobi.symm).trans (add_comm _ _)⟩

variable [DirectSum.Decomposition GX]

private theorem topProjection_eq_zero_of_mem {n : ℤ} {x : X}
    (hx : x ∈ GX n) (hn : n ≠ 0) : topProjection GX x = 0 := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne GX hx hn

/-- Project the entire iterate sum to the output top using its finite support. -/
private theorem topProjection_coefficient_commutator (jacobi : Borcherds A C B I)
    (a : V) (u : U) (w : Y) (m q : ℤ) :
    topProjection GX (B m a (I q u w)) =
      topProjection GX (I q u (C m a w)) +
        ∑ᶠ j, topProjection GX (iterateTerm A I a u w m q 0 j) := by
  obtain ⟨hfinite, hcomm⟩ := coefficient_commutator jacobi a u w m q
  rw [hcomm, map_add]
  exact congrArg (topProjection GX (I q u (C m a w)) + ·)
    ((topProjection GX).toAddMonoidHom.map_finsum hfinite)

/-- A mode of strictly positive degree has zero projection to the output top. -/
private theorem topProjection_mode_of_pos (hB : Shifts B GV GX GX)
    (hX : Nonnegative GX) {k m : ℤ} {a : V} (ha : a ∈ GV k)
    (hpos : 0 < k - m - 1) (x : X) : topProjection GX (B m a x) = 0 := by
  have hmap : (topProjection GX).comp (B m a) = 0 := by
    apply DirectSum.decompose_lhom_ext GX
    intro d
    apply LinearMap.ext
    intro z
    change topProjection GX (B m a (z : X)) = 0
    by_cases hd : d < 0
    · have hbot : GX d ≤ ⊥ := (hX d hd).le
      have hz : (z : X) ∈ (⊥ : Submodule ℂ X) := hbot z.property
      rw [Submodule.mem_bot] at hz
      rw [hz, map_zero, map_zero]
    · exact topProjection_eq_zero_of_mem (hB (n := m) ha z.property) (by omega)
  exact DFunLike.congr_fun hmap x

variable [DirectSum.Decomposition GU]

/-- The homogeneous top coefficients control every coefficient on the second top
after projection to the output top. -/
theorem topProjection_on_second_top_eq_zero (hI : Shifts I GU GY GX)
    (hzero : ∀ (d : ℤ) (u : GU d) (w : GY 0), I (d - 1) u w = 0)
    (q : ℤ) (u : U) (w : GY 0) : topProjection GX (I q u w) = 0 := by
  have hmap : (topProjection GX).comp ((I q).flip (w : Y)) = 0 := by
    apply DirectSum.decompose_lhom_ext GU
    intro d
    apply LinearMap.ext
    intro v
    change topProjection GX (I q (v : U) (w : Y)) = 0
    by_cases hq : q = d - 1
    · rw [hq, hzero d v w, map_zero]
    · exact topProjection_eq_zero_of_mem (hI (n := q) v.property w.property) (by omega)
  exact DFunLike.congr_fun hmap u

/-- The projected commutator propagates top vanishing from the second top
to the whole second input. -/
theorem topProjection_eq_zero_of_top_coefficients (jacobi : Borcherds A C B I)
    (hC : Shifts C GV GY GY) (hB : Shifts B GV GX GX) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX) (hspan : OneModeTopSpan C GV GY)
    (hzero : ∀ (d : ℤ) (u : GU d) (w : GY 0), I (d - 1) u w = 0)
    (q : ℤ) (u : U) (w : Y) : topProjection GX (I q u w) = 0 := by
  have htop := topProjection_on_second_top_eq_zero hI hzero
  let f := (topProjection GX).comp (I q u)
  have hker : Submodule.span ℂ {v | ∃ (k m : ℤ) (a : GV k) (z : GY 0), C m a z = v}
      ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, m, a, z, rfl⟩
    change topProjection GX (I q u (C m a z)) = 0
    have hz : C m a z ∈ GY (k - m - 1) := by
      simpa only [add_zero] using hC (n := m) a.property z.property
    rcases lt_trichotomy 0 (k - m - 1) with hpos | hzeroShift | hneg
    · have hcomm := topProjection_coefficient_commutator (GX := GX) jacobi a u z m q
      have hleft := topProjection_mode_of_pos hB hX a.property hpos (I q u z)
      simpa [hleft, iterateTerm, htop] using hcomm.symm
    · rw [← hzeroShift] at hz
      exact htop q u ⟨C m a z, hz⟩
    · rw [hY _ hneg, Submodule.mem_bot] at hz
      rw [hz, map_zero, map_zero]
  have hw : w ∈ Submodule.span ℂ
      {v | ∃ (k m : ℤ) (a : GV k) (z : GY 0), C m a z = v} := by
    rw [hspan]
    exact Submodule.mem_top
  exact hker hw

/-- An arbitrary intertwiner vanishes if all its homogeneous first-input top
coefficients vanish and the two module actions satisfy the stated hypotheses. -/
theorem eq_zero_of_top_coefficients (jacobi : Borcherds A C B I)
    (hC : Shifts C GV GY GY) (hB : Shifts B GV GX GX) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX) (hspan : OneModeTopSpan C GV GY)
    (hsep : OneModeTopSeparation B GX)
    (hzero : ∀ (d : ℤ) (u : GU d) (w : GY 0), I (d - 1) u w = 0) :
    I = 0 := by
  have hall := topProjection_eq_zero_of_top_coefficients jacobi hC hB hI hY hX hspan hzero
  funext q
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro w
  change I q u w = 0
  apply hsep
  intro a m ℓ
  have hcomm := topProjection_coefficient_commutator (GX := GX) jacobi a u w m q
  have hmode : topProjection GX (B m a (I q u w)) = 0 := by
    simpa [iterateTerm, hall] using hcomm
  rw [hmode, map_zero]

/-- Detection applies directly to vanishing of the linear top evaluation. -/
theorem eq_zero_of_topMode_eq_zero (jacobi : Borcherds A C B I)
    (hC : Shifts C GV GY GY) (hB : Shifts B GV GX GX) (hI : Shifts I GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX) (hspan : OneModeTopSpan C GV GY)
    (hsep : OneModeTopSeparation B GX) (hzero : topMode I GU GY GX = 0) :
    I = 0 := by
  apply eq_zero_of_top_coefficients jacobi hC hB hI hY hX hspan hsep
  intro d u w
  rw [← topMode_homogeneous hI u.property w, hzero]
  rfl

/-- Here `F p` is the coefficient of `z^(-p-1)`, with support on the ordinary
coset σ + ℤ for σ = hU + y - x. The Jacobi premise is equivalent to the full
physical coefficient identity by `borcherds_iff_physical`. -/
theorem physical_eq_zero_of_top_coefficients
    {F : ℂ → U →ₗ[ℂ] Y →ₗ[ℂ] X} {hU y x : ℂ}
    (jacobi : Borcherds A C B (shiftedModes F (hU + y - x)))
    (hC : Shifts C GV GY GY) (hB : Shifts B GV GX GX)
    (hF : Shifts (shiftedModes F (hU + y - x)) GU GY GX)
    (hY : Nonnegative GY) (hX : Nonnegative GX) (hspan : OneModeTopSpan C GV GY)
    (hsep : OneModeTopSeparation B GX)
    (hsupport : ∀ p : ℂ, (∀ n : ℤ, p ≠ hU + y - x + (n : ℂ)) → F p = 0)
    (hzero : ∀ (d : ℤ) (u : GU d) (w : GY 0), F ((hU + (d : ℂ)) + y - x - 1) u w = 0) :
    F = 0 := by
  have hshift : shiftedModes F (hU + y - x) = 0 := by
    apply eq_zero_of_topMode_eq_zero jacobi hC hB hF hY hX hspan hsep
    apply DirectSum.decompose_lhom_ext GU
    intro d
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (topMode (shiftedModes F (hU + y - x)) GU GY GX (u : U) w : X) = 0
    rw [topMode_physical_homogeneous F hF u.property, hzero d u w]
  funext p
  by_cases hp : ∃ n : ℤ, p = hU + y - x + (n : ℂ)
  · obtain ⟨n, rfl⟩ := hp
    exact congrFun hshift n
  · exact hsupport p (fun n hn => hp ⟨n, hn⟩)

end

end D5.S3.VertexAlgebra.IntertwinerZhuTop

#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.coefficient_commutator
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.topProjection_eq_zero_of_top_coefficients
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eq_zero_of_top_coefficients
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eq_zero_of_topMode_eq_zero
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.physical_eq_zero_of_top_coefficients
