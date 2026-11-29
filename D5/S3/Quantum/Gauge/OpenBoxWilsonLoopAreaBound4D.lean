/- GID: D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp rectangular filling area and normalized finite-matrix Wilson bounds. -/

import D5.S3.Analytic.Hyperbolic.RealTanhNonneg
import D5.S3.Quantum.Gauge.PlanarWilsonLoopAreaLaw
import Mathlib.Algebra.Field.ZMod

/-! # Rectangular filling area and finite-matrix Wilson bounds

A rectangle's projected filling forces a plaquette over every cell in its
footprint. Splitting a filling into a minimal subfilling and a closed
complement bounds the normalized Wilson expectation for any finite binary
matrix and boundary vector.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
noncomputable section

namespace D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D

open Matrix Omega.CubicalBox
open D5.S3.Quantum.Gauge.PlanarWilsonLoopAreaLaw

-- Use the ring instance for ZMod coefficients in the surface statements.
attribute [-instance] ZMod.instField

section FiniteSurfaces

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]

/-- Fillings that contain no filling with strictly smaller support. -/
def minimalFillings (M : Matrix P E (ZMod 2)) (c : E → ZMod 2) : Finset (P → ZMod 2) :=
  (fillings M c).filter fun S =>
    ∀ T ∈ fillings M c, plaquetteSupport T ⊆ plaquetteSupport S →
      plaquetteSupport S ⊆ plaquetteSupport T

/-- The weighted sum over minimal fillings and closed surfaces with disjoint supports. -/
def disjointFillingSum (M : Matrix P E (ZMod 2)) (t : ℝ) (c : E → ZMod 2) : ℝ :=
  ∑ s ∈ ((minimalFillings M c) ×ˢ (fillings M 0)).filter
      (fun s => Disjoint (plaquetteSupport s.1) (plaquetteSupport s.2)),
    t ^ (plaquetteSupport s.1).card * t ^ (plaquetteSupport s.2).card

omit [DecidableEq E] in
private theorem one_le_closedSurfaceSum (M : Matrix P E (ZMod 2)) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ surfaceSum M t 0 := by
  have hzero : (0 : P → ZMod 2) ∈ fillings M 0 := by simp [fillings]
  simpa [surfaceSum, plaquetteSupport] using
    (Finset.single_le_sum (f := fun S : P → ZMod 2 => t ^ (plaquetteSupport S).card)
      (fun _ _ => pow_nonneg ht _) hzero)

private theorem plaquetteSupport_sub {S T : P → ZMod 2}
    (hTS : plaquetteSupport T ⊆ plaquetteSupport S) :
    plaquetteSupport (S - T) = plaquetteSupport S \ plaquetteSupport T := by
  have bit (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
  ext p
  by_cases hT : T p = 0
  · simp [plaquetteSupport, hT]
  · have hS : S p ≠ 0 := by
      simpa [plaquetteSupport] using hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hT⟩)
    have hp : S p = T p := ((bit _).resolve_left hS).trans ((bit _).resolve_left hT).symm
    simp [plaquetteSupport, hp, hT]

omit [DecidableEq E] in
private theorem exists_minimalFilling_subset (M : Matrix P E (ZMod 2)) (c : E → ZMod 2)
    {S : P → ZMod 2} (hS : S ∈ fillings M c) :
    ∃ T ∈ minimalFillings M c, plaquetteSupport T ⊆ plaquetteSupport S := by
  let candidates := (fillings M c).filter fun T => plaquetteSupport T ⊆ plaquetteSupport S
  obtain ⟨T, hT, hmin⟩ := candidates.exists_min_image (fun T => (plaquetteSupport T).card)
    ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
  obtain ⟨hTc, hTS⟩ := Finset.mem_filter.mp hT
  refine ⟨T, Finset.mem_filter.mpr ⟨hTc, ?_⟩, hTS⟩
  intro U hU hUT
  exact (Finset.eq_of_subset_of_card_le hUT
    (hmin U (Finset.mem_filter.mpr ⟨hU, hUT.trans hTS⟩))).ge

omit [DecidableEq E] in
private theorem surfaceSum_le_disjointFillingSum (M : Matrix P E (ZMod 2))
    (c : E → ZMod 2) {t : ℝ} (ht : 0 ≤ t) :
    surfaceSum M t c ≤ disjointFillingSum M t c := by
  classical
  choose T hT hTS using fun S : (fillings M c) => exists_minimalFilling_subset M c S.property
  let split (S : (fillings M c)) := (T S, (S : P → ZMod 2) - T S)
  let weight (s : (P → ZMod 2) × (P → ZMod 2)) :=
    t ^ (plaquetteSupport s.1).card * t ^ (plaquetteSupport s.2).card
  -- Addition recovers the original surface from the chosen pair.
  have hsplit : Function.Injective split := by
    intro S U h
    apply Subtype.ext
    simpa [split, add_comm (T S), add_comm (T U)] using
      congrArg (fun s : (P → ZMod 2) × (P → ZMod 2) => s.1 + s.2) h
  have split_disjoint (S : fillings M c) :
      Disjoint (plaquetteSupport (T S)) (plaquetteSupport (↑S - T S)) := by
    rw [plaquetteSupport_sub (hTS S)]
    exact Finset.disjoint_sdiff
  unfold surfaceSum disjointFillingSum
  rw [← Finset.sum_attach (fillings M c)]
  refine Finset.sum_le_sum_of_injOn (g := weight) split hsplit.injOn ?_ ?_ ?_
  · intro s hs
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT S, ?_⟩, split_disjoint S⟩
    have hSc := (Finset.mem_filter.mp S.property).2
    have hTc := (Finset.mem_filter.mp (Finset.mem_filter.mp (hT S)).1).2
    simp [split, fillings, Matrix.mulVec_sub, hSc, hTc]
  · intro S _
    have hunion : plaquetteSupport (T S) ∪ plaquetteSupport (↑S - T S) = plaquetteSupport ↑S := by
      rw [plaquetteSupport_sub (hTS S), Finset.union_sdiff_of_subset (hTS S)]
    dsimp [weight, split]
    rw [← pow_add, ← Finset.card_union_of_disjoint (split_disjoint S), hunion]
  · intro s _ _
    exact mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _)

omit [DecidableEq E] in
private theorem disjointFillingSum_le_minimal_mul_closed (M : Matrix P E (ZMod 2))
    (c : E → ZMod 2) {t : ℝ} (ht : 0 ≤ t) :
    disjointFillingSum M t c ≤ (∑ T ∈ minimalFillings M c, t ^ (plaquetteSupport T).card) *
      surfaceSum M t 0 := by
  classical
  unfold disjointFillingSum surfaceSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => mul_nonneg (pow_nonneg ht _) (pow_nonneg ht _))

end FiniteSurfaces

/-- The rectangle filling attains the lower area bound for its prescribed boundary. -/
theorem rectangle_filling_minimum_area {d : ℕ} {w : Fin d → ℕ} (r : Rectangle w) :
    (incidence w)ᵀ *ᵥ r.filling = r.perimeter ∧
      (plaquetteSupport r.filling).card = r.width * r.height ∧
      ∀ S : Plaquette w → ZMod 2, (incidence w)ᵀ *ᵥ S = r.perimeter →
        r.width * r.height ≤ (Finset.univ.filter fun p => S p ≠ 0).card := by
  classical
  refine ⟨r.loop_eq_perimeter, r.filling_support_card, ?_⟩
  intro S h
  have exists_cell (q : Fin r.width × Fin r.height) :
      ∃ p : Plaquette w, (p.1.1 = (r.i, r.j) ∧
        (p.1.2 r.i).val = (r.corner r.i).val + q.1.val ∧
        (p.1.2 r.j).val = (r.corner r.j).val + q.2.val) ∧ S p ≠ 0 := by
    have sameBoundary := h.trans r.loop_eq_perimeter.symm
    have parity := (projectedCoefficient_eq_of_boundary_eq r.i r.j r.ordered _ _ sameBoundary).trans
      (r.projected_filling q)
    by_contra! empty
    have zero : projectedCoefficient r.i r.j ((r.corner r.i).val + q.1.val)
        ((r.corner r.j).val + q.2.val) S = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      split
      · exact empty p ‹_›
      · rfl
    rw [zero] at parity
    exact zero_ne_one parity
  choose f hf hn using exists_cell
  have inj : Function.Injective f := by
    intro q q' he
    have hi := (hf q).2.1.symm.trans (he ▸ (hf q').2.1)
    have hj := (hf q).2.2.symm.trans (he ▸ (hf q').2.2)
    exact Prod.ext (Fin.ext (Nat.add_left_cancel hi)) (Fin.ext (Nat.add_left_cancel hj))
  have bound := Finset.card_le_card_of_injOn f
    (s := Finset.univ) (t := Finset.univ.filter fun p => S p ≠ 0)
    (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn q⟩) inj.injOn
  simpa using bound

/-- At nonnegative coupling the Wilson expectation is nonnegative and bounded by the normalized
disjoint pair sum, which is bounded by the inclusion-minimal filling sum. -/
theorem strong_coupling_minimal_surface_expansion_bound
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (M : Matrix P E (ZMod 2)) (c : E → ZMod 2) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ wilsonExpectation M β c ∧
      wilsonExpectation M β c ≤
        disjointFillingSum M (Real.tanh β) c / surfaceSum M (Real.tanh β) 0 ∧
      disjointFillingSum M (Real.tanh β) c / surfaceSum M (Real.tanh β) 0 ≤
        ∑ S ∈ minimalFillings M c, Real.tanh β ^ (plaquetteSupport S).card := by
  have ht := Analytic.Hyperbolic.RealTanhNonneg.tanh_nonneg hβ
  have hden : 0 < surfaceSum M (Real.tanh β) 0 :=
    zero_lt_one.trans_le (one_le_closedSurfaceSum M ht)
  rw [wilsonExpectation_eq_surfaceRatio]
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg ht _) hden.le,
    div_le_div_of_nonneg_right (surfaceSum_le_disjointFillingSum M c ht) hden.le,
    (div_le_iff₀ hden).mpr (disjointFillingSum_le_minimal_mul_closed M c ht)⟩

end D5.S3.Quantum.Gauge.OpenBoxWilsonLoopAreaBound4D
