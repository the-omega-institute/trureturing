/- GID: D5/S3/VertexAlgebra/StateField/C48LowerPairTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The vacuum and conformal-line pair traces for primary modes at c=48. -/

import D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction

/-! Creation and the primary Virasoro commutator evaluate the raising modes on the
two lower-grade generators. The invariant form then evaluates the returning modes. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : StateFieldVertexAlgebra V}

namespace C48MixedPrimaryTrace

/-- The trace of the two orders of the pair after moving it to the lower grade. -/
def lowerPairTrace (G : Grading F) {h k : ℤ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (d : ℤ) : ℂ :=
  LinearMap.trace ℂ (G.grade d) (G.modeProduct ha hb d 3 + G.modeProduct hb ha d 3)

end C48MixedPrimaryTrace

namespace C48LowerPairTrace

open C48MixedPrimaryTrace (lowerPairTrace)

local notation "μ" => modesOfStateField F.stateField

/-- The normalized invariant form and the two one-dimensional grades used in the reduction. -/
structure LowerGrades (G : Grading F) (ω : V) (form : BilinForm ℂ V) : Prop where
  vacuum_span : G.grade 0 = Submodule.span ℂ {F.vacuum}
  conformal_span : G.grade 2 = Submodule.span ℂ {ω}
  symmetric : form.IsSymm
  vacuum_norm : form F.vacuum F.vacuum = 1
  conformal_norm : form ω ω = 24

variable (F) in
/-- The primary commutator on the vacuum and the invariant-form adjoint for odd weight. -/
structure OddPrimaryModes (ω : V)
    (form : BilinForm ℂ V) (h : ℤ) (a : V) : Prop where
  commutator_vacuum : ∀ m j : ℤ,
    μ (m + 1) ω (μ j a F.vacuum) - μ j a (μ (m + 1) ω F.vacuum) =
      (((m + 1) * (h - 1) - j : ℤ) : ℂ) • μ (m + j) a F.vacuum
  adjoint : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (2 * h - 2 - j) a y)

private theorem trace_of_span_singleton {S : Submodule ℂ V} {u : V}
    (hS : S = Submodule.span ℂ {u}) (form : BilinForm ℂ V) (hn : form u u ≠ 0)
    (T : Module.End ℂ S) :
    LinearMap.trace ℂ S T =
      form (T ⟨u, hS ▸ Submodule.mem_span_singleton_self u⟩ : V) u / form u u := by
  have hu : u ∈ S := hS ▸ Submodule.mem_span_singleton_self u
  have hne : u ≠ 0 := by
    intro h
    exact hn (by simp [h])
  let gen : S := ⟨u, hu⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq hS) (T gen).property)
  have hgen : T gen = c • gen := Subtype.ext hc.symm
  have hT : T = c • LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp ((le_of_eq hS) x.property)
    have hx : x = z • gen := Subtype.ext hz.symm
    rw [hx, map_smul, hgen, LinearMap.smul_apply, LinearMap.id_apply, smul_comm z c]
  have hdim : Module.finrank ℂ S = 1 := hS ▸ finrank_span_singleton hne
  have : FiniteDimensional ℂ S := hS ▸ FiniteDimensional.span_singleton ℂ u
  change LinearMap.trace ℂ S T = form (T gen : V) u / form u u
  rw [hT, map_smul, LinearMap.trace_id, hdim, Nat.cast_one, smul_eq_mul, mul_one,
    LinearMap.smul_apply, LinearMap.id_apply]
  change c = form (c • u) u / form u u
  rw [form.map_smul₂, smul_eq_mul, mul_div_cancel_right₀ _ hn]

private theorem lowerTrace_of_raising_modes (G : Grading F)
    {d h k : ℤ} {u a b ω : V} {form : BilinForm ℂ V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (hS : G.grade d = Submodule.span ℂ {u}) (hn : form u u ≠ 0) (hs : form.IsSymm)
    (aModes : OddPrimaryModes F ω form h a) (bModes : OddPrimaryModes F ω form k b)
    (α β : ℂ) (upA : μ (h + d - 3 - 1) a u = α • a)
    (upB : μ (k + d - 3 - 1) b u = β • b) :
    lowerPairTrace G ha hb d = -(2 * α * β) * form a b / form u u := by
  unfold lowerPairTrace
  rw [trace_of_span_singleton hS form hn]
  congr 1
  change form (μ (h + 3 - d - 1) a (μ (k + d - 3 - 1) b u) +
    μ (k + 3 - d - 1) b (μ (h + d - 3 - 1) a u)) u = _
  have idx (w : ℤ) : 2 * w - 2 - (w + 3 - d - 1) = w + d - 3 - 1 := by omega
  rw [form.map_add₂, aModes.adjoint (h + 3 - d - 1), bModes.adjoint (k + 3 - d - 1),
    idx h, idx k, upA, upB, form.map_smul₂, form.map_smul₂, map_smul, map_smul, hs.eq b a]
  simp only [smul_eq_mul]
  ring

private theorem on_conformal {ω a : V} {form : BilinForm ℂ V} {h : ℤ} (hh : 2 ≤ h)
    (modes : OddPrimaryModes F ω form h a) :
    μ (h - 2) a ω = ((2 * h - 3 : ℤ) : ℂ) • μ (h - 4) a F.vacuum := by
  have hc : μ (h - 2) a F.vacuum = 0 := F.creativity _ _ (by omega)
  have hw : μ (-1) ω F.vacuum = ω := F.creation _
  have H := modes.commutator_vacuum (-2) (h - 2)
  rw [show (-2 : ℤ) + 1 = -1 by decide, hc, hw, map_zero, zero_sub,
    show (-2 : ℤ) + (h - 2) = h - 4 by omega,
    show (-1 : ℤ) * (h - 1) - (h - 2) = -(2 * h - 3) by omega,
    Int.cast_neg, neg_smul] at H
  exact neg_injective H

private theorem three_on_conformal {ω a : V} {form : BilinForm ℂ V}
    (modes : OddPrimaryModes F ω form 3 a) : μ 1 a ω = (3 : ℂ) • a := by
  have H := on_conformal (by decide) modes
  norm_num at H
  exact H.trans (congrArg (fun x : V => (3 : ℂ) • x) (F.creation a))

private theorem five_on_conformal {ω a : V} {form : BilinForm ℂ V}
    (modes : OddPrimaryModes F ω form 5 a) : μ 3 a ω = 0 := by
  have H := on_conformal (by decide) modes
  norm_num at H
  have hc : μ 1 a F.vacuum = 0 := F.creativity _ _ (by decide)
  rw [H, hc, smul_zero]

variable {G : Grading F} {ω : V} {form : BilinForm ℂ V}

/-- For two weight-three primaries the raising modes act by three on the conformal
line and by creation on the vacuum. The two returning orders add. -/
theorem weightThree_lower_traces (H : LowerGrades G ω form)
    {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 3)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 3 b) :
    lowerPairTrace G ha hb 2 = (-3 / 4 : ℂ) * form a b ∧
    lowerPairTrace G ha hb 0 = -2 * form a b := by
  constructor
  · rw [lowerTrace_of_raising_modes G ha hb H.conformal_span (by rw [H.conformal_norm]; norm_num)
      H.symmetric aModes bModes 3 3 (three_on_conformal aModes) (three_on_conformal bModes),
      H.conformal_norm]
    ring
  · rw [lowerTrace_of_raising_modes G ha hb H.vacuum_span (by rw [H.vacuum_norm]; norm_num)
      H.symmetric aModes bModes 1 1 (by simpa [modesOfStateField] using F.creation a)
      (by simpa [modesOfStateField] using F.creation b),
      H.vacuum_norm]
    ring

/-- Odd-primary raising modes of weights at least four kill both lower-grade generators. -/
theorem high_odd_primary_lower_traces (H : LowerGrades G ω form)
    {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (hh : 4 ≤ h) (hk : 4 ≤ k)
    (aModes : OddPrimaryModes F ω form h a) (bModes : OddPrimaryModes F ω form k b) :
    lowerPairTrace G ha hb 2 = 0 ∧ lowerPairTrace G ha hb 0 = 0 := by
  have killConformal {w : ℤ} {v : V} (hw : 4 ≤ w)
      (modes : OddPrimaryModes F ω form w v) : μ (w - 2) v ω = 0 := by
    have kill : μ (w - 4) v F.vacuum = 0 := F.creativity v (w - 4) (by omega)
    rw [on_conformal (by omega) modes, kill, smul_zero]
  constructor
  · rw [lowerTrace_of_raising_modes G ha hb H.conformal_span (by rw [H.conformal_norm]; norm_num)
      H.symmetric aModes bModes 0 0
      (by simpa only [show h + 2 - 3 - 1 = h - 2 by omega, zero_smul] using
        killConformal hh aModes)
      (by simpa only [show k + 2 - 3 - 1 = k - 2 by omega, zero_smul] using
        killConformal hk bModes)]
    simp
  · rw [lowerTrace_of_raising_modes G ha hb H.vacuum_span (by rw [H.vacuum_norm]; norm_num)
      H.symmetric aModes bModes 0 0
      (by rw [zero_smul]; exact F.creativity a (h + 0 - 3 - 1) (by omega))
      (by rw [zero_smul]; exact F.creativity b (k + 0 - 3 - 1) (by omega))]
    simp

/-- The weight-five raising modes kill both lower-grade generators. -/
theorem weightFive_lower_traces (H : LowerGrades G ω form)
    {a b : V} (ha : a ∈ G.grade 5) (hb : b ∈ G.grade 5)
    (aModes : OddPrimaryModes F ω form 5 a) (bModes : OddPrimaryModes F ω form 5 b) :
    lowerPairTrace G ha hb 2 = 0 ∧ lowerPairTrace G ha hb 0 = 0 :=
  high_odd_primary_lower_traces H ha hb (by decide) (by decide) aModes bModes

/-- The weight-five mode kills each lower-grade generator on the way up, and
its adjoint makes the weight-five return to each lower line vanish as well. -/
theorem mixed_lower_traces (H : LowerGrades G ω form)
    {a b : V} (ha : a ∈ G.grade 3) (hb : b ∈ G.grade 5)
    (aModes : OddPrimaryModes F ω form 3 a) (bModes : OddPrimaryModes F ω form 5 b) :
    lowerPairTrace G ha hb 2 = 0 ∧ lowerPairTrace G ha hb 0 = 0 := by
  constructor
  · rw [lowerTrace_of_raising_modes G ha hb H.conformal_span (by rw [H.conformal_norm]; norm_num)
      H.symmetric aModes bModes 3 0 (three_on_conformal aModes)
      (by simp [five_on_conformal bModes])]
    simp
  · rw [lowerTrace_of_raising_modes G ha hb H.vacuum_span (by rw [H.vacuum_norm]; norm_num)
      H.symmetric aModes bModes 1 0
      (by simpa [modesOfStateField] using F.creation a)
      (by simpa [modesOfStateField] using F.creativity b 1 (by decide))]
    simp

#print axioms weightThree_lower_traces
#print axioms weightFive_lower_traces
#print axioms mixed_lower_traces

end C48LowerPairTrace

end

end D5.S3.VertexAlgebra.StateField
