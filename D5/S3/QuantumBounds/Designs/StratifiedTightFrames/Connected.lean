/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Connected
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Connected
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compact permutation-invariant families of real unit norm tight frames. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

open Set

/-- The saturation of finitely many paths to orbit points gives an invariant compact set. -/
theorem compactInvariantOfGenerators {G X : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [MulAction G X] {s : Set X} {x : X}
    (hx : x ∈ s) (hc : ∀ g : G, Continuous (fun y : X => g • y))
    (hs : ∀ g : G, ∀ y ∈ s, g • y ∈ s)
    {T : Set G} (hT : Subgroup.closure T = ⊤)
    (hfix : ∀ g ∈ T, ∃ y, JoinedIn s x y ∧ g • y = y) :
    ∃ K ⊆ s, x ∈ K ∧ IsCompact K ∧ IsPathConnected K ∧
      ∀ (g : G) (y : X), g • y ∈ K ↔ y ∈ K := by
  classical
  have translate (g : G) {a b : X} (p : JoinedIn s a b) :
      JoinedIn s (g • a) (g • b) :=
    (p.map (hc g).continuousOn).mono (by rintro _ ⟨y, hy, rfl⟩; exact hs g y hy)
  let H : Subgroup G :=
    { carrier := {g | JoinedIn s x (g • x)}
      one_mem' := by simpa using JoinedIn.refl hx
      mul_mem' := by
        intro g h hg hh
        exact hg.trans (by simpa only [mul_smul] using translate g hh)
      inv_mem' := by
        intro g hg
        change JoinedIn s x (g⁻¹ • x)
        simpa only [inv_smul_smul] using (translate g⁻¹ hg).symm }
  have hH : Subgroup.closure T ≤ H := (Subgroup.closure_le H).mpr fun g hg => by
    obtain ⟨y, p, hy⟩ := hfix g hg
    exact p.trans (by simpa only [hy] using (translate g p).symm)
  have hpath (g : G) : JoinedIn s x (g • x) :=
    hH (hT.symm ▸ Subgroup.mem_top g)
  let p (g : G) : Path x (g • x) := (hpath g).somePath
  let piece (g h : G) : Set X := range fun t => g • p h t
  let K : Set X := ⋃ g, ⋃ h, piece g h
  have memK (g h : G) (t : unitInterval) : g • p h t ∈ K :=
    mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨h, mem_range_self t⟩⟩
  have xK : x ∈ K := by simpa using memK 1 1 0
  refine ⟨K, ?_, xK, ?_, ⟨x, xK, ?_⟩, ?_⟩
  · intro y hy
    rcases mem_iUnion.mp hy with ⟨g, hy⟩
    rcases mem_iUnion.mp hy with ⟨h, t, rfl⟩
    exact hs g _ ((hpath h).somePath_mem t)
  · exact isCompact_iUnion fun g => isCompact_iUnion fun h =>
      isCompact_range ((hc g).comp (p h).continuous)
  · intro y hy
    rcases mem_iUnion.mp hy with ⟨g, hy⟩
    rcases mem_iUnion.mp hy with ⟨h, t, rfl⟩
    have xg : JoinedIn K x (g • x) :=
      ⟨p g, fun u => by simpa using memK 1 g u⟩
    apply xg.trans
    let : PathConnectedSpace unitInterval :=
      isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc 0 1).isPathConnected
        ⟨0, by simp⟩)
    have hp := isPathConnected_range ((hc g).comp (p h).continuous)
    exact (hp.joinedIn _ (by simpa using (mem_range_self (0 : unitInterval) :
      g • p h 0 ∈ piece g h)) _ (mem_range_self t)).mono fun _ hy =>
        mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨h, hy⟩⟩
  · have stable (g : G) (y : X) (hy : y ∈ K) : g • y ∈ K := by
      rcases mem_iUnion.mp hy with ⟨a, hy⟩
      rcases mem_iUnion.mp hy with ⟨b, t, rfl⟩
      simpa only [mul_smul] using memK (g * a) b t
    intro g y
    exact ⟨fun hy => by simpa using stable g⁻¹ _ hy, stable g y⟩

theorem crossSwapsGenerate {A B : Type*} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] [DecidableEq (A ⊕ B)] :
    Subgroup.closure
      (range (fun ij : A × B => Equiv.swap (α := A ⊕ B) (Sum.inl ij.1) (Sum.inr ij.2))) = ⊤ := by
  let H := Subgroup.closure
    (range (fun ij : A × B => Equiv.swap (α := A ⊕ B) (Sum.inl ij.1) (Sum.inr ij.2)))
  have cross (a : A) (b : B) : Equiv.swap (α := A ⊕ B) (Sum.inl a) (Sum.inr b) ∈ H :=
    Subgroup.subset_closure (mem_range_self (a, b))
  have back (a : A) (b : B) : Equiv.swap (α := A ⊕ B) (Sum.inr b) (Sum.inl a) ∈ H := by
    rw [Equiv.swap_comm (Sum.inr b : A ⊕ B) (Sum.inl a)]
    exact cross a b
  have all (i j : A ⊕ B) : Equiv.swap i j ∈ H := by
    cases i with
    | inl a =>
      cases j with
      | inl a' =>
        obtain ⟨b⟩ := ‹Nonempty B›
        exact SubmonoidClass.swap_mem_trans H (cross a b) (back a' b)
      | inr b => exact cross a b
    | inr b =>
      cases j with
      | inl a => exact back a b
      | inr b' =>
        obtain ⟨a⟩ := ‹Nonempty A›
        exact SubmonoidClass.swap_mem_trans H (back a b) (cross a b')
  change H = ⊤
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap (α := A ⊕ B), Subgroup.closure_le]
  rintro _ ⟨i, j, _, rfl⟩
  exact all i j

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem norm_normalize {w : E} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Two hyperplane reflections give a pointwise continuous path of linear isometries. -/
theorem exists_isometryMotion (hd : 1 < Module.finrank ℝ E) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : unitInterval → (E ≃ₗᵢ[ℝ] E), (∀ w, Continuous (fun t => Q t w)) ∧
      Q 0 = LinearIsometryEquiv.refl ℝ E ∧ Q 1 u = v := by
  by_cases huv : u = v
  · subst v
    exact ⟨fun _ => .refl ℝ E, fun _ => continuous_const, rfl, rfl⟩
  let L : Submodule ℝ E := ℝ ∙ u
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hu0
  have hLp := L.finrank_add_finrank_orthogonal
  obtain ⟨b, hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ Lᗮ by omega)
  have hb0 : (b : E) ≠ 0 := by intro h; exact hb (Subtype.ext h)
  let a : E := ‖(b : E)‖⁻¹ • (b : E)
  let c : E := ‖u - v‖⁻¹ • (u - v)
  have ha : ‖a‖ = 1 := norm_normalize hb0
  have hc : ‖c‖ = 1 := norm_normalize (sub_ne_zero.mpr huv)
  have ha_perp : a ∈ Lᗮ := Lᗮ.smul_mem _ b.property
  have hfix : (ℝ ∙ a)ᗮ.reflection u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp ha_perp)
  have hsend : (ℝ ∙ c)ᗮ.reflection u = v := by
    let reflect (K : Submodule ℝ E) : E ≃ₗᵢ[ℝ] E := Kᗮ.reflection
    have hspan : ℝ ∙ c = ℝ ∙ (u - v) :=
      Submodule.span_singleton_smul_eq
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)))) _
    change reflect (ℝ ∙ c) u = v
    rw [hspan]
    exact Submodule.reflection_sub (hu.trans hv.symm)
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hd
  have hp : JoinedIn (Metric.sphere (0 : E) 1) a c :=
    (isPathConnected_sphere hrank 0 zero_le_one).joinedIn _
      (by simpa [mem_sphere_zero_iff_norm] using ha) _
      (by simpa [mem_sphere_zero_iff_norm] using hc)
  let p : Path a c := hp.somePath
  have pn (t : unitInterval) : ‖p t‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hp.somePath_mem t)
  let R (w : E) := (ℝ ∙ w)ᗮ.reflection
  let Q (t : unitInterval) := (R a).trans (R (p t))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro z
    have hformula (t : unitInterval) :
        Q t z = R a z - (2 : ℝ) • ⟪p t, R a z⟫_ℝ • p t := by
      change (ℝ ∙ p t)ᗮ.reflection (R a z) = _
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, pn t]
      simp [two_smul, sub_eq_add_neg, add_comm]
    simp_rw [hformula]
    exact continuous_const.sub (continuous_const.smul
      ((p.continuous.inner continuous_const).smul p.continuous))
  · simp [Q, R, Submodule.reflection_trans_reflection]
  · simpa only [Q, R, LinearIsometryEquiv.trans_apply, p.target, hfix] using hsend

end Geometry

section Frames

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


def relabel (σ : Equiv.Perm ι) (f : ι → E) : ι → E := f ∘ σ.symm

local instance : MulAction (Equiv.Perm ι) (ι → E) where
  smul := relabel
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem isUNTF_relabel [Fintype ι] {f : ι → E} (hf : IsVectorUNTF f)
    (σ : Equiv.Perm ι) : IsVectorUNTF (relabel σ f) := by
  obtain ⟨hn, c, hc, ht⟩ := hf
  refine ⟨fun i => hn _, c, hc, fun z => ?_⟩
  change (∑ i, ⟪f (σ.symm i), z⟫_ℝ ^ 2) = c * ‖z‖ ^ 2
  rw [← ht z]
  exact σ.symm.sum_comp (fun i => ⟪f i, z⟫_ℝ ^ 2)

private theorem isUNTF_sumElim {A B : Type*} [Fintype A] [Fintype B]
    (b : OrthonormalBasis A ℝ E) {f : B → E} (hf : IsVectorUNTF f) (Q : E ≃ₗᵢ[ℝ] E) :
    IsVectorUNTF (Sum.elim b (fun j => Q (f j))) := by
  obtain ⟨hn, c, hc, ht⟩ := hf
  refine ⟨?_, 1 + c, by positivity, fun z => ?_⟩
  · intro i
    cases i with
    | inl j => exact b.orthonormal.norm_eq_one j
    | inr j => simpa using hn j
  · rw [Fintype.sum_sum_type]
    change (∑ i, ⟪b i, z⟫_ℝ ^ 2) + (∑ j, ⟪Q (f j), z⟫_ℝ ^ 2) =
      (1 + c) * ‖z‖ ^ 2
    have hinner (j : B) : ⟪Q (f j), z⟫_ℝ = ⟪f j, Q.symm z⟫_ℝ := by
      calc
        _ = ⟪Q (f j), Q (Q.symm z)⟫_ℝ := by rw [Q.apply_symm_apply]
        _ = _ := Q.inner_map_map _ _
    simp_rw [hinner]
    rw [b.sum_sq_inner_right, ht, Q.symm.norm_map, add_mul, one_mul]

/-- The union of an orthonormal basis and a real UNTF belongs to a compact,
path-connected relabeling-invariant subset of the real UNTFs. -/
theorem compactInvariantFrames {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [FiniteDimensional ℝ E] (hd : 1 < Module.finrank ℝ E)
    (b : OrthonormalBasis A ℝ E) {f : B → E} (hf : IsVectorUNTF f) :
    ∃ K : Set ((A ⊕ B) → E), (∀ g ∈ K, IsVectorUNTF g) ∧ Sum.elim b f ∈ K ∧
      IsCompact K ∧ IsPathConnected K ∧
      ∀ (σ : Equiv.Perm (A ⊕ B)) g, relabel σ g ∈ K ↔ g ∈ K := by
  classical
  let s : Set ((A ⊕ B) → E) := {g | IsVectorUNTF g}
  let base : (A ⊕ B) → E := Sum.elim b f
  have hb : base ∈ s := isUNTF_sumElim b hf (.refl ℝ E)
  have hcontinuous (σ : Equiv.Perm (A ⊕ B)) :
      Continuous (fun g : (A ⊕ B) → E => σ • g) :=
    continuous_pi (fun k => continuous_apply (σ.symm k))
  refine compactInvariantOfGenerators hb hcontinuous (fun σ _ hg => isUNTF_relabel hg σ)
    crossSwapsGenerate ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  obtain ⟨Q, hQ, hstart, hfinish⟩ :=
    exists_isometryMotion hd (hf.1 j) (b.orthonormal.norm_eq_one i)
  let frame (t : unitInterval) : (A ⊕ B) → E := Sum.elim b (fun k => Q t (f k))
  have start : frame 0 = base := by
    dsimp only [frame, base]
    rw [hstart]
    rfl
  have hframe : Continuous frame := by
    apply continuous_pi
    intro k
    cases k with
    | inl k => exact continuous_const
    | inr k => exact hQ _
  refine ⟨frame 1, ⟨⟨⟨frame, hframe⟩, start, rfl⟩,
    fun t => isUNTF_sumElim b hf (Q t)⟩, ?_⟩
  change relabel (Equiv.swap (Sum.inl i) (Sum.inr j)) (frame 1) = frame 1
  funext k
  change frame 1 ((Equiv.swap (Sum.inl i) (Sum.inr j)).symm k) = frame 1 k
  have heq : frame 1 (Sum.inr j) = frame 1 (Sum.inl i) := hfinish
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · simpa only [h₁] using heq
  · simpa only [h₂] using heq.symm
  · rfl

end Frames

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
