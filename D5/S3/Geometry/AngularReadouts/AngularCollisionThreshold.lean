/- GID: D5/S3/Geometry/AngularReadouts/AngularCollisionThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AngularCollisionThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The supremum of signed angular slopes determines the infimum and attainment of half-turn collision angles. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold

open Real Set

/-- Reading a rotated input against a reference with overlap loss a and transverse response b. -/
def reading (a b E : ℝ) : ℝ := (1-a)*cos E + b*sin E

/-- Angular position of a signed slope on the open half turn. -/
def angle (s : ℝ) : ℝ := π/2 - arctan s

/-- Angles at which at least one index has precisely the reference value. -/
def collisions {ι : Type*} (A B : ι → ℝ) : Set ℝ :=
  {E | E ∈ Icc 0 π ∧ ∃ i, reading (A i) (B i) E = cos E}

private theorem inside (s : ℝ) : angle s ∈ Ioo 0 π := by
  have h := arctan_mem_Ioo s
  exact ⟨sub_pos.mpr h.2,by dsimp [angle]; linarith [h.1]⟩

private theorem turning (a b E : ℝ) (ha : 0<a) (hE : E ∈ Icc 0 π) :
    (reading a b E < cos E ↔ E < angle (b/a)) ∧
    (reading a b E = cos E ↔ E = angle (b/a)) := by
  let s := b/a
  have hs : a*s=b := by dsimp [s]; rw [mul_comm,div_mul_cancel₀ _ ha.ne']
  have hc := cos_arctan_pos s
  have htan := tan_arctan s
  rw [tan_eq_sin_div_cos,div_eq_iff hc.ne'] at htan
  have scale : (reading a b E-cos E)*cos (arctan s) = a*sin (E-angle s) := by
    rw [sin_sub, angle, cos_pi_div_two_sub, sin_pi_div_two_sub, htan, ← hs]
    unfold reading
    ring
  have hi := inside s
  change (reading a b E < cos E ↔ E < angle s) ∧ (reading a b E = cos E ↔ E = angle s)
  rcases lt_trichotomy E (angle s) with h | h | h
  · have hn := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h)
      (show -π<E-angle s by linarith [hi.2,hE.1])
    have hw : reading a b E < cos E := by
      have hp : (reading a b E-cos E)*cos (arctan s) < 0 := scale.trans_lt (mul_neg_of_pos_of_neg ha hn)
      exact sub_neg.mp (lt_of_not_ge (fun h => hp.not_ge (mul_nonneg h hc.le)))
    simp [hw,h,hw.ne,h.ne]
  · have hz : reading a b E = cos E := by
      rw [show E - angle s = 0 from sub_eq_zero.mpr h, sin_zero, mul_zero] at scale
      exact sub_eq_zero.mp ((mul_eq_zero.mp scale).resolve_right hc.ne')
    rw [hz,h]
    simp
  · have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
      (show E-angle s<π by linarith [hi.1,hE.2])
    have hw : cos E < reading a b E := by
      have hk : 0 < (reading a b E-cos E)*cos (arctan s) := scale.symm ▸ mul_pos ha hp
      exact sub_pos.mp ((mul_pos_iff_of_pos_right hc).mp hk)
    simp [hw.not_gt,hw.ne',h.not_gt,h.ne']

/-- All possible half-turn collisions have angular infimum π/2 − arctan S.
An index meets the reference there precisely when its slope reaches S. Without a maximizer,
actual collision angles approach from above while every reading stays strictly below at the endpoint. -/
theorem collision_threshold {ι : Type*} [Nonempty ι] (A B : ι → ℝ) (S : ℝ)
    (hA : ∀ i, 0<A i) (hS : IsLUB (range (fun i => B i/A i)) S) :
    IsGLB (collisions A B) (angle S) ∧
    (∀ i E, E ∈ Icc 0 π →
      (reading (A i) (B i) E < cos E ↔ E < angle (B i/A i)) ∧
      (reading (A i) (B i) E = cos E ↔ E = angle (B i/A i))) ∧
    (∀ i, reading (A i) (B i) (angle S) = cos (angle S) ↔ B i/A i=S) ∧
    ((¬∃ i, B i/A i=S) → (∀ i, reading (A i) (B i) (angle S) < cos (angle S)) ∧
      ∀ ε>0, ∃ E ∈ collisions A B, angle S<E ∧ E<angle S+ε) ∧
    (0<S → angle S=arctan (1/S)) := by
  let slope := fun i => B i / A i
  have anti : StrictAnti angle := fun _ _ h => sub_lt_sub_left (arctan_strictMono h) _
  have image_eq : angle '' range slope = collisions A B := by
    ext E
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      have h := inside (slope i)
      have hm : angle (slope i) ∈ Icc 0 π := ⟨h.1.le,h.2.le⟩
      exact ⟨hm,i,((turning _ _ _ (hA i) hm).2).mpr rfl⟩
    · rintro ⟨hE,i,hi⟩
      exact ⟨slope i,mem_range_self i,((turning _ _ _ (hA i) hE).2.mp hi).symm⟩
  have continuous_angle : Continuous angle := continuous_const.sub continuous_arctan
  have glb := hS.isGLB_of_tendsto (anti.antitone.antitoneOn _) (range_nonempty slope)
    continuous_angle.continuousWithinAt
  rw [image_eq] at glb
  have hm : angle S ∈ Icc 0 π := ⟨(inside S).1.le,(inside S).2.le⟩
  have endpoint (i : ι) : reading (A i) (B i) (angle S) = cos (angle S) ↔ slope i=S :=
    (turning _ _ _ (hA i) hm).2.trans ⟨fun h => (anti.injective h).symm,fun h => congrArg angle h.symm⟩
  refine ⟨glb,fun i E hE => turning _ _ E (hA i) hE,endpoint,?_,fun h => ?_⟩
  · intro miss
    have below (i : ι) : slope i<S :=
      (hS.1 (mem_range_self i)).lt_of_ne (fun eq => miss ⟨i,eq⟩)
    refine ⟨fun i => ((turning _ _ _ (hA i) hm).1).mpr (anti (below i)),?_⟩
    intro ε hε
    have absent : angle S ∉ collisions A B := by
      rintro ⟨_,i,hi⟩
      exact miss ⟨i,(endpoint i).mp hi⟩
    exact glb.exists_between' absent (lt_add_of_pos_right _ hε)
  · simpa [angle,one_div] using (arctan_inv_of_pos h).symm

end D5.S3.Geometry.AngularReadouts.AngularCollisionThreshold
