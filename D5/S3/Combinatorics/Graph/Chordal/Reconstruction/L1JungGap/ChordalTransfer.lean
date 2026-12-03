/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/ChordalTransfer
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient Jung bounds supply placements for chordal residual extension. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ContactReduction
import D5.S3.Combinatorics.Graph.Chordal.ChordalOrderedResidualExtension

/-! # Ambient Jung centers in chordal residual extension -/

namespace SimpleGraph.L1JungGap

open ChordalResidualExtension (Skew Triangle holonomy)
open LpHullGap (CoordinateSpace)

noncomputable section

local instance : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

private theorem ambient_center_scale {d : ℕ} {q D : ℝ}
    (hcenter : FiniteJungBound d q) (hD : 0 < D)
    (s : Finset (CoordinateSpace 1 d)) (hs : s.Nonempty)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    ∃ c, ∀ y ∈ s, ‖y - c‖ ≤ q * D := by
  classical
  let T := s.image fun y => (1 / D) • y
  have hT : T.Nonempty := hs.image _
  obtain ⟨c, hc⟩ := hcenter T hT (by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hD.le)]
    calc
      _ ≤ (1 / D) * D := mul_le_mul_of_nonneg_left (hdiam a ha b hb) (one_div_nonneg.mpr hD.le)
      _ = 1 := one_div_mul_cancel hD.ne')
  refine ⟨D • c, fun y hy => ?_⟩
  have hb := hc _ (Finset.mem_image_of_mem _ hy)
  have hscale : D * (1 / D) = 1 := by
    rw [mul_comm]
    exact one_div_mul_cancel hD.ne'
  rw [show y - D • c = D • ((1 / D) • y - c) by
    rw [smul_sub, smul_smul, hscale, one_smul]]
  rw [norm_smul, Real.norm_of_nonneg hD.le, mul_comm q D]
  exact mul_le_mul_of_nonneg_left hb hD.le

/-- An ambient Jung bound supplies each local placement in ordered chordal
residual extension, with radius fixed by the affine recurrence `q * (R+1)`. -/
theorem chordal_reconstruction_le_of_ambientJung {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {d : ℕ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hcenter : FiniteJungBound d q)
    (g : V → V → CoordinateSpace 1 d)
    (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace 1 d, ∀ x y, G.Adj x y →
      ‖g x y + u x - u y‖ ≤ q / (1 - q) := by
  classical
  let R := q / (1 - q)
  have hdenom : 0 < 1 - q := by linarith only [hq₁]
  have hR : 0 ≤ R := div_nonneg hq₀ hdenom.le
  have hfix : q * (R + 1) = R := by
    dsimp [R]
    field_simp
    ring
  obtain ⟨u, hu⟩ := ChordalResidualExtension.reconstruct_ordered hG R
    (fun _ _ _ _ => True) (fun _ => True) (fun _ _ _ => trivial) (by
      intro n _ c r _ hr _ htri
      by_cases hn : n = 0
      · subst n
        exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      let s := Finset.univ.image c
      have hs : s.Nonempty := ⟨c ⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_image_of_mem _ (by simp)⟩
      have hdiam (i j : Fin n) (hij : i < j) : ‖c i - c j‖ ≤ R + 1 := by
        rw [show c i - c j = r i j - (r i j - (c i - c j)) by abel]
        exact (norm_sub_le _ _).trans (add_le_add (hr i j hij) (htri i j hij))
      obtain ⟨z, hz⟩ := ambient_center_scale hcenter (by linarith only [hR] : 0 < R + 1) s hs (by
        intro a ha b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hdiam i j hlt
        · simpa using add_nonneg hR zero_le_one
        · rw [norm_sub_rev]
          exact hdiam j i hgt)
      refine ⟨z, fun i => ?_, fun _ _ _ => trivial⟩
      rw [← hfix]
      exact hz _ (Finset.mem_image_of_mem c (Finset.mem_univ i))) g hg ht
  refine ⟨u, fun x y hxy => ?_⟩
  rw [show g x y + u x - u y = ChordalResidualExtension.residual g u x y by
    unfold ChordalResidualExtension.residual
    abel]
  exact hu x y hxy

end

end SimpleGraph.L1JungGap
