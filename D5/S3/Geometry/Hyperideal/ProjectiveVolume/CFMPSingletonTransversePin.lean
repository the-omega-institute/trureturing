/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSingletonTransversePin
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSingletonTransversePin
   mirror-E: none(waiver:singleton-transverse-metric-pinning)
   anchors: []
   utility: none
   digest: Actual opposite metric intervals and jointly varying singleton owner pinning from two boundary sides. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin

open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open Filter Topology

def lowerOpp (r a b c d : ℝ) : ℝ :=
  (N r a b 0 c d - Real.sqrt (D1 r a d * D2 r b c))/(r^2-1)

def upperOpp (r a b c d : ℝ) : ℝ :=
  (N r a b 0 c d + Real.sqrt (D1 r a d * D2 r b c))/(r^2-1)

/-- The original ordinary determinant confines its opposite coordinate between
the exact two endpoints, with all five other coordinates allowed to vary. -/
theorem ordinary_opposite_interval (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d)
    (hg : (gram r a b o c d).det < 0) :
    lowerOpp r a b c d < o ∧ o < upperOpp r a b c d := by
  obtain ⟨⟨h1,h2⟩,_,hdet⟩ := original_cosine_interface r a b o c d hr ha hb ho hc hd
  have hp : 0 < D1 r a d * D2 r b c := mul_pos h1 h2
  let S := Real.sqrt (D1 r a d * D2 r b c)
  have hs : 0<S := Real.sqrt_pos.2 hp
  have hs2 : S^2 = D1 r a d * D2 r b c := Real.sq_sqrt hp.le
  have hsq := hdet.mp hg
  have hn : -S < N r a b o c d ∧ N r a b o c d < S := by
    constructor
    · by_contra! h
      have hm := mul_nonneg (show 0 ≤ -S - N r a b o c d by linarith)
        (show 0 ≤ S - N r a b o c d by linarith)
      nlinarith
    · by_contra! h
      have hm := mul_nonneg (show 0 ≤ N r a b o c d - S by linarith)
        (show 0 ≤ N r a b o c d + S by linarith)
      nlinarith
  have hr2 : 0 < r^2-1 := by nlinarith
  have hN : N r a b o c d = N r a b 0 c d - (r^2-1)*o := by
    simp [N]
  rw [hN] at hn
  constructor
  · unfold lowerOpp
    apply (div_lt_iff₀ hr2).2
    change N r a b 0 c d - S < o*(r^2-1)
    nlinarith [hn.2]
  · unfold upperOpp
    apply (lt_div_iff₀ hr2).2
    change o*(r^2-1) < N r a b 0 c d + S
    nlinarith [hn.1]

/-- The actual flat zero-angle opposite slot is the lower interval endpoint. -/
theorem transverse_boundary_endpoint (r a b o c d : ℝ) (hr : 1<r)
    (h : N r a b o c d = Real.sqrt (D1 r a d * D2 r b c)) :
    lowerOpp r a b c d = o := by
  have hr2 : r^2-1 ≠ 0 := by nlinarith
  unfold lowerOpp
  apply (div_eq_iff hr2).2
  simp [N] at h ⊢
  nlinarith

/-- The actual flat pi-angle opposite slot is the upper interval endpoint. -/
theorem selected_boundary_endpoint (r a b o c d : ℝ) (hr : 1<r)
    (h : N r a b o c d = -Real.sqrt (D1 r a d * D2 r b c)) :
    upperOpp r a b c d = o := by
  have hr2 : r^2-1 ≠ 0 := by nlinarith
  unfold upperOpp
  apply (div_eq_iff hr2).2
  simp [N] at h ⊢
  nlinarith

/-- Both original interval endpoints are continuous under the simultaneous
pinning of the five other lengths. -/
theorem opposite_endpoints_tendsto {r a b c d : ℕ→ℝ} {r₀ a₀ b₀ c₀ d₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (hd : Tendsto d atTop (𝓝 d₀)) (hr₀ : 1<r₀) :
    Tendsto (fun n => lowerOpp (r n) (a n) (b n) (c n) (d n)) atTop
      (𝓝 (lowerOpp r₀ a₀ b₀ c₀ d₀)) ∧
    Tendsto (fun n => upperOpp (r n) (a n) (b n) (c n) (d n)) atTop
      (𝓝 (upperOpp r₀ a₀ b₀ c₀ d₀)) := by
  have htwo : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hD1 : Tendsto (fun n => D1 (r n) (a n) (d n)) atTop (𝓝 (D1 r₀ a₀ d₀)) := by
    unfold D1
    exact ((((hr.pow 2).add (ha.pow 2)).add (hd.pow 2)).add (((htwo.mul hr).mul ha).mul hd)).sub hone
  have hD2 : Tendsto (fun n => D2 (r n) (b n) (c n)) atTop (𝓝 (D2 r₀ b₀ c₀)) := by
    unfold D2
    exact ((((hr.pow 2).add (hb.pow 2)).add (hc.pow 2)).add (((htwo.mul hr).mul hb).mul hc)).sub hone
  have hN : Tendsto (fun n => N (r n) (a n) (b n) 0 (c n) (d n)) atTop
      (𝓝 (N r₀ a₀ b₀ 0 c₀ d₀)) := by
    simpa [N] using (((ha.mul hb).add (hc.mul hd)).add ((hr.mul ha).mul hc)).add ((hr.mul hb).mul hd)
  have hS : Tendsto (fun n => Real.sqrt (D1 (r n) (a n) (d n) * D2 (r n) (b n) (c n))) atTop
      (𝓝 (Real.sqrt (D1 r₀ a₀ d₀ * D2 r₀ b₀ c₀))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hD1.mul hD2)
  have hden : Tendsto (fun n => r n ^ 2 - 1) atTop (𝓝 (r₀^2-1)) := (hr.pow 2).sub hone
  have hne : r₀^2-1 ≠ 0 := by nlinarith
  constructor
  · exact (hN.sub hS).div hden hne
  · exact (hN.add hS).div hden hne

/-- Actual slot frame for the opposite of a literal unknown slot. -/
def ownerFrame {T : Type*} (q : Pairing T) (x : GlobalEdge q→ℝ) (t : T)
    (j : Fin 6) : Fin 6→ℝ :=
  fun k => x (P q (t, slotFrame (oppSlot j) k))

private theorem frame_opposite (j : Fin 6) : slotFrame (oppSlot j) 3 = j := by
  fin_cases j <;> decide

private theorem frame_other (j k : Fin 6) (hk : k ≠ 3) :
    slotFrame (oppSlot j) k ≠ j := by
  fin_cases j <;> fin_cases k <;> simp_all [slotFrame,oppSlot]

/-- The actual fixed-slot physical frame preserves the original determinant. -/
theorem deltaVec_slotFrame (x : Fin 6→ℝ) (j : Fin 6) :
    deltaVec (x ∘ slotFrame j) = deltaVec x := by
  fin_cases j <;>
    simp [deltaVec,gramDelta,gram,slotFrame,Function.comp_def,
      Matrix.det_succ_row_zero,Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove] <;> ring

/-- A singleton owner frame inherits all five pinned limits from actual
quotient occurrence labels, not independent frozen scalar charts. -/
theorem actual_frame_endpoints_tendsto {T : Type*} (q : Pairing T)
    (x : ℕ→GlobalEdge q→ℝ) (x₀ : GlobalEdge q→ℝ) (t : T) (j : Fin 6)
    (hpin : ∀ k ≠ j, Tendsto (fun n=>x n (P q (t,k))) atTop (𝓝 (x₀ (P q (t,k)))))
    (hpos : ∀ e, 1<x₀ e) :
    let y := fun n=>ownerFrame q (x n) t j
    let z := ownerFrame q x₀ t j
    Tendsto (fun n=>lowerOpp (y n 0) (y n 1) (y n 2) (y n 4) (y n 5)) atTop
      (𝓝 (lowerOpp (z 0) (z 1) (z 2) (z 4) (z 5))) ∧
    Tendsto (fun n=>upperOpp (y n 0) (y n 1) (y n 2) (y n 4) (y n 5)) atTop
      (𝓝 (upperOpp (z 0) (z 1) (z 2) (z 4) (z 5))) := by
  dsimp only
  apply opposite_endpoints_tendsto
  · exact hpin _ (frame_other j 0 (by decide))
  · exact hpin _ (frame_other j 1 (by decide))
  · exact hpin _ (frame_other j 2 (by decide))
  · exact hpin _ (frame_other j 4 (by decide))
  · exact hpin _ (frame_other j 5 (by decide))
  · exact hpos _

/-- Actual ordinary row restricts the singleton occurrence in its opposite frame. -/
theorem actual_frame_interval {T : Type*} (q : Pairing T) (x : GlobalEdge q→ℝ)
    (t : T) (j : Fin 6) (hpos : ∀ e, 1<x e)
    (hord : 0 < deltaVec (fun k=>x (P q (t,k)))) :
    let y := ownerFrame q x t j
    lowerOpp (y 0) (y 1) (y 2) (y 4) (y 5) < x (P q (t,j)) ∧
    x (P q (t,j)) < upperOpp (y 0) (y 1) (y 2) (y 4) (y 5) := by
  dsimp only
  let y := ownerFrame q x t j
  have h3 : y 3=x (P q (t,j)) := by simp [y,ownerFrame,frame_opposite]
  have hd : 0<deltaVec y := by
    change 0<deltaVec ((fun k=>x (P q (t,k))) ∘ slotFrame (oppSlot j))
    rw [deltaVec_slotFrame]
    exact hord
  rw [←h3]
  apply ordinary_opposite_interval
  all_goals first | exact hpos _ | exact neg_pos.mp hd

/-- Opposite interval bounds from two physical cells squeeze the same shared
owner when its remaining literal slots are pinned. -/
theorem actual_paired_singleton_pin {T : Type*} (q : Pairing T)
    (x : ℕ→GlobalEdge q→ℝ) (x₀ : GlobalEdge q→ℝ) (e : GlobalEdge q)
    (tS tZ : T) (jS jZ : Fin 6)
    (heS : P q (tS,jS)=e) (heZ : P q (tZ,jZ)=e)
    (hpinS : ∀ k ≠ jS, Tendsto (fun n=>x n (P q (tS,k))) atTop (𝓝 (x₀ (P q (tS,k)))))
    (hpinZ : ∀ k ≠ jZ, Tendsto (fun n=>x n (P q (tZ,k))) atTop (𝓝 (x₀ (P q (tZ,k)))))
    (hpos : ∀ n e, 1<x n e) (hpos₀ : ∀ e, 1<x₀ e)
    (hordS : ∀ n, 0<deltaVec (fun k=>x n (P q (tS,k))))
    (hordZ : ∀ n, 0<deltaVec (fun k=>x n (P q (tZ,k))))
    (hS : let y := ownerFrame q x₀ tS jS
      N (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
        -Real.sqrt (D1 (y 0) (y 1) (y 5) * D2 (y 0) (y 2) (y 4)))
    (hZ : let y := ownerFrame q x₀ tZ jZ
      N (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
        Real.sqrt (D1 (y 0) (y 1) (y 5) * D2 (y 0) (y 2) (y 4))) :
    Tendsto (fun n=>x n e) atTop (𝓝 (x₀ e)) := by
  let yS := ownerFrame q x₀ tS jS
  let yZ := ownerFrame q x₀ tZ jZ
  have hS3 : yS 3=x₀ e := by simp [yS,ownerFrame,frame_opposite,heS]
  have hZ3 : yZ 3=x₀ e := by simp [yZ,ownerFrame,frame_opposite,heZ]
  have hu : upperOpp (yS 0) (yS 1) (yS 2) (yS 4) (yS 5)=x₀ e := by
    rw [←hS3]
    exact selected_boundary_endpoint _ _ _ _ _ _ (hpos₀ _) hS
  have hl : lowerOpp (yZ 0) (yZ 1) (yZ 2) (yZ 4) (yZ 5)=x₀ e := by
    rw [←hZ3]
    exact transverse_boundary_endpoint _ _ _ _ _ _ (hpos₀ _) hZ
  have hupper := (actual_frame_endpoints_tendsto q x x₀ tS jS hpinS hpos₀).2
  have hlower := (actual_frame_endpoints_tendsto q x x₀ tZ jZ hpinZ hpos₀).1
  change Tendsto _ atTop (𝓝 (upperOpp (yS 0) (yS 1) (yS 2) (yS 4) (yS 5))) at hupper
  change Tendsto _ atTop (𝓝 (lowerOpp (yZ 0) (yZ 1) (yZ 2) (yZ 4) (yZ 5))) at hlower
  rw [hu] at hupper
  rw [hl] at hlower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    have h := (actual_frame_interval q (x n) tZ jZ (hpos n) (hordZ n)).1
    rw [heZ] at h
    exact h.le
  · intro n
    have h := (actual_frame_interval q (x n) tS jS (hpos n) (hordS n)).2
    rw [heS] at h
    exact h.le

/-- At a positive actual boundary Gram, every literal opposite numerator is
nonzero, including transverse slots. -/
theorem boundary_oppNum_ne_zero (x : Fin 6→ℝ) (j : Fin 6)
    (hpos : ∀ k, 1<x k) (hdelta : deltaVec x=0) : oppNum x j≠0 := by
  let y := x ∘ slotFrame (oppSlot j)
  have hy : deltaVec y=0 := by
    dsimp [y]
    rw [deltaVec_slotFrame, hdelta]
  have hd : (gram (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)).det=0 := by
    unfold deltaVec gramDelta at hy
    linarith
  obtain ⟨⟨h1,h2⟩,hid,_⟩ := original_cosine_interface
    (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    (hpos _) (hpos _) (hpos _) (hpos _) (hpos _) (hpos _)
  intro hn
  change N (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)=0 at hn
  rw [hn,hd] at hid
  nlinarith [mul_pos h1 h2]

/-- A boundary row annihilating a direction already zero on five literal
slots forces zero on the sixth actual owner. -/
theorem actual_singleton_kernel {T : Type*} (q : Pairing T) [Fintype (GlobalEdge q)]
    (x w : GlobalEdge q→ℝ) (t : T) (j : Fin 6)
    (hpos : ∀ e, 1<x e)
    (hdelta : deltaVec (fun k=>x (P q (t,k)))=0)
    (hknown : ∀ k ≠ j, w (P q (t,k))=0)
    (hscore : rowScore (actualOwnerNormal q x) w t=0) :
    w (P q (t,j))=0 := by
  rw [actualOwnerNormal_score] at hscore
  have hs : (∑ k : Fin 6, 2*oppNum (fun l=>x (P q (t,l))) k*w (P q (t,k))) =
      2*oppNum (fun l=>x (P q (t,l))) j*w (P q (t,j)) := by
    apply Finset.sum_eq_single j
    · intro k _ hk
      rw [hknown k hk,mul_zero]
    · simp
  rw [hs] at hscore
  exact (mul_eq_zero.mp hscore).resolve_left
    (mul_ne_zero (by norm_num) (boundary_oppNum_ne_zero _ _ (fun k=>hpos _) hdelta))

open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners

/-- The actual raw cosine recovers the unknown opposite cosh as its affine
position in the exact ordinary interval. -/
theorem opposite_affine_raw (r a b o c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (ho : 1<o) (hc : 1<c) (hd : 1<d) :
    o = lowerOpp r a b c d +
      (1-rawCos r a b o c d)/2 * (upperOpp r a b c d-lowerOpp r a b c d) := by
  obtain ⟨⟨h1,h2⟩,_,_⟩ := original_cosine_interface r a b o c d hr ha hb ho hc hd
  have hs : Real.sqrt (D1 r a d * D2 r b c) ≠ 0 := (Real.sqrt_pos.2 (mul_pos h1 h2)).ne'
  have hr2 : r^2-1 ≠ 0 := by nlinarith
  simp only [lowerOpp,upperOpp,rawCos,N]
  field_simp [hs,hr2]
  ring

/-- The known-opposite raw angle limit pins its actual unknown singleton owner,
including the transverse endpoint, under joint convergence of the five others. -/
theorem actual_pin_from_opposite_raw {T : Type*} (q : Pairing T)
    (x : ℕ→GlobalEdge q→ℝ) (x₀ : GlobalEdge q→ℝ) (t : T) (j : Fin 6)
    (hpin : ∀ k ≠ j, Tendsto (fun n=>x n (P q (t,k))) atTop (𝓝 (x₀ (P q (t,k)))))
    (hpos : ∀ n e, 1<x n e) (hpos₀ : ∀ e, 1<x₀ e)
    (hraw : let y := fun n=>ownerFrame q (x n) t j
      let z := ownerFrame q x₀ t j
      Tendsto (fun n=>rawCos (y n 0) (y n 1) (y n 2) (y n 3) (y n 4) (y n 5)) atTop
        (𝓝 (rawCos (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)))) :
    Tendsto (fun n=>x n (P q (t,j))) atTop (𝓝 (x₀ (P q (t,j)))) := by
  let y := fun n=>ownerFrame q (x n) t j
  let z := ownerFrame q x₀ t j
  have hy (n : ℕ) : y n 3=x n (P q (t,j)) := by simp [y,ownerFrame,frame_opposite]
  have hz : z 3=x₀ (P q (t,j)) := by simp [z,ownerFrame,frame_opposite]
  obtain ⟨hL,hU⟩ := actual_frame_endpoints_tendsto q x x₀ t j hpin hpos₀
  change Tendsto (fun n=>lowerOpp (y n 0) (y n 1) (y n 2) (y n 4) (y n 5)) atTop
    (𝓝 (lowerOpp (z 0) (z 1) (z 2) (z 4) (z 5))) at hL
  change Tendsto (fun n=>upperOpp (y n 0) (y n 1) (y n 2) (y n 4) (y n 5)) atTop
    (𝓝 (upperOpp (z 0) (z 1) (z 2) (z 4) (z 5))) at hU
  change Tendsto (fun n=>rawCos (y n 0) (y n 1) (y n 2) (y n 3) (y n 4) (y n 5)) atTop
    (𝓝 (rawCos (z 0) (z 1) (z 2) (z 3) (z 4) (z 5))) at hraw
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hconv := hL.add (((hOne.sub hraw).div_const 2).mul (hU.sub hL))
  have hf (n : ℕ) := opposite_affine_raw
    (y n 0) (y n 1) (y n 2) (y n 3) (y n 4) (y n 5)
    (hpos n _) (hpos n _) (hpos n _) (hpos n _) (hpos n _) (hpos n _)
  have hroot := opposite_affine_raw (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
    (hpos₀ _) (hpos₀ _) (hpos₀ _) (hpos₀ _) (hpos₀ _) (hpos₀ _)
  rw [←hroot, hz] at hconv
  convert hconv using 1
  funext n
  rw [←hy n]
  exact hf n

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin
