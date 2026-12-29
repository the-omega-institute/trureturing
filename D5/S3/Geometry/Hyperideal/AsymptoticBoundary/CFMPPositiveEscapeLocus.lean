/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPPositiveEscapeLocus
   mirror-E: none(waiver:cfmp-positive-escape-locus)
   anchors: []
   utility: none
   digest: Actual literal carrier cap allocation and exact affine exposed target face arithmetic. -/

import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPPositiveEscapeLocus

open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier

def vertexSlots : Fin 4 → Fin 3 → Fin 6 :=
  ![![0,1,2],![0,4,5],![1,3,5],![2,3,4]]

def incidentTable : Fin 4 → Fin 5 → Owner :=
  ![![0,1,2,3,4],![0,1,2,8,9],![3,5,6,7,9],![4,5,6,7,8]]

theorem literal_vertex_owner_table (v : Fin 4) (e : Owner) :
    (∃ t : Cell, ∃ j : Fin 3, labels t (vertexSlots v j)=e) ↔
    ∃ j : Fin 5, incidentTable v j=e := by
  fin_cases v <;> fin_cases e <;> decide

def goldenIdealSlot : Fin 6 → ℚ := ![3/5,1/5,1/5,3/5,1/5,1/5]

theorem golden_ideal_vertex_budget (v : Fin 4) :
    ∑ j : Fin 3, goldenIdealSlot (vertexSlots v j)=1 := by
  fin_cases v <;> norm_num [goldenIdealSlot,vertexSlots,Fin.sum_univ_succ]

theorem golden_ideal_actual_owner_sum (e : Owner) :
    (∑ o : Cell × Fin 6, (if labels o.1 o.2=e then goldenIdealSlot o.2 else 0)) = 18/5 := by
  rw [Fintype.sum_prod_type]
  fin_cases e <;> norm_num [labels,goldenIdealSlot,Fin.sum_univ_succ]

theorem golden_slot_times_degree (t : Cell) (j : Fin 6) :
    goldenIdealSlot j * (degree (labels t j) : ℚ)=18/5 := by
  rw [degree_table]
  fin_cases t <;> fin_cases j <;> norm_num [labels,goldenIdealSlot]

noncomputable def scaledAngle (tau : Owner → ℝ) (t : Cell) (j : Fin 6) : ℝ :=
  (goldenIdealSlot j : ℝ) * tau (labels t j) / (18/5)

theorem scaled_angle_strict_positive (tau : Owner → ℝ)
    (h : ∀ e, 0 < tau e) (t : Cell) (j : Fin 6) :
    0 < scaledAngle tau t j := by
  unfold scaledAngle
  have hslot : 0 < (goldenIdealSlot j : ℝ) := by
    fin_cases j <;> norm_num [goldenIdealSlot]
  exact div_pos (mul_pos hslot (h (labels t j))) (by norm_num)

theorem scaled_angle_strict_corner (tau : Owner → ℝ)
    (h : ∀ e, tau e < 18/5) (t : Cell) (v : Fin 4) :
    ∑ j : Fin 3, scaledAngle tau t (vertexSlots v j) < 1 := by
  have h0 := h (labels t 0)
  have h1 := h (labels t 1)
  have h2 := h (labels t 2)
  have h3 := h (labels t 3)
  have h4 := h (labels t 4)
  have h5 := h (labels t 5)
  fin_cases v <;>
    norm_num [scaledAngle,vertexSlots,goldenIdealSlot,Fin.sum_univ_succ] <;> linarith

def faceTarget (t₀ t₁ t₂ a b g : ℝ) : Owner → ℝ :=
  ![2-4*t₀,2-4*t₁,2-4*t₂,
    2*(t₀+t₁+t₂)+6*a+3*g+3,
    2*(t₀+t₁+t₂)+6*b+3*g+3,
    6-2*(t₀+t₁+t₂),3*g,3,6*a,6*b]

theorem face_target_linear_compatibility (t₀ t₁ t₂ a b g : ℝ)
    (h : a+b+g=1) :
    let k := faceTarget t₀ t₁ t₂ a b g
    let R := k 0+k 1+k 2
    k 8+k 9+2*k 6=6 ∧ k 7=3 ∧ k 5=3+R/2 ∧
    k 3=6-R/2+k 8+k 6 ∧ k 4=6-R/2+k 9+k 6 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [faceTarget] <;> linarith

theorem face_target_parameter_recovery (t₀ t₁ t₂ a b g : ℝ) :
    let k := faceTarget t₀ t₁ t₂ a b g
    (2-k 0)/4=t₀ ∧ (2-k 1)/4=t₁ ∧ (2-k 2)/4=t₂ ∧
    k 8/6=a ∧ k 9/6=b ∧ k 6/3=g := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [faceTarget]

theorem face_target_minimax_lower (t₀ t₁ t₂ a b g : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : a+b+g=1) :
    6 ≤ max (faceTarget t₀ t₁ t₂ a b g 3) (faceTarget t₀ t₁ t₂ a b g 4) := by
  have h3 := le_max_left (faceTarget t₀ t₁ t₂ a b g 3) (faceTarget t₀ t₁ t₂ a b g 4)
  have h4 := le_max_right (faceTarget t₀ t₁ t₂ a b g 3) (faceTarget t₀ t₁ t₂ a b g 4)
  have hsum : 12 ≤ faceTarget t₀ t₁ t₂ a b g 3 + faceTarget t₀ t₁ t₂ a b g 4 := by
    norm_num [faceTarget]
    linarith
  linarith only [hsum,h3,h4]

theorem face_target_squared_distance_decomposition (t₀ t₁ t₂ a b g : ℝ)
    (h : a+b+g=1) :
    let u := (t₀+t₁+t₂)/3
    ∑ e : Owner, (faceTarget t₀ t₁ t₂ a b g e-2)^2 =
      149/3+156*u^2+48*u+27*(g-4/9)^2+
      16*((t₀-u)^2+(t₁-u)^2+(t₂-u)^2)+36*(a-b)^2 := by
  have hb : b=1-a-g := by linarith
  subst b
  norm_num [faceTarget,Fin.sum_univ_succ]
  ring

theorem face_target_squared_distance_min (t₀ t₁ t₂ a b g : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : a+b+g=1) :
    149/3 ≤ ∑ e : Owner, (faceTarget t₀ t₁ t₂ a b g e-2)^2 := by
  rw [face_target_squared_distance_decomposition t₀ t₁ t₂ a b g h]
  have u : 0 ≤ (t₀+t₁+t₂)/3 := by positivity
  nlinarith only [u, sq_nonneg ((t₀+t₁+t₂)/3), sq_nonneg (g-4/9),
    sq_nonneg (t₀-(t₀+t₁+t₂)/3), sq_nonneg (t₁-(t₀+t₁+t₂)/3),
    sq_nonneg (t₂-(t₀+t₁+t₂)/3), sq_nonneg (a-b)]

theorem face_target_squared_distance_attained :
    ∑ e : Owner, (faceTarget 0 0 0 (5/18) (5/18) (4/9) e-2)^2 = 149/3 := by
  norm_num [faceTarget,Fin.sum_univ_succ]

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPPositiveEscapeLocus
