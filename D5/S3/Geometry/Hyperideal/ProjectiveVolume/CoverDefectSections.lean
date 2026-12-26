/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CoverDefectSections
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CoverDefectSections
   mirror-E: none(waiver:finite-section-defect-locality)
   anchors: []
   utility: none
   digest: Coercive finite sections and sparse row recurrence bound interior discrepancy by defects. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-section source energy and interior locality without a finite ambient cover. -/

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CoverDefectSections
open FiniteCoverLocality (away)
noncomputable section

variable {O : Type*} [DecidableEq O]

/-- A row operator with genuinely finite individual stars, on an owner
type which need not be finite. -/
def rowApply (N : O → Finset O) (K : O → O → ℝ) (x : O → ℝ) (i : O) : ℝ :=
  ∑ j ∈ N i, K i j * x j

private theorem homogeneous_depth (N : O → Finset O) (K : O → O → ℝ)
    (U : Finset O) (x : O → ℝ) (q H : ℝ) (hq : 0≤q) (hH : 0≤H)
    (hrow : ∀ i, (∑ j∈N i, |K i j|)≤q)
    (hmax : ∀ i, |x i|≤H)
    (heq : ∀ i∈U, x i=rowApply N K x i)
    (r : ℕ) (i : O)
    (hd : away (fun i j => j∈N i) {i | i∉U} r i) :
    |x i|≤q^r*H := by
  induction r generalizing i with
  | zero => simpa using hmax i
  | succ r ih =>
      change i ∉ ({i | i∉U} : Set O) ∧
        ∀ j, j∈N i → away (fun i j => j∈N i) {i | i∉U} r j at hd
      have hi : i∈U := by simpa using hd.1
      rw [heq i hi]
      unfold rowApply
      calc
        _ ≤ ∑ j∈N i, |K i j*x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j∈N i, |K i j| *(q^r*H) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih j (hd.2 j hj)) (abs_nonneg _)
        _ = (∑ j∈N i, |K i j|)*(q^r*H) := by rw [Finset.sum_mul]
        _ ≤ q*(q^r*H) := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
        _ = q^(r+1)*H := by rw [pow_succ']; ring

private theorem finite_coercive_source (N : O → Finset O)
    (K : O → O → ℝ) (U : Finset O) (m : ℝ) (hm : 0<m)
    (M z f : O → ℝ)
    (heq : ∀ i∈U, M i*(z i-rowApply N K z i)=f i)
    (hco : m*(∑ i∈U, (z i)^2) ≤
      ∑ i∈U, z i*(M i*(z i-rowApply N K z i))) :
    m^2*(∑ i∈U,(z i)^2)≤∑ i∈U,(f i)^2 := by
  have hs : (∑ i∈U,z i*(M i*(z i-rowApply N K z i))) =
      ∑ i∈U,z i*f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq i hi]
  rw [hs] at hco
  have ha := mul_le_mul_of_nonneg_left hco (show 0≤2*m by positivity)
  have hy : ∀ i, 2*m*(z i*f i)≤m^2*(z i)^2+(f i)^2 := by
    intro i
    nlinarith only [sq_nonneg (m*z i-f i)]
  have hb := Finset.sum_le_sum (fun i (_ : i∈U) => hy i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at hb
  nlinarith only [ha,hb]

/-- Quantitative finite-section replacement of an infinite inverse. The
finite section satisfies the same actual row equation inside U, and its
coercive quadratic form forces the interior squared discrepancy to grow
only with the number of source sites and the depth-truncated row tail.
No global squared summability is assumed. -/
theorem finite_section_source_count (N : O → Finset O) (K : O → O → ℝ)
    (U B S : Finset O) (hBU : B⊆U)
    (M h z f : O → ℝ) (m q H F : ℝ)
    (hm : 0<m) (hq : 0≤q) (hH : 0≤H) (hF : 0≤F)
    (hrow : ∀ i, (∑ j∈N i, |K i j|)≤q)
    (hbound : ∀ i, |h i-z i|≤H)
    (hsource : ∀ i∈U, |f i|≤F)
    (hsparse : ∀ i∈U, i∉S → f i=0)
    (hM : ∀ i∈U, M i≠0)
    (heqh : ∀ i∈U, M i*(h i-rowApply N K h i)=f i)
    (heqz : ∀ i∈U, M i*(z i-rowApply N K z i)=f i)
    (hco : m*(∑ i∈U,(z i)^2)≤
      ∑ i∈U,z i*(M i*(z i-rowApply N K z i)))
    (r : ℕ) (hdepth : ∀ i∈B,
      away (fun i j => j∈N i) {i | i∉U} r i) :
    m^2*(∑ i∈B,(h i)^2)≤
      2*F^2*((U∩S).card:ℝ) +
      2*m^2*(B.card:ℝ)*(q^r*H)^2 := by
  classical
  have he : ∀ i∈U, h i-z i=rowApply N K (fun j=>h j-z j) i := by
    intro i hi
    have hh : h i-rowApply N K h i=z i-rowApply N K z i :=
      mul_left_cancel₀ (hM i hi) ((heqh i hi).trans (heqz i hi).symm)
    have hd : rowApply N K (fun j=>h j-z j) i =
        rowApply N K h i-rowApply N K z i := by
      simp only [rowApply,mul_sub,Finset.sum_sub_distrib]
    rw [hd]
    linarith
  have htail (i : O) (hi : i∈B) : |h i-z i|≤q^r*H :=
    homogeneous_depth N K U (fun j=>h j-z j) q H hq hH hrow hbound he r i (hdepth i hi)
  have hpoint (i : O) (hi : i∈B) :
      (h i)^2≤2*(z i)^2+2*(q^r*H)^2 := by
    have hsq : (|h i-z i|)^2≤(q^r*H)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) (htail i hi) _
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (h i-2*z i)]
  have hs := Finset.sum_le_sum (fun i hi => hpoint i hi)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hs
  have hsubs : (∑ i∈B,(z i)^2)≤∑ i∈U,(z i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hBU (by intro i _ _; positivity)
  have hc := finite_coercive_source N K U m hm M z f heqz hco
  have hf : (∑ i∈U,(f i)^2)≤∑ i∈U,if i∈S then F^2 else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hin : i∈S
    · rw [if_pos hin]
      rw [←sq_abs (f i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsource i hi) _
    · simp [hin,hsparse i hi hin]
  have hcount : (∑ i∈U, if i∈S then F^2 else 0) =
      ((U∩S).card:ℝ)*F^2 := by
    rw [←Finset.sum_filter]
    have heq : U.filter (fun i=>i∈S)=U∩S := by ext i; simp
    rw [heq,Finset.sum_const,nsmul_eq_mul]
  rw [hcount] at hf
  have h1 := mul_le_mul_of_nonneg_left hs (show 0≤m^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsubs (show 0≤m^2 by positivity)
  nlinarith only [h1,h2,hc,hf]

#print axioms finite_section_source_count
end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CoverDefectSections
