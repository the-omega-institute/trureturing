/- GID: D5/S3/TotalVariation/HeterogeneousHeightReuseNoise
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeterogeneousHeightReuseNoise
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent reporting flips with unequal rates select the noisiest gate for a sharp tensor inverse contrast. -/
import D5.S3.TotalVariation.HeightReuseInverseGain
import Mathlib.Tactic

noncomputable section
open Finset D5.S3.TotalVariation.Pinsker D5.S3.TotalVariation.HeightReuseInverseGain
namespace D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At rate η the inverse response has centered amplitude 2/(1−2η). -/
def amplitude (η : ℝ) : ℝ := 2/(1-2*η)

/-- Row r indexes refresh/reuse; observation o indexes disagreement/agreement. -/
def inverseGate (η : ℝ) (r o : Bool) : ℝ :=
  let t := amplitude η
  if r then (if o then t else -t) else (if o then 1-t else 1+t)

/-- The probability of the reported bit after an independent flip of the agreement bit. -/
def forwardGate (η : ℝ) (o r : Bool) : ℝ :=
  let p : ℝ := if r then 3/4 else 1/2
  let reported := (1-η)*p+η*(1-p)
  if o then reported else 1-reported

/-- The noisy decoder composes with the reported forward channel to give the identity. -/
theorem inverse_gate_cancels_flips (η : ℝ) (h : η < 1/2) (r s : Bool) :
    (∑ o : Bool, inverseGate η r o * forwardGate η o s) = if r=s then 1 else 0 := by
  have hn : (1-2*η) ≠ 0 := by linarith
  cases r <;> cases s <;> simp [inverseGate,amplitude,forwardGate] <;>
    field_simp [hn] <;> ring

/-- Inverse of the independent coordinates, each with its own reporting rate. -/
def jointInverse (η : I → ℝ) (r o : I → Bool) : ℝ := ∏ i, inverseGate (η i) (r i) (o i)

/-- Magnitude of a gate's all-disagreement inverse column. -/
def columnMass (η : ℝ) : ℝ := 1+2*amplitude η

private theorem amplitude_two {η : ℝ} (h : 0≤η) (h' : η<1/2) : 2 ≤ amplitude η := by
  unfold amplitude
  rw [le_div_iff₀ (by linarith : 0<1-2*η)]
  linarith

private theorem gate_mass (η : ℝ) (h : 0≤η) (h' : η<1/2) (o : Bool) :
    (∑ r : Bool, |inverseGate η r o|) = if o then columnMass η-2 else columnMass η := by
  have ht := amplitude_two h h'
  cases o <;> simp [inverseGate,columnMass,abs_of_nonneg (by linarith : 0≤amplitude η),
    abs_of_nonneg (by linarith : 0≤1+amplitude η),abs_of_nonpos (by linarith : 1-amplitude η≤0)]
  all_goals ring

private theorem norm_word (η : I → ℝ) (h : ∀ i, 0≤η i) (h' : ∀ i, η i<1/2) (o : I → Bool) :
    (∑ r, |jointInverse η r o|) = ∏ i, if o i then columnMass (η i)-2 else columnMass (η i) := by
  simp only [jointInverse,Finset.abs_prod]
  rw [←Fintype.prod_sum (fun i (r : Bool) => |inverseGate (η i) r (o i)|)]
  exact prod_congr rfl (fun i _ => gate_mass (η i) (h i) (h' i) (o i))

private theorem point_bound (η : I → ℝ) (h : ∀ i, 0≤η i) (h' : ∀ i, η i<1/2)
    (j : I) (maximal : ∀ i, η i ≤ η j) (o : I → Bool) (k : I) (mark : o k=true) :
    (∑ r, |jointInverse η r o|) ≤ (∏ i, columnMass (η i))-2*∏ i ∈ univ.erase j, columnMass (η i) := by
  let A := fun i => columnMass (η i)
  have apos (i : I) : 0 < A i := by dsimp [A,columnMass]; linarith [amplitude_two (h i) (h' i)]
  have amono : A k ≤ A j := by
    have ak : amplitude (η k) ≤ amplitude (η j) := by
      unfold amplitude
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [h' j]) (by linarith [maximal k])
    dsimp [A,columnMass]; linarith
  have small : (∏ i ∈ univ.erase j, A i) ≤ ∏ i ∈ univ.erase k, A i := by
    apply (le_of_mul_le_mul_right _ (apos j))
    calc (∏ i ∈ univ.erase j, A i) * A j = ∏ i, A i := univ.prod_erase_mul A (mem_univ j)
      _ = (∏ i ∈ univ.erase k, A i) * A k := (univ.prod_erase_mul A (mem_univ k)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left amono (prod_nonneg fun i _ => (apos i).le)
  rw [norm_word η h h']
  change (∏ i, if o i then A i-2 else A i) ≤ (∏ i,A i)-2*∏ i ∈ univ.erase j,A i
  rw [←univ.mul_prod_erase (fun i => if o i then A i-2 else A i) (mem_univ k),mark,ite_eq_left_iff.mpr (by simp),
      ←univ.mul_prod_erase A (mem_univ k)]
  have bound : (∏ i ∈ univ.erase k, if o i then A i-2 else A i) ≤ ∏ i ∈ univ.erase k,A i := by
    apply Finset.prod_le_prod₀
    · intro i _; split <;> dsimp [A,columnMass] <;> linarith [amplitude_two (h i) (h' i)]
    · intro i _; split <;> linarith
  have non : 0≤A k-2 := by dsimp [A,columnMass]; linarith [amplitude_two (h k) (h' k)]
  nlinarith [mul_le_mul_of_nonneg_left bound non]

private theorem unmarked_bound (η : I → ℝ) (h : ∀ i, 0≤η i) (h' : ∀ i, η i<1/2) (o : I → Bool) :
    (∑ r, |jointInverse η r o|) ≤ ∏ i, columnMass (η i) := by
  rw [norm_word η h h']
  apply Finset.prod_le_prod₀
  · intro i _; split <;> dsimp [columnMass] <;> linarith [amplitude_two (h i) (h' i)]
  · intro i _; split <;> linarith

private theorem exact_pair (η : I → ℝ) (h : ∀ i, 0≤η i) (h' : ∀ i, η i<1/2) (j : I) :
    totalVariation (fun r => jointInverse η r (fun _ => false))
      (fun r => jointInverse η r (fun i => decide (i=j))) =
      (∏ i, columnMass (η i)) - ∏ i ∈ univ.erase j, columnMass (η i) := by
  let g (i : I) (r : Bool) := if i=j then 1 else |inverseGate (η i) r false|
  have mag : ∀ (r : I → Bool), |jointInverse η r (fun _ => false) -
      jointInverse η r (fun i => decide (i=j))| = 2*amplitude (η j)*(∏ i,g i (r i)) := by
    intro r
    have tail : (∏ i ∈ univ.erase j, inverseGate (η i) (r i) (decide (i=j))) =
      ∏ i ∈ univ.erase j, inverseGate (η i) (r i) false := by
      apply prod_congr rfl
      intro i hi; simp [Finset.ne_of_mem_erase hi]
    have tailabs : (∏ i ∈ univ.erase j, g i (r i)) =
      ∏ i ∈ univ.erase j, |inverseGate (η i) (r i) false| := by
      apply prod_congr rfl; intro i hi; simp [g,Finset.ne_of_mem_erase hi]
    unfold jointInverse
    rw [←univ.mul_prod_erase (fun i => inverseGate (η i) (r i) false) (mem_univ j),
        ←univ.mul_prod_erase (fun i => inverseGate (η i) (r i) (decide (i=j))) (mem_univ j),
        tail,←sub_mul,abs_mul,Finset.abs_prod,←univ.mul_prod_erase (fun i => g i (r i)) (mem_univ j),tailabs]
    have ht := amplitude_two (h j) (h' j)
    have local_diff (r₀ : Bool) : |inverseGate (η j) r₀ false - inverseGate (η j) r₀ true| = 2*amplitude (η j) := by
      cases r₀
      · change |(1+amplitude (η j))-(1-amplitude (η j))| = _
        rw [abs_of_nonneg (by linarith)]
        ring
      · change |-amplitude (η j) - amplitude (η j)| = _
        rw [abs_of_nonpos (by linarith)]
        ring
    simpa only [decide_true,g,ite_true,one_mul] using congrArg
      (fun x => x * ∏ i ∈ univ.erase j, |inverseGate (η i) (r i) false|) (local_diff (r j))
  have norm : (∑ r : I → Bool, ∏ i,g i (r i)) = 2 * ∏ i ∈ univ.erase j, columnMass (η i) := by
    rw [←Fintype.prod_sum,←univ.mul_prod_erase (fun i => ∑ r : Bool,g i r) (mem_univ j)]
    simp only [g,ite_true,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    apply prod_congr rfl
    intro i hi
    simpa [Finset.ne_of_mem_erase hi] using gate_mass (η i) (h i) (h' i) false
  unfold totalVariation
  simp_rw [mag]
  rw [←Finset.mul_sum,norm,←univ.mul_prod_erase (fun i => columnMass (η i)) (mem_univ j)]
  unfold columnMass
  ring

/-- With independent binary reporting errors, putting a single agreement at a noisiest gate
gives the sharp amplification on zero-total-mass errors. -/
theorem heterogeneous_reporting_gain (η : I → ℝ) (h : ∀ i, 0≤η i) (h' : ∀ i, η i<1/2)
    (j : I) (maximal : ∀ i, η i≤η j) (C : ℝ) (hC : 0≤C) :
    (∀ e : (I → Bool) → ℝ, (∑ o, e o)=0 →
      totalVariation (decode (jointInverse η) e) 0 ≤ C*errorSize e) ↔
      (∏ i, columnMass (η i)) - (∏ i ∈ univ.erase j, columnMass (η i)) ≤ C := by
  rw [signed_gain_iff_columns _ hC]
  constructor
  · intro cols
    exact (exact_pair η h h' j).symm.trans_le (cols _ _)
  · intro gain a b
    by_cases same : a=b
    · subst b; simpa [totalVariation] using hC
    have marked : (∃ k, a k=true) ∨ (∃ k, b k=true) := by
      by_contra! none
      apply same; funext i
      have ha := none.1 i; have hb := none.2 i
      cases h₁ : a i <;> cases h₂ : b i <;> simp_all
    have tri : (∑ r, |jointInverse η r a-jointInverse η r b|) ≤
      (∑ r, |jointInverse η r a|)+(∑ r, |jointInverse η r b|) := by
        rw [←sum_add_distrib]; apply sum_le_sum; intro r _; simpa using abs_sub_le (jointInverse η r a) 0 (jointInverse η r b)
    unfold totalVariation
    rcases marked with ⟨k,hk⟩ | ⟨k,hk⟩
    · linarith [point_bound η h h' j maximal a k hk, unmarked_bound η h h' b]
    · linarith [point_bound η h h' j maximal b k hk, unmarked_bound η h h' a]

end D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
