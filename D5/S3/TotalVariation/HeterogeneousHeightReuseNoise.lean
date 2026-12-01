/- GID: D5/S3/TotalVariation/HeterogeneousHeightReuseNoise
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeterogeneousHeightReuseNoise
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The absolute gate amplitudes determine the sharp gain and extremal observations of the tensor decoder. -/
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

/-- The one-gate decoder cancels reporting noise in every matrix entry exactly off the
singular rate one half. -/
private theorem bit_cancels_iff (η : ℝ) :
    (∀ r s : Bool, (∑ o : Bool, inverseGate η r o * forwardGate η o s) =
      if r=s then 1 else 0) ↔ η ≠ 1/2 := by
  constructor
  · intro cancellation singular
    subst η
    have wrong := cancellation false true
    norm_num [inverseGate,amplitude,forwardGate] at wrong
  · intro nonsingular r s
    have hn : (1-2*η) ≠ 0 := by intro he; apply nonsingular; linarith
    cases r <;> cases s <;> simp [inverseGate,amplitude,forwardGate] <;>
      field_simp [hn] <;> ring

/-- Inverse of the independent coordinates, each with its own reporting rate. -/
def jointInverse (η : I → ℝ) (r o : I → Bool) : ℝ := ∏ i, inverseGate (η i) (r i) (o i)

/-- The reported output law of a labelled word of gates, independent given the hidden word. -/
def jointForward (η : I → ℝ) (o r : I → Bool) : ℝ := ∏ i, forwardGate (η i) (o i) (r i)

private theorem joint_product (η : I → ℝ) (r s : I → Bool) :
    (∑ o, jointInverse η r o * jointForward η o s) =
      ∏ i, ∑ b : Bool, inverseGate (η i) (r i) b * forwardGate (η i) b (s i) := by
  unfold jointInverse jointForward
  simp_rw [←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (b : Bool) => inverseGate (η i) (r i) b * forwardGate (η i) b (s i))).symm

/-- The full independent-coordinate decoder cancels the forward law exactly when each
coordinate avoids the singular rate one half. This includes one gate and the empty product. -/
theorem inverse_gate_cancels_flips (η : I → ℝ) :
    (∀ r s : I → Bool, (∑ o, jointInverse η r o * jointForward η o s) =
      if r=s then 1 else 0) ↔ ∀ i, η i ≠ 1/2 := by
  classical
  constructor
  · intro cancels j singular
    let r (_ : I) : Bool := false
    let s (i : I) : Bool := decide (i=j)
    have different : r ≠ s := by intro eq; have := congrFun eq j; simp [r,s] at this
    have all (i : I) : (∑ b : Bool, inverseGate (η i) (r i) b * forwardGate (η i) b (s i)) = 1 := by
      by_cases hi : η i = 1/2
      · by_cases mark : i=j <;> norm_num [r,s,mark,hi,singular,inverseGate,forwardGate,amplitude]
      · have mark : i≠j := fun eq => hi (eq ▸ singular)
        simpa [r,s,mark] using (bit_cancels_iff (η i)).mpr hi (r i) (s i)
    have wrong := cancels r s
    rw [joint_product] at wrong
    simp_rw [all] at wrong
    simp [different] at wrong
  · intro nonsingular r s
    rw [joint_product]
    simp_rw [fun i => (bit_cancels_iff (η i)).mpr (nonsingular i) (r i) (s i)]
    by_cases same : r=s
    · subst s; simp
    · obtain ⟨j,hj⟩ : ∃ i, r i ≠ s i := by contrapose! same; exact funext same
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr (fun h => (hj h).elim)), ite_eq_right_iff.mpr (fun h => (same h).elim)]

/-- The magnitude t of the centered inverse response and the large-column norm 1+2t.
At the singular rate total division gives t=0. -/
def magnitude (η : ℝ) : ℝ := |amplitude η|
/-- Sum of the absolute entries in the dominant one-gate column. -/
def columnMass (η : ℝ) : ℝ := 1+2*magnitude η
/-- Mean relative multiplier of the complementary column under the large-column weights. -/
def ratioMean (η : ℝ) : ℝ := (1-2*magnitude η) / columnMass η
/-- Reported bit indexing the dominating column, chosen by the signed amplitude. -/
def baseBit (η : ℝ) : Bool := decide (amplitude η < 0)
private def weight (η : ℝ) (r : Bool) : ℝ := if r then magnitude η else 1+magnitude η
private def multiplier (η : ℝ) (r : Bool) : ℝ :=
  if r then -1 else (1-magnitude η)/(1+magnitude η)
private def factor (η : ℝ) (r o : Bool) : ℝ :=
  if o = baseBit η then 1 else multiplier η r
private def signedWeight (η : ℝ) (r : Bool) : ℝ :=
  (if r then -1 else 1) * weight η r

private theorem t_nonneg (η : ℝ) : 0 ≤ magnitude η := abs_nonneg _
private theorem a_pos (η : ℝ) : 0 < columnMass η := by unfold columnMass; linarith [t_nonneg η]
private theorem w_nonneg (η : ℝ) (r : Bool) : 0 ≤ weight η r := by
  cases r <;> simp [weight,t_nonneg,add_nonneg]
private theorem abs_factor (η : ℝ) (r o : Bool) : |factor η r o| ≤ 1 := by
  have ht := t_nonneg η
  unfold factor
  split
  · exact (abs_one.le)
  · cases r
    · change |(1-magnitude η)/(1+magnitude η)|≤1
      rw [abs_le,le_div_iff₀ (by linarith),div_le_iff₀ (by linarith)]
      constructor <;> linarith
    · norm_num [multiplier]
private theorem gate_factor (η : ℝ) (r o : Bool) :
    inverseGate η r o = signedWeight η r * factor η r o := by
  by_cases h : amplitude η < 0
  · have hn : 1-amplitude η ≠ 0 := by linarith
    cases r <;> cases o <;>
      simp [inverseGate,signedWeight,weight,factor,baseBit,multiplier,magnitude,h,abs_of_neg h]
    field_simp [hn,show 1 + -amplitude η ≠ 0 by linarith]
    ring
  · have hp := le_of_not_gt h
    have hn : 1+amplitude η ≠ 0 := by linarith
    cases r <;> cases o <;>
      simp [inverseGate,signedWeight,weight,factor,baseBit,multiplier,magnitude,h,abs_of_nonneg hp]
    field_simp
private theorem abs_weight (η : ℝ) (r : Bool) : |signedWeight η r| = weight η r := by
  rw [signedWeight,abs_mul,abs_of_nonneg (w_nonneg η r)]
  cases r <;> simp

private theorem abs_diff {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) :
    |x-y| ≤ 1-x*y := by
  rw [abs_le] at hx hy ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤1+y)]
  · nlinarith [mul_nonneg (by linarith : 0≤1+x) (sub_nonneg.mpr hy.2)]

omit [Fintype I] [DecidableEq I] in
private theorem abs_prod_le_one {s : Finset I} {f : I → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s:=s) (f:=fun i => |f i|) (g:=fun _ => (1:ℝ))
    (fun i _ => abs_nonneg _) (fun i _ => hf i)

private def weightedProduct (η : I → ℝ) (f : I → Bool → ℝ) : ℝ :=
  ∑ r : I → Bool, (∏ i,weight (η i) (r i)) * (∏ i,f i (r i))

private theorem product_sum (η : I → ℝ) (f : I → Bool → ℝ) :
    weightedProduct η f = ∏ i, ∑ b : Bool, weight (η i) b * f i b := by
  unfold weightedProduct
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (b : Bool) => weight (η i) b * f i b)).symm

omit [DecidableEq I] in
private theorem row_product (η : I → ℝ) (r a b : I → Bool) :
    |jointInverse η r a - jointInverse η r b| =
      (∏ i,weight (η i) (r i)) *
      |(∏ i,factor (η i) (r i) (a i)) - ∏ i,factor (η i) (r i) (b i)| := by
  unfold jointInverse
  simp_rw [gate_factor, Finset.prod_mul_distrib]
  rw [←mul_sub,abs_mul,Finset.abs_prod]
  simp_rw [abs_weight]

private def pairMean (η : ℝ) (a b : Bool) : ℝ :=
  (∑ r : Bool, weight η r * (factor η r a * factor η r b)) / columnMass η

private theorem weighted_bounds (η : ℝ) (a b : Bool) :
    ratioMean η ≤ pairMean η a b ∧ pairMean η a b ≤ 1 := by
  have ht := t_nonneg η
  have hn : 0 < 1+magnitude η := by linarith
  have hl := a_pos η
  unfold ratioMean pairMean
  rw [div_le_div_iff_of_pos_right hl,div_le_iff₀ hl]
  by_cases ha : a = baseBit η <;> by_cases hb : b = baseBit η <;>
    simp [factor,ha,hb,weight,multiplier,columnMass] <;>
    constructor <;> field_simp <;> nlinarith [sq_nonneg (magnitude η),t_nonneg η]

private theorem mean_mark (η : ℝ) (b : Bool) :
    ∑ r : Bool, weight η r * factor η r b =
      columnMass η * (if b = baseBit η then 1 else ratioMean η) := by
  have hn := a_pos η
  have ht := t_nonneg η
  by_cases h : b = baseBit η
  · simp [factor,h,weight,columnMass]; ring
  · simp [factor,h,weight,multiplier,ratioMean,columnMass]
    field_simp
    ring

private theorem totalWeight (η : I → ℝ) :
    (∑ r : I → Bool, ∏ i, weight (η i) (r i)) = ∏ i, columnMass (η i) := by
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [weight,columnMass]; ring

private theorem scaled_upper (η : I → ℝ) (a b : I → Bool) :
    2 * totalVariation (fun r => jointInverse η r a) (fun r => jointInverse η r b)
      ≤ (∏ i, columnMass (η i)) * (1 - ∏ i, pairMean (η i) (a i) (b i)) := by
  let w (r : I → Bool) := ∏ i, weight (η i) (r i)
  let f (r o : I → Bool) := ∏ i, factor (η i) (r i) (o i)
  have h f' : |f f' a| ≤ 1 ∧ |f f' b| ≤ 1 :=
    ⟨abs_prod_le_one (fun i => abs_factor _ _ _), abs_prod_le_one (fun i => abs_factor _ _ _)⟩
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun r (_ : r ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (abs_diff (h r).1 (h r).2)
      (show 0≤w r by exact prod_nonneg (fun i _ => w_nonneg _ _)))
  unfold totalVariation
  simp_rw [row_product]
  change 2*(1/2*∑ r,w r*|f r a-f r b|) ≤ _
  have prod : (∑ r,w r*(f r a*f r b)) =
      (∏ i,columnMass (η i)) * ∏ i,pairMean (η i) (a i) (b i) := by
    simp only [f, ←Finset.prod_mul_distrib]
    change weightedProduct η (fun i r => factor (η i) r (a i) * factor (η i) r (b i)) = _
    rw [product_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold pairMean
    field_simp [(a_pos (η i)).ne']
  simp_rw [mul_sub,mul_one] at bound
  rw [Finset.sum_sub_distrib,prod] at bound
  change _ ≤ (∑ r : I → Bool, ∏ i, weight (η i) (r i)) - _ at bound
  rw [totalWeight] at bound
  linarith [bound]

private theorem scaled_base (η : I → ℝ) (b : I → Bool) :
    2 * totalVariation (fun r => jointInverse η r (fun i => baseBit (η i)))
      (fun r => jointInverse η r b) =
      (∏ i, columnMass (η i)) * (1 - ∏ i, if b i = baseBit (η i) then 1 else ratioMean (η i)) := by
  unfold totalVariation
  simp_rw [row_product]
  simp only [factor, ite_true, Finset.prod_const_one]
  have alpha (r : I → Bool) : ∏ i, factor (η i) (r i) (b i) ≤ 1 :=
    (le_abs_self _).trans (abs_prod_le_one (fun i => abs_factor _ _ _))
  change 2*(1/2*∑ r : I → Bool,(∏ i, weight (η i) (r i))*|1-∏ i,factor (η i) (r i) (b i)|) = _
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (alpha _)),mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,totalWeight]
  have prod := product_sum η (fun i r => factor (η i) r (b i))
  simp_rw [mean_mark,Finset.prod_mul_distrib] at prod
  change (∑ r : I → Bool,(∏ i,weight (η i) (r i))*(∏ i, factor (η i) (r i) (b i))) = _ at prod
  rw [prod]
  ring

private theorem mean_unit (η : ℝ) : |ratioMean η| ≤ 1 := by
  have h := a_pos η
  rw [abs_le]
  unfold ratioMean
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold columnMass
  constructor <;> linarith [t_nonneg η]

private theorem mean_order {u v : ℝ} (h : magnitude u ≤ magnitude v) :
    ratioMean v ≤ ratioMean u := by
  unfold ratioMean
  rw [div_le_div_iff₀ (a_pos v) (a_pos u)]
  unfold columnMass
  nlinarith

omit [Fintype I] in
private theorem prod_floor {s : Finset I} {f : I → ℝ} {m : ℝ} (hm : m≤0)
    (h : ∀ i, m≤f i) (hf : ∀ i, |f i|≤1) : m ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp; linarith
  | insert a s ha ih =>
    rw [prod_insert ha]
    let p := ∏ i ∈ s, f i
    have up : p ≤ 1 := (le_abs_self _).trans (abs_prod_le_one hf)
    have ua : f a ≤ 1 := (le_abs_self _).trans (hf a)
    by_cases am : 0 ≤ f a <;> by_cases sm : 0 ≤ p
    · exact hm.trans (mul_nonneg am sm)
    · exact le_trans ih (by change p ≤ f a*p; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ua) (le_of_not_ge sm)])
    · exact le_trans (h a) (by change f a ≤ f a*p; nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge am) (sub_nonneg.mpr up)])
    · exact hm.trans (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge am) (le_of_not_ge sm))

/-- Exact gain of the totalized tensor decoder. With maximum-amplitude gate j, a single
complementary bit is extremal at magnitude at least 1/2; below it every bit is complemented. -/
def extremeGain (η : I → ℝ) (j : I) : ℝ :=
  (∏ i,columnMass (η i)) * (1 - if 1/2 ≤ magnitude (η j) then ratioMean (η j)
    else ∏ i, ratioMean (η i)) / 2

/-- The attaining word flips a maximum-magnitude coordinate or all coordinates. -/
def extremeWord (η : I → ℝ) (j : I) (i : I) : Bool :=
  if 1/2 ≤ magnitude (η j) then
    if i=j then !(baseBit (η i)) else baseBit (η i)
  else !(baseBit (η i))

private theorem exact_word (η : I → ℝ) (j : I) :
    totalVariation (fun r => jointInverse η r (fun i => baseBit (η i)))
      (fun r => jointInverse η r (extremeWord η j)) = extremeGain η j := by
  have w := scaled_base η (extremeWord η j)
  have result : (∏ i, if extremeWord η j i = baseBit (η i) then 1 else ratioMean (η i)) =
      if 1/2 ≤ magnitude (η j) then ratioMean (η j) else ∏ i, ratioMean (η i) := by
    by_cases hj : 1/2≤ magnitude (η j)
    · simp only [hj,ite_true,extremeWord]
      rw [← univ.mul_prod_erase (fun i =>
        if (if i=j then !(baseBit (η i)) else baseBit (η i)) = baseBit (η i) then 1 else ratioMean (η i)) (mem_univ j)]
      simp only [ite_true,Bool.not_eq_self,ite_false]
      have one : (∏ i ∈ univ.erase j, if (if i=j then !(baseBit (η i)) else baseBit (η i)) = baseBit (η i) then (1:ℝ) else ratioMean (η i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp [Finset.ne_of_mem_erase hi]
      rw [one,mul_one]
    · simp only [extremeWord,ite_eq_right hj,Bool.not_eq_self,ite_false]
  rw [result] at w
  unfold extremeGain
  linarith

private theorem column_bound (η : I → ℝ) (j : I) (maximal : ∀ i, magnitude (η i)≤ magnitude (η j))
    (a b : I → Bool) :
    totalVariation (fun r => jointInverse η r a) (fun r => jointInverse η r b) ≤ extremeGain η j := by
  have upper := scaled_upper η a b
  have pp : 0≤∏ i,columnMass (η i) := prod_nonneg fun i _ => (a_pos _).le
  have lower : (if 1/2 ≤ magnitude (η j) then ratioMean (η j) else ∏ i, ratioMean (η i)) ≤
        ∏ i, pairMean (η i) (a i) (b i) := by
    by_cases hj : 1/2 ≤ magnitude (η j)
    · rw [ite_eq_left hj]
      have non : ratioMean (η j) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (a_pos _).le
      apply prod_floor non
      · intro i; exact (mean_order (maximal i)).trans (weighted_bounds _ _ _).1
      · intro i
        rw [abs_le]
        exact ⟨(abs_le.mp (mean_unit _)).1.trans (weighted_bounds _ _ _).1,(weighted_bounds _ _ _).2⟩
    · rw [ite_eq_right hj]
      apply Finset.prod_le_prod₀
      · intro i _
        apply div_nonneg _ (a_pos _).le
        linarith [maximal i]
      · intro i _; exact (weighted_bounds _ _ _).1
  unfold extremeGain
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left lower 1) pp]

private theorem nonnegative_candidate (L : (I → Bool) → (I → Bool) → ℝ) (j : I) (C : ℝ)
    (h : ∀ e : (I → Bool) → ℝ, (∑ o,e o)=0 → totalVariation (decode L e) 0 ≤ C*errorSize e) :
    0 ≤ C := by
  let a : I → Bool := fun _ => false
  let b : I → Bool := fun _ => true
  have ab : a≠b := by intro p; have := congrFun p j; simp [a,b] at this
  let e (o : I → Bool) : ℝ := (if o=a then 1 else 0) - (if o=b then 1 else 0)
  have zero : ∑ o,e o=0 := by simp [e,Finset.sum_sub_distrib]
  have pos : 0 < errorSize e := by
    unfold errorSize totalVariation
    have posTerm : 0 < |e a - (0 : (I → Bool) → ℝ) a| := by simp [e,ab]
    have small := Finset.single_le_sum (f:=fun i => |e i-(0 : (I → Bool) → ℝ) i|)
      (fun i _ => abs_nonneg _) (mem_univ a)
    linarith
  have non : 0≤totalVariation (decode L e) 0 := by unfold totalVariation; positivity
  exact nonneg_of_mul_nonneg_left (non.trans (h e zero)) pos

/-- For arbitrary real reporting rates and every real candidate bound the exact sharp
gain of the totalized decoder is attained at the specified comparison word. -/
theorem heterogeneous_reporting_gain (η : I → ℝ) (j : I)
    (maximal : ∀ i, magnitude (η i) ≤ magnitude (η j)) (C : ℝ) :
    ((∀ e : (I → Bool) → ℝ, (∑ o, e o)=0 →
      totalVariation (decode (jointInverse η) e) 0 ≤ C*errorSize e) ↔ extremeGain η j ≤ C) ∧
    totalVariation (fun r => jointInverse η r (fun i => baseBit (η i)))
      (fun r => jointInverse η r (extremeWord η j)) = extremeGain η j := by
  refine ⟨?_,exact_word η j⟩
  have non : 0 ≤ extremeGain η j := by
    rw [← exact_word η j]
    unfold totalVariation
    positivity
  constructor
  · intro bound
    have hc := nonnegative_candidate (jointInverse η) j C bound
    have cols := (signed_gain_iff_columns (jointInverse η) hc).mp bound
    rw [← exact_word η j]
    exact cols _ _
  · intro bound
    apply (signed_gain_iff_columns (jointInverse η) (non.trans bound)).mpr
    intro a b
    exact (column_bound η j maximal a b).trans bound

end D5.S3.TotalVariation.HeterogeneousHeightReuseNoise
