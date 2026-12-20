/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/OrderThreeReadout
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A relative native third turn preserves the exact single-probe depth optimum. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

/-!
Omega original.

After an identity reading, an order-three relative preparation measures a conjugation.
Its conjugation fibers contain the same number of right labels in each residue.
This extra output has a depth-independent conditional law.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.IdentityReadout
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativePreparations

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeReadout

def conjugateMatches (input : Fin 8) (right result : Side) : Bool :=
  sameProjectiveClass (twoSided (projectiveHurwitz right) (projectiveHurwitz right) (trigram input))
    (projectiveHurwitz result)

/-- Each identity reading and fixed right class determine the left class in the expected residue. -/
theorem identityLeftFiberCount : ∀ (p : Side × Side) (d : ZMod 3),
    (univ.filter (fun l : Side => rotationResidue l = d ∧ identityMatches (l,p.1) p.2)).card =
      if d = rotationResidue p.2 + rotationResidue p.1 then 1 else 0 := by
  decide +kernel

/-- The order-three conjugation readout has one preimage in each residue, within its conjugacy class. -/
theorem orderThreeConjugationFiberCount : ∀ (p : Fin 8 × Side) (d : ZMod 3),
    (univ.filter (fun r : Side => rotationResidue r = d ∧ conjugateMatches p.1 r p.2)).card =
      if rotationResidue p.2 = rotationResidue (.inr p.1) then 1 else 0 := by
  decide +kernel

def orderThreeLaw (input : Fin 8) (w : Side → ℝ) (j k : Side) : ℝ :=
  ∑ p : Side × Side, if identityMatches p j && conjugateMatches input p.2 k then w p.1 * w p.2 else 0

private theorem identity_left_weight (f : ZMod 3 → ℝ) (r j : Side) :
    (∑ l : Side, if identityMatches (l,r) j then f (rotationResidue l) else 0) =
      f (rotationResidue j + rotationResidue r) := by
  classical
  let d := rotationResidue j + rotationResidue r
  let P (l : Side) := identityMatches (l,r) j = true
  have hres {l : Side} (h : P l) : rotationResidue l = d := by
    by_contra hn
    have hc := identityLeftFiberCount (r,j) (rotationResidue l)
    rw [ite_eq_right hn] at hc
    have hm : l ∈ univ.filter (fun k : Side => rotationResidue k = rotationResidue l ∧ P k) := by
      simp only [mem_filter, Finset.mem_univ, true_and]
      exact h
    rw [show univ.filter (fun k : Side => rotationResidue k = rotationResidue l ∧ P k) = ∅ from
      Finset.card_eq_zero.mp hc] at hm
    exact Finset.notMem_empty l hm
  rw [← Finset.sum_filter]
  have hfilter : univ.filter P = univ.filter (fun l : Side => rotationResidue l = d ∧ P l) := by
    ext l
    simp only [mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨hres h,h⟩,And.right⟩
  have hc : (univ.filter P).card = 1 := by
    rw [hfilter]
    simpa only [P,d,ite_true] using identityLeftFiberCount (r,j) d
  calc
    _ = ∑ _l ∈ univ.filter P, f d := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hres (mem_filter.mp hl).2]
    _ = _ := by simp [hc,d]

private theorem identityLaw_right_sum (f : ZMod 3 → ℝ) (j : Side) :
    identityLaw (f ∘ rotationResidue) j =
      ∑ r : Side, f (rotationResidue j + rotationResidue r) * f (rotationResidue r) := by
  unfold identityLaw
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← identity_left_weight f r j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  cases identityMatches (l,r) j <;> simp

private theorem orderThreeLaw_right_sum (input : Fin 8) (f : ZMod 3 → ℝ) (j k : Side) :
    orderThreeLaw input (f ∘ rotationResidue) j k =
      ∑ r : Side, if conjugateMatches input r k then
        f (rotationResidue j + rotationResidue r) * f (rotationResidue r) else 0 := by
  unfold orderThreeLaw
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← identity_left_weight f r j, Finset.sum_mul]
  cases h : conjugateMatches input r k
  · simp [h]
  · simp only [h, Bool.and_true, ite_true, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro l _
    cases identityMatches (l,r) j <;> simp

/-- Conditional on the identity reading and either depth, the extra order-three
output is uniform on its four conjugates. -/
theorem orderThreeLaw_factor (input : Fin 8) (f : ZMod 3 → ℝ) (j k : Side) :
    orderThreeLaw input (f ∘ rotationResidue) j k = identityLaw (f ∘ rotationResidue) j *
      if rotationResidue k = rotationResidue (.inr input) then 1/4 else 0 := by
  classical
  rw [orderThreeLaw_right_sum, identityLaw_right_sum]
  rw [← Finset.sum_fiberwise (univ : Finset Side) rotationResidue,
    ← Finset.sum_fiberwise (univ : Finset Side) rotationResidue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  let c := f (rotationResidue j + d) * f d
  let ys := univ.filter (fun r : Side => rotationResidue r = d)
  let zs := univ.filter (fun r : Side => rotationResidue r = d ∧ conjugateMatches input r k)
  have hZ : ys.filter (fun r => conjugateMatches input r k) = zs := by
    ext r
    simp [ys,zs]
  have hh₁ : (∑ r ∈ ys, if conjugateMatches input r k then
      f (rotationResidue j + rotationResidue r) * f (rotationResidue r) else 0) = ∑ _r ∈ zs, c := by
    rw [← Finset.sum_filter,hZ]
    apply Finset.sum_congr rfl
    intro r hr
    have hd : rotationResidue r = d := (mem_filter.mp hr).2.1
    simp [c,hd]
  have hh₂ : (∑ r ∈ ys, f (rotationResidue j + rotationResidue r) * f (rotationResidue r)) = ∑ _r ∈ ys, c := by
    apply Finset.sum_congr rfl
    intro r hr
    have hd : rotationResidue r = d := (mem_filter.mp hr).2
    simp [c,hd]
  change (∑ r ∈ ys, if conjugateMatches input r k then
      f (rotationResidue j + rotationResidue r) * f (rotationResidue r) else 0) =
    (∑ r ∈ ys, f (rotationResidue j + rotationResidue r) * f (rotationResidue r)) * _
  rw [hh₁,hh₂,Finset.sum_const,Finset.sum_const,
    show zs.card = _ from orderThreeConjugationFiberCount (input,k) d,
    show ys.card = 4 from CommonProbeFiber.residue_population d]
  split_ifs <;> simp [nsmul_eq_mul]
  ring

private def conjugateFrequency (input : Fin 8) (k : Side) : ℝ :=
  if rotationResidue k = rotationResidue (.inr input) then 1/4 else 0

private theorem conjugateFrequency_nonneg (input : Fin 8) (k : Side) :
    0 ≤ conjugateFrequency input k := by
  unfold conjugateFrequency
  split_ifs <;> norm_num

private theorem conjugateFrequency_mass (input : Fin 8) : ∑ k : Side, conjugateFrequency input k = 1 := by
  unfold conjugateFrequency
  rw [← Finset.sum_filter, Finset.sum_const, CommonProbeFiber.residue_population]
  norm_num [nsmul_eq_mul]

private theorem orderThreeLaw_depth (input : Fin 8) (n : ℕ) (j k : Side) :
    orderThreeLaw input (sideLawAfterMore n) j k =
      identityLaw (sideLawAfterMore n) j * conjugateFrequency input k := by
  rw [show sideLawAfterMore n = residueWeight (zeroResidueMass (n+1)) ∘ rotationResidue from
    funext (sideLawAfterMore_formula n)]
  exact orderThreeLaw_factor input _ j k

/-- The second relative order-three observation leaves the optimal depth success unchanged. -/
theorem orderThree_no_depth_advantage (input : Fin 8) (n : ℕ) (decision : Side × Side → Bool) :
    let p := zeroResidueMass (n+1)
    let L := 1/2+p*(2-3*p)/4
    successProbability (fun j : Side × Side => orderThreeLaw input oneStepSideLaw j.1 j.2)
      (fun j => orderThreeLaw input (sideLawAfterMore n) j.1 j.2) id decision ≤ L ∧
    successProbability (fun j : Side × Side => orderThreeLaw input oneStepSideLaw j.1 j.2)
      (fun j => orderThreeLaw input (sideLawAfterMore n) j.1 j.2) id
      (fun j => !isAxisClass j.1) = L := by
  let p := zeroResidueMass (n+1)
  let L := 1/2+p*(2-3*p)/4
  let a := identityLaw oneStepSideLaw
  let b := identityLaw (sideLawAfterMore n)
  let v := conjugateFrequency input
  have hs (j k : Side) : orderThreeLaw input oneStepSideLaw j k = a j * v k :=
    orderThreeLaw_depth input 0 j k
  have hl (j k : Side) : orderThreeLaw input (sideLawAfterMore n) j k = b j * v k :=
    orderThreeLaw_depth input n j k
  have hopt (D : Side → Bool) : successProbability a b id D ≤ L :=
    (identity_general_depth_success n id D).1
  have hattain : successProbability a b id (fun j => !isAxisClass j) = L :=
    (identity_general_depth_success n id (fun j => !isAxisClass j)).2
  have hsplit (D : Side × Side → Bool) :
      successProbability (fun j : Side × Side => orderThreeLaw input oneStepSideLaw j.1 j.2)
        (fun j => orderThreeLaw input (sideLawAfterMore n) j.1 j.2) id D =
      ∑ k : Side, successProbability a b id (fun j => D (j,k)) * v k := by
    unfold successProbability
    rw [Fintype.sum_prod_type, Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [id_eq, div_mul_eq_mul_div, Finset.sum_mul, hs, hl]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl
  rw [hsplit,hsplit]
  constructor
  · calc
      _ ≤ ∑ k : Side, L * v k := Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_right (hopt (fun j => decision (j,k))) (conjugateFrequency_nonneg input k))
      _ = L := by rw [← Finset.mul_sum, conjugateFrequency_mass, mul_one]
  · simp only [hattain]
    rw [← Finset.mul_sum, conjugateFrequency_mass, mul_one]

private theorem conjugate_class_unique : ∀ (input : Fin 8) (r : Side),
    ∃! j : Side, conjugateMatches input r j := by
  have h : ∀ (input : Fin 8) (r : Side),
      (univ.filter (fun j : Side => conjugateMatches input r j)).card = 1 := by decide +kernel
  intro input r
  simpa only [mem_filter,Finset.mem_univ,true_and] using card_eq_one_iff_existsUnique.mp (h input r)

private def orderThreeLabel (input : Fin 8) (p : Side × Side) : Side × Side :=
  (Classical.choose (identity_class_unique p),Classical.choose (conjugate_class_unique input p.2))

private theorem orderThreeLabel_iff (input : Fin 8) (p j : Side × Side) :
    orderThreeLabel input p = j ↔ (identityMatches p j.1 && conjugateMatches input p.2 j.2) = true := by
  have hi := Classical.choose_spec (identity_class_unique p)
  have hj := Classical.choose_spec (conjugate_class_unique input p.2)
  constructor
  · rintro rfl
    exact Bool.and_eq_true_iff.mpr ⟨hi.1,hj.1⟩
  · intro h
    have h := Bool.and_eq_true_iff.mp h
    exact (Prod.ext (hi.2 _ h.1) (hj.2 _ h.2)).symm

private def outputsFromLabels (j : Side × Side) : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) :=
  (signQuotient (projectiveHurwitz j.1),signQuotient (projectiveHurwitz j.1 * projectiveHurwitz j.2))

private theorem norm_one (s : Side) : Quaternion.normSq (projectiveHurwitz s) = 1 := by
  have h : ∀ s : Side, Quaternion.normSq (projectiveHurwitz s) = 1 := by decide +kernel
  exact h s

private theorem star_times_shape (s : Side) : star (projectiveHurwitz s) * projectiveHurwitz s = 1 := by
  rw [Quaternion.star_mul_self,norm_one]
  rfl

/-- The identity output and the conjugated input determine the original second endpoint. -/
private theorem reconstruct_readout_actual (l r : Side) (x : ℍ[ℚ]) :
    twoSided (projectiveHurwitz l) (projectiveHurwitz r) x =
      twoSided (projectiveHurwitz l) (projectiveHurwitz r) 1 *
        twoSided (projectiveHurwitz r) (projectiveHurwitz r) x := by
  let a := projectiveHurwitz l
  let b := projectiveHurwitz r
  have hb : star b * b = 1 := star_times_shape r
  change twoSided a b x = twoSided a b 1 * twoSided b b x
  simp only [twoSided,mul_one]
  symm
  calc
    _ = a * (star b * b) * x * star b := by simp only [mul_assoc]
    _ = _ := by rw [hb,mul_one]

private theorem signProduct (a b c d : ℍ[ℚ])
    (ha : a = c ∨ a = -c) (hb : b = d ∨ b = -d) :
    signQuotient (a*b) = signQuotient (c*d) := by
  apply Quotient.sound
  change a*b = c*d ∨ a*b = -(c*d)
  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h,h'] <;> simp

/-- The two classified observations represent the actual ordered pair of projective outputs. -/
private theorem orderThree_reads_actual (input : Fin 8) (l r j k : Side)
    (hj : identityMatches (l,r) j) (hk : conjugateMatches input r k) :
    rationalEndpoint (l,r) (trigram input) = signQuotient (projectiveHurwitz j * projectiveHurwitz k) := by
  change signQuotient (twoSided (projectiveHurwitz l) (projectiveHurwitz r) (trigram input)) = _
  rw [reconstruct_readout_actual]
  exact signProduct _ _ _ _ (of_decide_eq_true hj) (of_decide_eq_true hk)


private theorem orderThreeLabel_yields_outputs (input : Fin 8) (p : Side × Side) :
    nativePair 1 (trigram input) p = outputsFromLabels (orderThreeLabel input p) := by
  have hi := (Classical.choose_spec (identity_class_unique p)).1
  have hj := (Classical.choose_spec (conjugate_class_unique input p.2)).1
  exact Prod.ext (Quotient.sound (show _ ∨ _ from of_decide_eq_true hi))
    (orderThree_reads_actual input p.1 p.2 _ _ hi hj)

private theorem orderThreeLaw_pushforward (input : Fin 8) (w : Side → ℝ) (j : Side × Side) :
    orderThreeLaw input w j.1 j.2 =
      ∑ p : Side × Side, if orderThreeLabel input p = j then independentLaw w p else 0 := by
  unfold orderThreeLaw
  exact Finset.sum_congr rfl fun p _ => by
    simp only [orderThreeLabel_iff, independentLaw]

private theorem orderThree_success_pushforward (input : Fin 8) (short long : Side → ℝ)
    (decision : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) → Bool) :
    successProbability (independentLaw short) (independentLaw long) (nativePair 1 (trigram input)) decision =
    successProbability (fun j : Side × Side => orderThreeLaw input short j.1 j.2)
      (fun j => orderThreeLaw input long j.1 j.2) id (decision ∘ outputsFromLabels) := by
  unfold successProbability
  congr 1
  simp only [id_eq,Function.comp_apply,orderThreeLaw_pushforward]
  let W (j p : Side × Side) := if decision (outputsFromLabels j) then independentLaw long p else independentLaw short p
  have ht (j : Side × Side) : (if decision (outputsFromLabels j) then
      ∑ p, if orderThreeLabel input p = j then independentLaw long p else 0
    else ∑ p, if orderThreeLabel input p = j then independentLaw short p else 0) =
      ∑ p, if orderThreeLabel input p = j then W j p else 0 := by
    cases h : decision (outputsFromLabels j) <;> simp only [W,h,Bool.false_eq_true,ite_false,ite_true]
  rw [show (∑ j : Side × Side, if decision (outputsFromLabels j) then
      ∑ p, if orderThreeLabel input p = j then independentLaw long p else 0
    else ∑ p, if orderThreeLabel input p = j then independentLaw short p else 0) = _ from
      Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (orderThreeLabel input p)]
  · simp only [orderThreeLabel_yields_outputs,ite_true,W]
  · exact fun j _ hj => ite_eq_right (Ne.symm hj)
  · exact fun h => (h (mem_univ _)).elim

private theorem distinct_signed_labels : ∀ (p : Side × Side),
    sameProjectiveClass (projectiveHurwitz p.1) (projectiveHurwitz p.2) → p.1 = p.2 := by
  decide +kernel

private def identityOnlyDecision (o : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ)) : Bool := by
  classical
  exact !decide (∃ a : Fin 4, o.1 = signQuotient (projectiveHurwitz (.inl a)))

private theorem identityOnlyDecision_outputs (j : Side × Side) :
    identityOnlyDecision (outputsFromLabels j) = !isAxisClass j.1 := by
  classical
  have h : (∃ a : Fin 4, (outputsFromLabels j).1 = signQuotient (projectiveHurwitz (.inl a))) ↔
      isAxisClass j.1 = true := by
    rcases j with ⟨a,b⟩
    constructor
    · rintro ⟨x,hx⟩
      have hsign : projectiveHurwitz a = projectiveHurwitz (.inl x) ∨
          projectiveHurwitz a = -projectiveHurwitz (.inl x) := Quotient.exact hx
      have ha : a = .inl x := distinct_signed_labels (a,.inl x) (decide_eq_true hsign)
      simp [ha,isAxisClass]
    · cases a with
      | inl x => exact fun _ => ⟨x,rfl⟩
      | inr x => simp [isAxisClass]
  simp only [identityOnlyDecision, h, Bool.decide_eq_true]

/-- The actual pair of projective endpoint outputs at the identity and a relative order-three
preparation preserves the single native optimum, attained by using the first output alone. -/
theorem native_orderThree_pair_success (input : Fin 8) (n : ℕ)
    (decision : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) → Bool) :
    let p := zeroResidueMass (n+1)
    let L := 1/2+p*(2-3*p)/4
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair 1 (trigram input)) decision ≤ L ∧
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair 1 (trigram input)) identityOnlyDecision = L := by
  dsimp only
  rw [orderThree_success_pushforward,orderThree_success_pushforward]
  have h : identityOnlyDecision ∘ outputsFromLabels = fun j => !isAxisClass j.1 :=
    funext identityOnlyDecision_outputs
  rw [h]
  exact orderThree_no_depth_advantage input n (decision ∘ outputsFromLabels)

private theorem rep_mul_star : ∀ base : Side, projectiveHurwitz base * star (projectiveHurwitz base) = 1 := by
  decide +kernel

private theorem rep_star_mul : ∀ base : Side, star (projectiveHurwitz base) * projectiveHurwitz base = 1 := by
  decide +kernel

private theorem rightFrame_cancel (base : Side) (o : (ProjectiveReadout ℚ)) :
    rightFrame (projectiveHurwitz base) (rightFrame (star (projectiveHurwitz base)) o) = o := by
  refine Quotient.inductionOn o ?_
  intro q
  change signQuotient (q * star (projectiveHurwitz base) * projectiveHurwitz base) = signQuotient q
  rw [mul_assoc, rep_star_mul, mul_one]

private theorem nativePairFrame_cancel (base : Side)
    (o : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ)) :
    nativePairFrame (projectiveHurwitz base) (nativePairFrame (star (projectiveHurwitz base)) o) = o :=
  Prod.ext (rightFrame_cancel base o.1) (rightFrame_cancel base o.2)

/-- Every actual order-three relative second preparation yields the single-native optimum,
for any native first preparation and any compared positive depth. -/
theorem arbitrary_native_orderThree_pair_success (base : Side) (input : Fin 8) (n : ℕ)
    (decision : (ProjectiveReadout ℚ) × (ProjectiveReadout ℚ) → Bool) :
    let p := zeroResidueMass (n+1)
    let L := 1/2+p*(2-3*p)/4
    let q := trigram input * projectiveHurwitz base
    successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair (projectiveHurwitz base) q) decision ≤ L ∧
    ∃ best, successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair (projectiveHurwitz base) q) best = L := by
  let u := projectiveHurwitz base
  let q := trigram input * u
  have hr : q * star u = trigram input := by simp only [q,mul_assoc,rep_mul_star,mul_one,u]
  have upper := (native_orderThree_pair_success input n (decision ∘ nativePairFrame u)).1
  have normalize_upper := native_pair_success_normalized n base q (decision ∘ nativePairFrame u)
  change successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
    (nativePair u q) _ = successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
    (nativePair 1 (q * star u)) _ at normalize_upper
  have hD : (decision ∘ nativePairFrame u) ∘ nativePairFrame (star u) = decision :=
    funext fun o => congrArg decision (nativePairFrame_cancel base o)
  rw [hD,hr] at normalize_upper
  exact ⟨normalize_upper.trans_le upper, by
    obtain ⟨best,hbest⟩ := (show ∃ best, successProbability (independentLaw oneStepSideLaw)
        (independentLaw (sideLawAfterMore n)) (nativePair 1 (trigram input)) best = _ from
      ⟨_, (native_orderThree_pair_success input n decision).2⟩)
    refine ⟨best ∘ nativePairFrame (star u), ?_⟩
    rw [show successProbability (independentLaw oneStepSideLaw) (independentLaw (sideLawAfterMore n))
      (nativePair u q) (best ∘ nativePairFrame (star u)) = successProbability (independentLaw oneStepSideLaw)
      (independentLaw (sideLawAfterMore n)) (nativePair 1 (q * star u)) best from
      native_pair_success_normalized n base q best, hr]
    exact hbest⟩

/-- For a relative third turn at any native first input, the actual pair of real
projective observations has the same exact optimum as a single native reading. -/
theorem word_native_third_turn_pair_optimum (n : ℕ) (base : Side) (j : Fin 8) :
    let p := zeroResidueMass (n+2)
    let L := 1/2+p*(2-3*p)/4
    let read := realPairReadout (projectiveHurwitz base) (trigram j * projectiveHurwitz base)
    (∀ D : ProjectiveReadout ℝ × ProjectiveReadout ℝ → Bool, wordSuccess n read D ≤ L) ∧
    ∃ D : ProjectiveReadout ℝ × ProjectiveReadout ℝ → Bool, wordSuccess n read D = L := by
  constructor
  · intro D
    rw [word_native_pair_success]
    exact (arbitrary_native_orderThree_pair_success base j (n+1) (D ∘ realPairInclusion)).1
  · obtain ⟨best,hbest⟩ :=
      (arbitrary_native_orderThree_pair_success base j (n+1) (fun _ => false)).2
    let D := best ∘ Function.invFun realPairInclusion
    have h : D ∘ realPairInclusion = best := by
      funext o
      exact congrArg best (Function.leftInverse_invFun realPairInclusion.injective o)
    refine ⟨D,?_⟩
    rw [word_native_pair_success,h]
    exact hbest

/-- Every native first preparation has the exact one-reading optimum L in the
actual shared-word experiment. The attaining decision uses its one output. -/
theorem word_native_single_optimum (n : ℕ) (base : Side) :
    let p := zeroResidueMass (n+2)
    let L := 1/2+p*(2-3*p)/4
    let read := fun o : ℍ[ℝ] → ProjectiveReadout ℝ => o (realify (projectiveHurwitz base))
    (∀ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D ≤ L) ∧
    ∃ D : ProjectiveReadout ℝ → Bool, wordSuccess n read D = L := by
  let u := projectiveHurwitz base
  let q := trigram 0 * u
  have hr : q * star u = trigram 0 := by
    simp only [q,mul_assoc,show u * star u = 1 from rep_mul_star base,mul_one]
  have asPair (D : ProjectiveReadout ℝ → Bool) :
      wordSuccess n (fun o => o (realify u)) D =
        wordSuccess n (realPairReadout u q) (D ∘ Prod.fst) := rfl
  constructor
  · intro D
    change wordSuccess n (fun o => o (realify u)) D ≤ _
    rw [asPair]
    exact (word_native_third_turn_pair_optimum n base 0).1 (D ∘ Prod.fst)
  · let D : ProjectiveReadout ℝ → Bool := fun o =>
      identityOnlyDecision (rightFrame (star u) (Function.invFun realReadoutInclusion o),
        signQuotient (1 : ℍ[ℚ]))
    refine ⟨D,?_⟩
    change wordSuccess n (fun o => o (realify u)) D = _
    rw [asPair,word_native_pair_success]
    have hD : (D ∘ Prod.fst) ∘ realPairInclusion =
        identityOnlyDecision ∘ nativePairFrame (star u) := by
      funext o
      change identityOnlyDecision (
          rightFrame (star u) (Function.invFun realReadoutInclusion (realReadoutInclusion o.1)),
          signQuotient (1 : ℍ[ℚ])) =
        identityOnlyDecision (rightFrame (star u) o.1,rightFrame (star u) o.2)
      rw [Function.leftInverse_invFun realReadoutInclusion.injective]
      rfl
    rw [hD,native_pair_success_normalized,hr]
    exact (native_orderThree_pair_success 0 (n+1) identityOnlyDecision).2

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.OrderThreeReadout
