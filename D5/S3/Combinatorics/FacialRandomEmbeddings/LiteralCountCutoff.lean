/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralCountCutoff
   mirror-E: none(waiver:literal-signed-word-count-cutoff)
   anchors: []
   utility: none
   digest: The exact minimax decoder of literal pinned signed words is a one-cutoff rule on informative cap counts. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDecoderRefinement

namespace FiniteThreshold
open scoped BigOperators
variable {A : Type*} [Fintype A]

/-- The same finite minimax risk is attained using the explicit tied breakpoint rule. -/
theorem explicit_minimax (a b : A → ℚ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) :
    ∃ (x r : ℚ) (θ : A → ℚ), 0≤x ∧ x≤1 ∧ 0≤r ∧ r≤1 ∧
      (∀ i,θ i=if x<threshold a b i then 1 else if x=threshold a b i then r else 0) ∧
      (∀ i,0≤θ i ∧ θ i≤1) ∧ lossP a θ=lossQ b θ ∧
      lossP a θ=(∑ i,min (x*a i) ((1-x)*b i)) := by
  let w : A → ℚ := fun i => a i+b i
  let t := threshold a b
  let T := ∑ i,b i
  have hw : ∀ i,0≤w i := fun i => add_nonneg (ha i) (hb i)
  have ht := threshold_range a b ha hb
  have hT0 : 0≤T := Finset.sum_nonneg (fun i _ => hb i)
  have hT1 : T≤∑ i,w i := Finset.sum_le_sum fun i _ => by dsimp [w]; linarith [ha i]
  obtain ⟨x,hx0,hx1,hlo,hhi⟩ := pivot_exists w t T hw ht hT0 hT1
  let θ := tieMix w t T x
  have hθ := tieMix_range w t T x hlo hhi
  have hbal := tieMix_balance w t T x hlo hhi
  have hEq : lossP a θ=lossQ b θ := by
    unfold lossP lossQ
    change (∑ i,(a i+b i)*θ i)=∑ i,b i at hbal
    simp_rw [add_mul] at hbal
    rw [Finset.sum_add_distrib] at hbal
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
    linarith
  have hrow (i : A) :
      x*a i*θ i+(1-x)*b i*(1-θ i)=min (x*a i) ((1-x)*b i) := by
    by_cases hzero : w i=0
    · have ha0 : a i=0 := by dsimp [w] at hzero; linarith [ha i,hb i]
      have hb0 : b i=0 := by dsimp [w] at hzero; linarith [ha i,hb i]
      simp [ha0,hb0]
    · have hpos : 0<w i := lt_of_le_of_ne (hw i) (Ne.symm hzero)
      have ht' : t i=b i/w i := rfl
      unfold θ tieMix
      by_cases hlt : x<t i
      · have hmul := (lt_div_iff₀ hpos).mp (ht' ▸ hlt)
        have hle : x*a i≤(1-x)*b i := by dsimp [w] at hmul; nlinarith
        simp [hlt,min_eq_left hle]
      · by_cases heq : x=t i
        · have hmul := (eq_div_iff (ne_of_gt hpos)).mp (ht' ▸ heq)
          have hE : x*a i=(1-x)*b i := by dsimp [w] at hmul; nlinarith
          rw [ite_eq_right hlt, ite_eq_left heq]
          rw [min_eq_left hE.le,←hE]
          ring
        · have hge := (div_le_iff₀ hpos).mp (ht' ▸ le_of_not_gt hlt)
          have hle : (1-x)*b i≤x*a i := by dsimp [w] at hge; nlinarith
          simp [hlt,heq,min_eq_right hle]
  have hweighted (φ : A → ℚ) : (∑ i,(x*a i*φ i+(1-x)*b i*(1-φ i)))=
      x*lossP a φ+(1-x)*lossQ b φ := by
    unfold lossP lossQ
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hv : lossP a θ=∑ i,min (x*a i) ((1-x)*b i) := by
    rw [←Finset.sum_congr rfl (fun i _ => hrow i),hweighted,hEq]
    ring
  let r := (T-gtMass w t x)/(geMass w t x-gtMass w t x)
  have hr0 : 0≤r := div_nonneg (sub_nonneg.mpr hlo) (by linarith)
  have hr1 : r≤1 := by
    by_cases h : geMass w t x-gtMass w t x=0
    · simp [r,h]
    · apply (div_le_iff₀ (show 0<geMass w t x-gtMass w t x from
        lt_of_le_of_ne (by linarith) (Ne.symm h))).mpr
      linarith
  exact ⟨x,r,θ,hx0,hx1,hr0,hr1,fun _=>rfl,hθ,hEq,hv⟩

#print axioms explicit_minimax
end FiniteThreshold

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteThreshold FiniteDecoder UniformFibreDecoder
noncomputable section

theorem literal_threshold_order {n : ℕ} (R : Finset (Fin (n+2))) (δ j k : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hjk : j<k) (hk : k≤n+2-R.card-δ) :
    literalCountThreshold R δ k<literalCountThreshold R δ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j=k
    · subst j
      exact literal_count_threshold_strict R δ k hR h2 (by omega)
    · exact (literal_count_threshold_strict R δ k hR h2 (by omega)).trans
        (ih (by omega) (by omega))

#print axioms literal_threshold_order

/-- Every informative physical count lies in the collision-free shared support.
Tail rows have their own source conditional law as fallback and cost zero. -/
theorem informative_count_bounds {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (a : labels (physical R δ) capCount)
    (htv : 0<tv (row (physical R δ) (physical R δ) capCount a)
      (row (physical R δ) (collisionFree R δ) capCount a)) :
    R.card≤a.val ∧ a.val+δ≤n+2 := by
  have hn : (fibre (collisionFree R δ) capCount a.val).Nonempty := by
    by_contra h
    have hs := source_nonempty (physical R δ) capCount a
    simp [row,hs,h,tv] at htv
  obtain ⟨w,hw⟩ := hn
  have hwE := (Finset.mem_filter.mp hw).1
  have hwa := (Finset.mem_filter.mp hw).2
  have hp := collision_subset R δ hwE
  have hpin := (Finset.mem_filter.mp hp).2.1
  refine ⟨?_,?_⟩
  · rw [←hwa]
    exact Finset.card_le_card hpin
  · rw [←hwa]
    exact collision_count_ceiling R δ hR hwE

#print axioms informative_count_bounds

/-- The actual physical minimax decoder mixes only the two original conditional
rows. All informative counts below the unique threshold use the collision-free
row, all above use the physical row, and at most one count is tied. The
zero-distance rows are immaterial, including the physical-only tail. -/
theorem literal_one_cutoff_decoder {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hd : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    let p := weight S S capCount
    let q := weight S E capCount
    let F := row S S capCount
    let G := row S E capCount
    ∃ (x r : ℚ) (θ : labels S capCount → ℚ),
      0≤x ∧ x≤1 ∧ 0≤r ∧ r≤1 ∧ (∀ a,0≤θ a ∧ θ a≤1) ∧
      (∀ a,0<tv (F a) (G a) →
        θ a=if x<literalCountThreshold R δ (a.val-R.card) then 1
          else if x=literalCountThreshold R δ (a.val-R.card) then r else 0) ∧
      (∀ a b, a.val<b.val → 0<tv (F a) (G a) → 0<tv (F b) (G b) →
        (literalCountThreshold R δ (b.val-R.card)<literalCountThreshold R δ (a.val-R.card)) ∧
        θ b≤θ a) ∧
      (∀ a,∑ w,mix θ F G a w=1) ∧
      (∀ a w,0≤mix θ F G a w) ∧
      (∀ a w,capCount w≠a.val → mix θ F G a w=0) ∧
      risk p F (mix θ F G)=risk q G (mix θ F G) ∧
      risk p F (mix θ F G)=(∑ a,min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a)))) ∧
      ∀ K, risk p F (mix θ F G)≤max (risk p F K) (risk q G K) := by
  dsimp
  let S := physical R δ
  let E := collisionFree R δ
  let p := weight S S capCount
  let q := weight S E capCount
  let F := row S S capCount
  let G := row S E capCount
  let A := fun a => p a*tv (F a) (G a)
  let B := fun a => q a*tv (F a) (G a)
  have hp := weight_nonneg S S capCount
  have hq := weight_nonneg S E capCount
  obtain ⟨x,r,θ,hx0,hx1,hr0,hr1,hform,hθ,he,hv⟩ := explicit_minimax A B
    (fun a=>mul_nonneg (hp a) (tv_nonneg (F a) (G a)))
    (fun a=>mul_nonneg (hq a) (tv_nonneg (F a) (G a)))
  have hr := mix_risks p q F G θ hθ
  have hcut (a : labels S capCount) (ha : 0<tv (F a) (G a)) :
      θ a=if x<literalCountThreshold R δ (a.val-R.card) then 1
          else if x=literalCountThreshold R δ (a.val-R.card) then r else 0 := by
    have h := informative_count_bounds R δ hR a ha
    have hb := literal_threshold_is_decoder_breakpoint R δ (a.val-R.card)
      hR (by omega) hd a (by omega) ha
    rw [hform a]
    change threshold A B a = _ at hb
    rw [hb]
  have hmono (a b : labels S capCount) (hab : a.val<b.val)
      (ha : 0<tv (F a) (G a)) (hb : 0<tv (F b) (G b)) :
      literalCountThreshold R δ (b.val-R.card)<literalCountThreshold R δ (a.val-R.card) ∧
      θ b≤θ a := by
    have hba := informative_count_bounds R δ hR a ha
    have hbb := informative_count_bounds R δ hR b hb
    have hlt := literal_threshold_order R δ (a.val-R.card) (b.val-R.card) hR h2
      (by omega) (by omega)
    refine ⟨hlt,?_⟩
    by_cases h : x<literalCountThreshold R δ (a.val-R.card)
    · rw [hcut a ha,ite_eq_left h]
      exact (hθ b).2
    · have h' : ¬x<literalCountThreshold R δ (b.val-R.card) := by linarith
      have h'' : x≠literalCountThreshold R δ (b.val-R.card) := by linarith
      rw [hcut b hb,ite_eq_right h',ite_eq_right h'']
      exact (hθ a).1
  obtain ⟨hm,hn,hs⟩ := mix_is_legal θ F G (fun a w=>capCount w=a.val) hθ
    (row_mass S S capCount) (row_mass S E capCount)
    (row_nonneg S S capCount) (row_nonneg S E capCount)
    (row_legal S S capCount) (row_legal S E capCount)
  refine ⟨x,r,θ,hx0,hx1,hr0,hr1,hθ,hcut,hmono,hm,hn,hs,
    hr.1.trans (he.trans hr.2.symm),hr.1.trans hv,?_⟩
  intro K
  have hl := weighted_lower p q F G K x hp hq hx0 hx1
  change (∑ i,min (x*A i) ((1-x)*B i))≤_ at hl
  rw [←hv,←hr.1] at hl
  have hP := mul_le_mul_of_nonneg_left (le_max_left (risk p F K) (risk q G K)) hx0
  have hQ := mul_le_mul_of_nonneg_left (le_max_right (risk p F K) (risk q G K)) (sub_nonneg.mpr hx1)
  nlinarith

#print axioms literal_one_cutoff_decoder

/-- In the original signed-word model the exact one-cutoff reconstruction
is strictly better than blind mixing and no full cap-mask decoder has a lower
optimal worst risk. Both comparisons use the same actual two word laws. -/
theorem literal_cutoff_full_information {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hd : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    let p := weight S S capCount
    let q := weight S E capCount
    let F := row S S capCount
    let G := row S E capCount
    ∃ (x r : ℚ) (θ : labels S capCount → ℚ),
      0≤x ∧ x≤1 ∧ 0≤r ∧ r≤1 ∧ (∀ a,0≤θ a ∧ θ a≤1) ∧
      (∀ a,0<tv (F a) (G a) →
        θ a=if x<literalCountThreshold R δ (a.val-R.card) then 1
          else if x=literalCountThreshold R δ (a.val-R.card) then r else 0) ∧
      (∀ a,∑ w,mix θ F G a w=1) ∧
      (∀ a w,0≤mix θ F G a w) ∧
      (∀ a w,capCount w≠a.val → mix θ F G a w=0) ∧
      risk p F (mix θ F G)=risk q G (mix θ F G) ∧
      risk p F (mix θ F G)<(1-(E.card:ℚ)/S.card)/2 ∧
      (∀ L, risk p F (mix θ F G)≤max (risk p F L) (risk q G L)) ∧
      (∀ K, risk p F (mix θ F G)≤
        max (risk (weight S S capMask) (row S S capMask) K)
          (risk (weight S E capMask) (row S E capMask) K)) := by
  dsimp only
  obtain ⟨x,r,θ,hx0,hx1,hr0,hr1,hθ,hcut,_,hm,hn,hs,he,hv,hmin⟩ :=
    literal_one_cutoff_decoder R δ hR h2 hd
  obtain ⟨L,_,_,_,hL⟩ := literal_strict_count_gain R δ hR h2 hd
  refine ⟨x,r,θ,hx0,hx1,hr0,hr1,hθ,hcut,hm,hn,hs,he,
    (hmin L).trans_lt hL,hmin,?_⟩
  intro K
  let S := physical R δ
  let E := collisionFree R δ
  have hdual := literal_mask_count_dual_eq R δ hR hd x hx0 hx1
  have hbound := weighted_lower (weight S S capMask) (weight S E capMask)
    (row S S capMask) (row S E capMask) K x
    (weight_nonneg S S capMask) (weight_nonneg S E capMask) hx0 hx1
  change dualScore S E capMask x≤_ at hbound
  change risk (weight S S capCount) (row S S capCount)
    (mix θ (row S S capCount) (row S E capCount))=dualScore S E capCount x at hv
  rw [hdual,←hv] at hbound
  have hP := mul_le_mul_of_nonneg_left (le_max_left
    (risk (weight S S capMask) (row S S capMask) K)
    (risk (weight S E capMask) (row S E capMask) K)) hx0
  have hQ := mul_le_mul_of_nonneg_left (le_max_right
    (risk (weight S S capMask) (row S S capMask) K)
    (risk (weight S E capMask) (row S E capMask) K)) (sub_nonneg.mpr hx1)
  nlinarith only [hbound,hP,hQ]

#print axioms literal_cutoff_full_information
end
end ActualDiamondDecoder
