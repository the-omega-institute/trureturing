/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/MaskBridge
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Correspondence between coupon triples and the bitmask certificate. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.Relabel
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Search

/-! The Finset support and the certificate's bitmask support describe the same draws. -/

open Finset
open scoped BigOperators

namespace ZderzhikovSupport

set_option linter.deprecated false

private def maskFinset (m : ℕ) : Finset (Fin 7) :=
  univ.filter fun i => m.testBit i.val

private theorem card_maskFinset : ∀ a : SevenCoupon.Pack,
    (maskFinset (SevenCoupon.mask a)).card = 3 := by decide

def maskTriple (a : SevenCoupon.Pack) : Triple :=
  ⟨maskFinset (SevenCoupon.mask a), card_maskFinset a⟩

private theorem maskTriple.injective : Function.Injective maskTriple := by
  have h : ∀ a b, maskTriple a = maskTriple b → a = b := by decide
  exact fun {_ _} => h _ _

private theorem card_triple : Fintype.card Triple = 35 := by
  change Fintype.card { A : Finset (Fin 7) // A.card = 3 } = 35
  rw [Fintype.card_of_subtype (p := fun (A : Finset (Fin 7)) => A.card = 3)
    (univ.powersetCard 3) (fun A => by simp), card_powersetCard]
  decide

/-- The certificate's index is the position of the seven-bit mask in increasing order. -/
noncomputable def maskEquiv : SevenCoupon.Pack ≃ Triple :=
  Equiv.ofBijective maskTriple ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨maskTriple.injective, by rw [card_triple]; decide⟩)

private theorem mem_maskEquiv (a : SevenCoupon.Pack) (i : Fin 7) :
    i ∈ (maskEquiv a).val ↔ (SevenCoupon.mask a).testBit i.val = true := by
  change i ∈ maskFinset (SevenCoupon.mask a) ↔ _
  simp [maskFinset]

private theorem mask_lt : ∀ a : SevenCoupon.Pack, SevenCoupon.mask a < 2^7 := by decide

private theorem testBit_high (m : ℕ) (hm : m < 2^7) (i : ℕ) (hi : 7 ≤ i) :
    m.testBit i = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_top : ∀ i : Fin 7, (127 : ℕ).testBit i.val = true := by decide

/-- The two coverage tests agree for every ordered draw. -/
theorem mask_covers (a b c : SevenCoupon.Pack) :
    SevenCoupon.covers a b c = true ↔ Covers (maskEquiv a) (maskEquiv b) (maskEquiv c) := by
  rw [SevenCoupon.covers, beq_iff_eq]
  constructor
  · intro h
    apply eq_univ_of_forall
    intro i
    have hi := congrArg (fun m : ℕ => m.testBit i.val) h
    simpa only [Nat.testBit_or, testBit_top, Bool.or_eq_true, mem_union, mem_maskEquiv] using hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 7
    · let i : Fin 7 := ⟨n, hn⟩
      have hi : i ∈ (maskEquiv a).val ∪ (maskEquiv b).val ∪ (maskEquiv c).val := by
        unfold Covers at h
        rw [h]
        exact mem_univ _
      change (_ : ℕ).testBit i.val = (127 : ℕ).testBit i.val
      rw [testBit_top]
      simpa only [Nat.testBit_or, Bool.or_eq_true, mem_union, mem_maskEquiv] using hi
    · have hi : 7 ≤ n := le_of_not_gt hn
      simp only [Nat.testBit_or, testBit_high _ (mask_lt _) n hi,
        testBit_high 127 (by decide) n hi, Bool.or_false]

private theorem testBit_two (i p q : Fin 7) :
    ((1 <<< p.val) ||| (1 <<< q.val) : ℕ).testBit i.val = (decide (i = p) || decide (i = q)) := by
  have h : ∀ i p q : Fin 7,
      ((1 <<< p.val) ||| (1 <<< q.val) : ℕ).testBit i.val = (decide (i = p) || decide (i = q)) := by
    decide
  exact h i p q

private theorem replace_coupon {p q : Fin 7} {a b : SevenCoupon.Pack}
    (hpq : p ≠ q) (hpa : p ∈ (maskEquiv a).val) (hqa : q ∉ (maskEquiv a).val)
    (hb : SevenCoupon.mask b = SevenCoupon.mask a ^^^ ((1 <<< p.val) ||| (1 <<< q.val))) :
    (maskEquiv b).val = insert q ((maskEquiv a).val.erase p) := by
  ext i
  simp only [mem_maskEquiv, hb, Nat.testBit_xor, testBit_two, mem_insert, mem_erase]
  by_cases hip : i = p
  · subst i
    simp [hpq, (mem_maskEquiv a p).mp hpa]
  by_cases hiq : i = q
  · subst i
    have hf : (SevenCoupon.mask a).testBit q.val = false := Bool.eq_false_iff.mpr
      (fun h => hqa ((mem_maskEquiv a q).mpr h))
    simp [hf]
  · simp [hip, hiq]

private theorem mk_mask_rectangle {x : Triple → ℝ} {p q : Fin 7} {a b c d : SevenCoupon.Pack}
    (h : SevenCoupon.rectangle p q a b c d = true)
    (ha : maskEquiv a ∈ support x) (hb : maskEquiv b ∈ support x)
    (hc : maskEquiv c ∈ support x) (hd : maskEquiv d ∈ support x) :
    Rectangle (support x) := by
  simp only [SevenCoupon.rectangle, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpq, hpa⟩, hqa⟩, hpc⟩, hqc⟩, hac⟩, hb'⟩, hd'⟩ := h
  have hpA := (mem_maskEquiv a p).mpr hpa
  have hpC := (mem_maskEquiv c p).mpr hpc
  have hqA : q ∉ (maskEquiv a).val := by simpa [mem_maskEquiv] using hqa
  have hqC : q ∉ (maskEquiv c).val := by simpa [mem_maskEquiv] using hqc
  let D := (maskEquiv a).val.erase p
  let E := (maskEquiv c).val.erase p
  have hA : (maskEquiv a).val = insert p D := (insert_erase hpA).symm
  have hC : (maskEquiv c).val = insert p E := (insert_erase hpC).symm
  have hDE : D ≠ E := by
    intro he
    exact hac (maskEquiv.injective (Subtype.ext (hA.trans (he ▸ hC.symm))))
  refine ⟨p, q, D, E, hpq, hDE, ?_, ?_, by simp [D], ?_, by simp [E], ?_,
    maskEquiv a, maskEquiv b, maskEquiv c, maskEquiv d, hA, replace_coupon hpq hpA hqA hb', hC,
    replace_coupon hpq hpC hqC hd', ha, hb, hc, hd⟩
  · dsimp only [D]
    rw [card_erase_of_mem hpA, (maskEquiv a).property]
  · dsimp only [E]
    rw [card_erase_of_mem hpC, (maskEquiv c).property]
  · exact fun h => hqA (mem_of_mem_erase h)
  · exact fun h => hqC (mem_of_mem_erase h)

/-- The geometric support hypotheses imply the certificate's Boolean interface. -/
theorem mask_admissible {x : Triple → ℝ} (hp : PairCompletion (support x))
    (hr : ¬ Rectangle (support x)) :
    SevenCoupon.Admissible (fun a => decide (maskEquiv a ∈ support x)) := by
  constructor
  · intro p q a b c d h
    by_contra! hn
    exact hr (mk_mask_rectangle h (by simpa using hn.1) (by simpa using hn.2.1)
      (by simpa using hn.2.2.1) (by simpa using hn.2.2.2))
  · intro a b hab ha hb
    obtain ⟨C, hsC, hc⟩ := hp (maskEquiv a) (by simpa using ha) (maskEquiv b)
      (by simpa using hb) (maskEquiv.injective.ne hab)
    refine ⟨maskEquiv.symm C, by simpa using hsC, (mask_covers _ _ _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using hc

/-- Mask indexing of the weighted ordered cubic. -/
noncomputable def maskProbability (w : SevenCoupon.Pack → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if SevenCoupon.covers a b c then w a * w b * w c else 0

/-- The remaining certificate clause in the mask representation. -/
theorem upper_bound_of_mask_certificate
    (h : ∀ w ∈ stdSimplex ℝ SevenCoupon.Pack,
      SevenCoupon.Admissible (fun a => decide (0 < w a)) →
      0 < w 0 → 0 < w 19 → maskProbability w ≤ 1 / 3) :
    ∀ x ∈ stdSimplex ℝ Triple, probability x ≤ 1 / 3 := by
  apply upper_bound_of_fixed_pair
  intro x hx hp hr hfirst hsecond
  let w : SevenCoupon.Pack → ℝ := fun a => x (maskEquiv a)
  have hw : w ∈ stdSimplex ℝ SevenCoupon.Pack := ⟨fun _ => hx.1 _, (maskEquiv.sum_comp x).trans hx.2⟩
  have ha : SevenCoupon.Admissible (fun a => decide (0 < w a)) := by
    simpa [w] using mask_admissible hp hr
  have h0 : maskEquiv 0 = fixedFirst := by change maskTriple 0 = fixedFirst; decide
  have h19 : maskEquiv 19 = fixedSecond := by change maskTriple 19 = fixedSecond; decide
  have hpw : maskProbability w = probability x := by
    unfold maskProbability probability
    apply Fintype.sum_equiv maskEquiv
    intro a
    apply Fintype.sum_equiv maskEquiv
    intro b
    apply Fintype.sum_equiv maskEquiv
    intro c
    simp only [mask_covers, w]
  rw [← hpw]
  exact h w hw ha (by simpa [w, h0] using hfirst) (by simpa [w, h19] using hsecond)

end ZderzhikovSupport
