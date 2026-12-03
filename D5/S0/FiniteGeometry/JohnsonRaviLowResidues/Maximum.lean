/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Johnson–Ravi Problem 7.1 for 28 through 81 shifts and residue distance two through six. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.OddUpperBounds
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
import Mathlib.FieldTheory.Finiteness

/-! Johnson–Ravi Problem 7.1 for 28 through 81 shifts and residue distance two through six. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven
open scoped BigOperators symmDiff

private theorem residue_cases {t q : ℕ} (hq : q = min (t % 81) (81 - t % 81)) :
    t % 81 = q ∨ t % 81 = 81 - q := by omega

private theorem score_le_card_mul {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    shiftTripleCount A B ≤ A.card * B.card := by
  rw [shiftTripleCount_eq_sum_shiftCount]
  calc
    _ ≤ ∑ _ ∈ A, B.card := sum_le_sum fun a _ => shiftCount_le_card B a
    _ = _ := by simp

private def split (k n : ℕ) (hkn : k ≤ n) :
    Ambient n ≃+ Ambient k × Ambient (n - k) :=
  ((LinearEquiv.funCongrLeft F F (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn)))).trans
    (LinearEquiv.sumPiEquivProdPi F (Fin k) (Fin (n - k)) (fun _ => F))).toAddEquiv

private theorem ambient_card (n : ℕ) : Fintype.card (Ambient n) = 3 ^ n := by
  simp [ZMod.card]

/-- All ordered pairs from R have their difference in the chosen shifts. -/
private theorem score_of_small_fiber (D R : Finset (Ambient 4))
    (hdiff : ∀ x ∈ R, ∀ y ∈ R, y - x ∈ D) :
    shiftTripleCount D R = R.card ^ 2 := by
  have hzero : (∑ a ∈ univ \ D, shiftCount R a) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [shiftCount, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := mem_filter.mp hx
    have h := hdiff x hx'.1 (a + x) hx'.2
    exact (mem_sdiff.mp ha).2 (by simpa using h)
  have h := sum_sdiff (f := shiftCount R) (subset_univ D)
  rw [hzero, zero_add, ← shiftTripleCount_eq_sum_shiftCount,
    ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ] at h
  exact h

/-- Choose a rank-three subspace in the first factor and put R inside it. -/
private theorem small_fiber {s q : ℕ} (hs : 28 ≤ s) (hs' : s ≤ 81) (hq : q ≤ 27) :
    ∃ D R : Finset (Ambient 4), D.card = s ∧ R.card = q ∧ shiftTripleCount D R = q ^ 2 := by
  classical
  let e := split 3 4 (by decide)
  let K := (univ : Finset (Ambient 3)).map (liftProductShift e)
  have hK : K.card = 27 := by simp [K]
  have hmem (x : Ambient 4) : x ∈ K ↔ (e x).2 = 0 := by
    constructor
    · intro hx
      obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      change (e (e.symm (a, 0))).2 = 0
      rw [e.apply_symm_apply]
    · intro hx
      refine mem_map.mpr ⟨(e x).1, mem_univ _, ?_⟩
      change e.symm ((e x).1, 0) = x
      rw [← hx, Prod.eta, e.symm_apply_apply]
  obtain ⟨D, hKD, _, hD⟩ := exists_subsuperset_card_eq
    (subset_univ K) (show K.card ≤ s by omega) (by simpa [ambient_card] using hs')
  obtain ⟨R, hRK, hR⟩ := exists_subset_card_eq (s := K) (n := q) (by omega)
  refine ⟨D, R, hD, hR, ?_⟩
  rw [← hR]
  apply score_of_small_fiber
  intro x hx y hy
  apply hKD
  rw [hmem, map_sub, Prod.snd_sub, (hmem y).mp (hRK hy), (hmem x).mp (hRK hx), sub_zero]

private theorem attainment_small {n s t q : ℕ}
    (hn : 4 ≤ n) (hs : 28 ≤ s) (hs' : s ≤ 81) (ht : t < 3 ^ n)
    (hq : q ≤ 27) (hr : t % 81 = q) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      (∑ a ∈ A, (B.card - shiftCount B a)) = q * (s - q) := by
  classical
  obtain ⟨D, R, hD, hR, hscore⟩ := small_fiber hs hs' hq
  let e := split 4 n hn
  have hcap : 3 ^ n = 81 * Fintype.card (Ambient (n - 4)) := by
    simpa [Fintype.card_prod, ambient_card] using Fintype.card_congr e.toEquiv
  have hroom : t / 81 < Fintype.card (Ambient (n - 4)) := by omega
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq
    (s := (univ : Finset (Ambient (n - 4)))) (n := t / 81) (by simpa using hroom.le)
  have hTlt : T.card < (univ : Finset (Ambient (n - 4))).card := by simpa [hT] using hroom
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hTlt
  let fibers (c : Ambient (n - 4)) : Finset (Ambient 4) :=
    if c ∈ T then univ else if c = z then R else ∅
  let A := D.map (liftProductShift e)
  let B := assembleProductFibers e fibers
  have hA : A.card = s := (card_map _).trans hD
  have h81 : (univ : Finset (Ambient 4)).card = 81 := by simp
  have hB : B.card = t := by
    rw [card_eq_sum_productFibers e B]
    simp only [B, productFiber_assembleProductFibers, fibers]
    rw [sum_full_and_partial_fibers T z hz R card card_empty, hT, hR, h81]
    omega
  have hcount : shiftTripleCount A B = (t / 81) * (s * 81) + q ^ 2 := by
    rw [shiftTripleCount_liftProductShift]
    simp only [B, productFiber_assembleProductFibers, fibers]
    have hempty : shiftTripleCount D ∅ = 0 := by simp [shiftTripleCount]
    have hfull : shiftTripleCount D univ = s * 81 := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      simp [shiftCount, hD]
    rw [sum_full_and_partial_fibers T z hz R (shiftTripleCount D) hempty, hT, hfull, hscore]
  have htotal := Twenty.sum_losses_eq A B
  rw [hcount, show A.card * B.card = s * t by rw [hA, hB]] at htotal
  have hmul : s * q + (t / 81) * (s * 81) = s * t := by
    calc
      _ = s * (q + 81 * (t / 81)) := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [← hr, Nat.mod_add_div]
  have hqmul : q * (s - q) + q ^ 2 = s * q := by
    rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ s by omega), Nat.mul_comm]
  have hle : q ^ 2 ≤ s * q := by omega
  exact ⟨A, B, hA, hB, by omega⟩

private theorem attainment {n s t q : ℕ} (hn : 4 ≤ n) (hs : 28 ≤ s) (hs' : s ≤ 81)
    (ht : t < 3 ^ n) (hq' : q ≤ 27)
    (hq : q = min (t % 81) (81 - t % 81)) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      shiftTripleCount A B = s * t - q * (s - q) := by
  suffices h : ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      (∑ a ∈ A, (B.card - shiftCount B a)) = q * (s - q) by
    obtain ⟨A, B, hA, hB, hloss⟩ := h
    have hscore := Twenty.sum_losses_eq A B
    have hle := score_le_card_mul A B
    rw [hA, hB] at hle
    rw [hloss, hA, hB] at hscore
    exact ⟨A, B, hA, hB, by omega⟩
  rcases residue_cases hq with hr | hr
  · exact attainment_small hn hs hs' ht hq' hr
  · have hcap : 3 ^ n = 81 * 3 ^ (n - 4) := by
      change 3 ^ n = 3 ^ 4 * 3 ^ (n - 4)
      rw [← pow_add, Nat.add_sub_of_le hn]
    have hd := Nat.mod_add_div t 81
    have hcomp : (3 ^ n - t) % 81 = q := by omega
    obtain ⟨A, C, hA, hC, hloss⟩ :=
      attainment_small hn hs hs' (show 3 ^ n - t < 3 ^ n by omega) hq' hcomp
    refine ⟨A, Cᶜ, hA, ?_, ?_⟩
    · rw [card_compl, ambient_card, hC]
      omega
    · simpa only [Twenty.loss_compl_general] using hloss

private theorem endpoint27_add_loss {t q : ℕ}
    (hlo : 2 ≤ q) (hhi : q ≤ 6) (hq : q = min (t % 81) (81 - t % 81)) :
    TwentyFourToTwentySeven.endpoint 27 t + q * (27 - q) = 27 * t := by
  have hmod := Nat.mod_mod_of_dvd t (show 27 ∣ 81 by decide)
  rw [TwentyFourToTwentySeven.endpoint_eq_published _ _ (by decide)]
  rcases residue_cases hq with h | h <;> rw [h] at hmod <;>
    interval_cases q <;> norm_num at hmod ⊢ <;> rw [← hmod] <;> norm_num <;> omega

private theorem loss_at_least_on_27 {n q : ℕ} (B S : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hS : S.card = 27)
    (hlo : 2 ≤ q) (hhi : q ≤ 6) (hq : q = min (B.card % 81) (81 - B.card % 81)) :
    q * (27 - q) ≤ ∑ a ∈ S, (B.card - shiftCount B a) := by
  have hscore := TwentyFourToTwentySeven.upper27 S B hn hB hS
  have hsum := Twenty.sum_losses_eq S B
  rw [hS] at hsum
  have he := endpoint27_add_loss hlo hhi hq
  omega

/-- Any finite subset of `Ambient n` with more than 27 points contains four linearly
independent members, selected as a `Fin 4` subfamily of a basis extracted from it. -/
private theorem exists_four_linearlyIndependent_of_card_gt_27 {n : ℕ} (L : Finset (Ambient n))
    (hL : 27 < L.card) :
    ∃ f : Fin 4 → Ambient n, (∀ i, f i ∈ L) ∧ LinearIndependent F f := by
  classical
  let v : L → Ambient n := fun x => x.1
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F v
  let U : Submodule F (Ambient n) := Submodule.span F (Set.range v)
  have hspanU : Submodule.span F (Set.range (v ∘ a)) = U := hspan
  let _ : Fintype U := Fintype.ofFinite U
  have hcardU : Fintype.card U ≥ L.card := by
    let e : L → U := fun x => ⟨x.1, Submodule.subset_span (Set.mem_range_self x)⟩
    have he : Function.Injective e := by
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : U => z.1) hxy)
    simpa [Fintype.card_coe] using (Fintype.card_le_of_injective e he)
  have hcardpow : Fintype.card U = 3 ^ Module.finrank F U := by
    simpa using (Module.card_eq_pow_finrank (K := F) (V := U))
  have hrank : 4 ≤ Module.finrank F U := by
    by_contra h
    have h' : Module.finrank F U ≤ 3 := by omega
    rw [hcardpow] at hcardU
    interval_cases Module.finrank F U <;> simp at hcardU <;> omega
  let _ : Fintype κ := Fintype.ofInjective a ha
  have hκ : 4 ≤ Fintype.card κ := by
    have hfin : Fintype.card κ = Module.finrank F U := by
      rw [← finrank_span_eq_card hli]
      exact congrArg (fun P : Submodule F (Ambient n) => Module.finrank F P) hspanU
    simpa [hfin] using hrank
  let e : Fin 4 → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE hκ
  have he : Function.Injective e := by
    intro i j hij
    have hc : Fin.castLE hκ i = Fin.castLE hκ j :=
      (Fintype.equivFin κ).symm.injective hij
    apply Fin.ext
    simpa using congrArg Fin.val hc
  let f : Fin 4 → Ambient n := v ∘ a ∘ e
  refine ⟨f, ?_, ?_⟩
  · intro i
    exact (a (e i)).property
  · exact hli.comp e he

/-- Pure one-sided rounding to a set periodic under a sufficiently large subgroup
bounds the total directional loss, using only the squared size of the error set. -/
private theorem loss_add_sq_ge_of_pure_rounding {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B C : Finset G) (H : AddSubgroup G) (q : ℕ)
    (hsize : 2 * q ≤ Nat.card H)
    (hperiod : ∀ h ∈ H, ∀ x, h + x ∈ C ↔ x ∈ C)
    (hpure : (C ⊆ B ∧ (B \ C).card = q) ∨ (B ⊆ C ∧ (C \ B).card = q)) :
    q * A.card ≤ (∑ a ∈ A, (B.card - shiftCount B a)) + q ^ 2 := by
  classical
  let L := A.filter fun a => B.card - shiftCount B a < q
  have hsplit (hcard : (B ∆ C).card = q) (a : G) (ha : a ∈ L) :
      B.card - shiftCount B a =
        ((B \ C).card - shiftCount (B \ C) a) +
          ((C \ B).card - shiftCount (C \ B) a) := by
    have hlow := (mem_filter.mp ha).2
    have hsmall : B.card - shiftCount B a + (B ∆ C).card < Nat.card H := by
      rw [hcard]
      omega
    have hzero := TwentyFourToTwentySeven.Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt
      H B C a hperiod hsmall
    exact TwentyFourToTwentySeven.Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a
      ((TwentyFourToTwentySeven.Rounding.loss_eq_zero_iff_stabilizes C a).mp hzero)
  have hE : ∃ E : Finset G, E.card = q ∧
      ∀ a ∈ L, B.card - shiftCount B a = q - shiftCount E a := by
    rcases hpure with ⟨hsub, hq⟩ | ⟨hsub, hq⟩
    · have hz : C \ B = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
      have hcard : (B ∆ C).card = q := by simp [Finset.symmDiff_def, hz, hq]
      refine ⟨B \ C, hq, fun a ha => ?_⟩
      simpa [hz, hq, shiftCount] using hsplit hcard a ha
    · have hz : B \ C = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
      have hcard : (B ∆ C).card = q := by simp [Finset.symmDiff_def, hz, hq]
      refine ⟨C \ B, hq, fun a ha => ?_⟩
      simpa [hz, hq, shiftCount] using hsplit hcard a ha
  obtain ⟨E, hcardE, hmatch⟩ := hE
  have hsumLow : (∑ a ∈ L, shiftCount E a) ≤ q ^ 2 := by
    calc
      _ ≤ ∑ a ∈ univ, shiftCount E a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => Nat.zero_le _
      _ = _ := by rw [← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ, hcardE]
  have hpoint (a : G) (ha : a ∈ A) :
      q ≤ (B.card - shiftCount B a) +
        (if B.card - shiftCount B a < q then shiftCount E a else 0) := by
    split_ifs with h
    · have he := hmatch a (mem_filter.mpr ⟨ha, h⟩)
      have hle := shiftCount_le_card E a
      rw [hcardE] at hle
      omega
    · omega
  calc
    q * A.card = ∑ _ ∈ A, q := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ A, ((B.card - shiftCount B a) +
        (if B.card - shiftCount B a < q then shiftCount E a else 0)) :=
      sum_le_sum hpoint
    _ = (∑ a ∈ A, (B.card - shiftCount B a)) + ∑ a ∈ L, shiftCount E a := by
      rw [sum_add_distrib, sum_filter]
    _ ≤ _ := Nat.add_le_add_left hsumLow _

private theorem majorityRound_periodic {n : ℕ} (H : Submodule F (Ambient n))
    (B : Finset (Ambient n)) (h : Ambient n) (hh : h ∈ H) (x : Ambient n) :
    h + x ∈ majorityRound H B ↔ x ∈ majorityRound H B := by
  classical
  have hcoset (y : Ambient n) : y - (h + x) ∈ H ↔ y - x ∈ H := by
    rw [add_comm h x, sub_add_eq_sub_sub]
    constructor
    · intro hy
      simpa only [sub_add_cancel] using H.add_mem hy hh
    · exact fun hy => H.sub_mem hy hh
  simp only [majorityRound, mem_filter, mem_univ, true_and]
  rw [show (B.filter fun y => y - (h + x) ∈ H) = (B.filter fun y => y - x ∈ H) from
    filter_congr fun y _ => hcoset y]

private theorem lowLoss_card_le {n q : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hlo : 2 ≤ q) (hhi : q ≤ 5)
    (hq : q = min (B.card % 81) (81 - B.card % 81)) :
    (A.filter fun a => B.card - shiftCount B a < q).card ≤ 27 := by
  by_contra! hlarge
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show 27 ≤ _ from hlarge.le)
  have hsmall : (∑ a ∈ S, (B.card - shiftCount B a)) ≤ 27 * (q - 1) := by
    calc
      _ ≤ ∑ _ ∈ S, (q - 1) := sum_le_sum fun a ha =>
        Nat.le_sub_one_of_lt (mem_filter.mp (hS ha)).2
      _ = _ := by simp [hcard]
  have hlargeLoss := loss_at_least_on_27 B S hn hB hcard hlo (by omega) hq
  have hstrict : 27 * (q - 1) < q * (27 - q) := by interval_cases q <;> decide
  exact (not_le_of_gt hstrict) (hlargeLoss.trans hsmall)

private theorem six_loss_of_many_low {n : ℕ} (A B : Finset (Ambient n))
    (hr : B.card % 81 = 6 ∨ B.card % 81 = 75)
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < 6).card) :
    6 * (A.card - 6) ≤ ∑ a ∈ A, (B.card - shiftCount B a) := by
  classical
  obtain ⟨f, hfL, hf⟩ := exists_four_linearlyIndependent_of_card_gt_27 _ hlarge
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 20 := by
    calc
      _ ≤ ∑ _ : Fin 4, 5 :=
        sum_le_sum fun i _ => Nat.le_of_lt_succ (mem_filter.mp (hfL i)).2
      _ = 20 := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  obtain ⟨hH, _, hround⟩ := rankFour_majority_rounding B f hf hbudget hr
  have hpure : (C ⊆ B ∧ (B \ C).card = 6) ∨ (B ⊆ C ∧ (C \ B).card = 6) := by
    rcases hround with ⟨_, hdelete, hzero⟩ | ⟨_, hzero, hinsert⟩
    · exact Or.inl ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero), hdelete⟩
    · exact Or.inr ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero), hinsert⟩
  have h := loss_add_sq_ge_of_pure_rounding A B C H.toAddSubgroup 6
    (by change 2 * 6 ≤ Nat.card H; rw [hH]; decide) (majorityRound_periodic H B) hpure
  omega

private theorem upper {n q : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hA : 28 ≤ A.card)
    (hlo : 2 ≤ q) (hhi : q ≤ 6) (hq : q = min (B.card % 81) (81 - B.card % 81)) :
    shiftTripleCount A B ≤ A.card * B.card - q * (A.card - q) := by
  let loss (a : Ambient n) := B.card - shiftCount B a
  let L := A.filter fun a => loss a < q
  have htotal : q * (A.card - q) ≤ ∑ a ∈ A, loss a := by
    by_cases hL : L.card ≤ 27
    · obtain ⟨S, hLS, hSA, hS⟩ :=
        exists_subsuperset_card_eq (filter_subset _ _) hL (show 27 ≤ A.card by omega)
      have hcore := loss_at_least_on_27 B S hn hB hS hlo hhi hq
      have hrest : (A.card - 27) * q ≤ ∑ a ∈ A \ S, loss a := by
        calc
          _ = ∑ _ ∈ A \ S, q := by simp [card_sdiff_of_subset hSA, hS]
          _ ≤ _ := sum_le_sum fun a ha => by
            apply Nat.le_of_not_gt
            intro h
            exact (mem_sdiff.mp ha).2 (hLS (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩))
      have hdecomp : A.card - q = (A.card - 27) + (27 - q) := by omega
      rw [hdecomp, Nat.mul_add, Nat.mul_comm q (A.card - 27), ← sum_sdiff (f := loss) hSA]
      exact Nat.add_le_add hrest hcore
    · have h6 : q = 6 := by
        by_contra hne
        exact hL (lowLoss_card_le A B hn hB hlo (by omega) hq)
      dsimp only [L, loss] at hL
      rw [h6] at hL ⊢
      exact six_loss_of_many_low A B (by omega) (Nat.lt_of_not_ge hL)
  have hscore := Twenty.sum_losses_eq A B
  have hle := score_le_card_mul A B
  change q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a) at htotal
  omega

/-- The greatest count of ordered triples satisfying the additive relation
for residue distances two through six. -/
theorem greatest_ordered_triple_count {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1))
    (ht0 : 0 < t) (ht : t < 3 ^ n)
    (hlo : 2 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 6) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81))) := by
  have hn : 4 ≤ n := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show n - 1 ≤ 3 by omega)
    omega
  constructor
  · exact attainment hn hs hs' ht (by omega) rfl
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    subst s
    subst t
    exact upper A B hn ht hs hlo hhi rfl

private theorem lt_grid_div_three {n s : ℕ} (hsmall : s < 3 ^ n / 3) :
    s < 3 ^ (n - 1) := by
  cases n with
  | zero => simp at hsmall
  | succ n => simpa [pow_succ] using hsmall

private theorem publishedInteger_eq_cast {s t r q : ℕ} (hs : 28 ≤ s)
    (hmod : t % 81 = r) (hq : q = min r (81 - r)) (hlo : 2 ≤ q) (hhi : q ≤ 6) :
    (s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
      (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)) =
        ((s * t - q * (s - q) : ℕ) : ℤ) := by
  have ht : q ≤ t := by have := Nat.mod_le t 81; omega
  have hbound : q * (s - q) ≤ s * t := by
    calc
      _ ≤ q * s := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ t * s := Nat.mul_le_mul_right _ ht
      _ = _ := Nat.mul_comm _ _
  rw [Nat.cast_sub hbound, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show q ≤ s by omega)]
  have hr := residue_cases (t := t) (q := q) (by rwa [hmod])
  rw [hmod] at hr
  rcases hr with hr | hr <;> rw [hr] <;> interval_cases q <;> norm_num <;> ring

/-- Problem 7.1 on the 81-point slice with signed arithmetic and its Euclidean remainder. -/
theorem problem_7_1 {n s t m r : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ n / 3)
    (ht0 : 0 < t) (ht : t < 3 ^ n)
    (htr : t = m * 81 + r) (hr81 : r < 81)
    (hlo : 2 ≤ min r (81 - r)) (hhi : min r (81 - r) ≤ 6) :
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  have hmod : t % 81 = r := by omega
  have hmax := greatest_ordered_triple_count hs hs' (lt_grid_div_three hsmall) ht0 ht
    (by rwa [hmod]) (by rwa [hmod])
  rw [hmod] at hmax
  rw [publishedInteger_eq_cast hs hmod rfl hlo hhi]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
