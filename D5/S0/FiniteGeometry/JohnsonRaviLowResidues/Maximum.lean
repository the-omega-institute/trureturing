/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/Maximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Johnson–Ravi Problem 7.1 for 28 to 81 shifts and residue distances 2 to 19. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.OddUpperBounds
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen
import D5.S0.FiniteGeometry.JohnsonRaviTransverseCubeFibers
import Mathlib.FieldTheory.Finiteness

/-! Johnson–Ravi Problem 7.1 for 28 through 81 shifts and residue distances two through nineteen. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven
open scoped BigOperators symmDiff

private theorem residue_cases {t q : ℕ} (hq : q = min (t % 81) (81 - t % 81)) :
    t % 81 = q ∨ t % 81 = 81 - q := by omega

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
    have hle := score_le_mul_card A B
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

private theorem endpoint27_add_residue_loss (t : ℕ) :
    TwentyFourToTwentySeven.endpoint 27 t + (t % 27) * (27 - t % 27) = 27 * t := by
  have hr : t % 27 ≤ 27 := (Nat.mod_lt _ (by decide)).le
  have hrem : (t % 27) ^ 2 + (t % 27) * (27 - t % 27) = 27 * (t % 27) := by
    rw [Nat.mul_sub, pow_two]
    have hle := Nat.mul_le_mul_left (t % 27) hr
    rw [Nat.mul_comm (t % 27) 27] at hle ⊢
    omega
  rw [TwentyFourToTwentySeven.endpoint_eq_published _ _ (by decide)]
  simp only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
  rw [add_assoc, hrem, ← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le _ _)]

private theorem endpoint27_add_loss_of_le_twentyseven {t q : ℕ}
    (hhi : q ≤ 27) (hq : q = min (t % 81) (81 - t % 81)) :
    TwentyFourToTwentySeven.endpoint 27 t + q * (27 - q) = 27 * t := by
  have h : ∀ r : Fin 81, let d := min r.val (81 - r.val)
      d ≤ 27 → d * (27 - d) = (r.val % 27) * (27 - r.val % 27) := by
    decide +kernel
  let r : Fin 81 := ⟨t % 81, Nat.mod_lt _ (by decide)⟩
  have h' := h r (by simpa only [r, ← hq] using hhi)
  change _ = ((t % 81) % 27) * (27 - (t % 81) % 27) at h'
  rw [Nat.mod_mod_of_dvd t (show 27 ∣ 81 by decide), ← hq] at h'
  rw [h', endpoint27_add_residue_loss]

private theorem endpoint27_add_loss_of_le_fifteen {t q : ℕ}
    (hhi : q ≤ 15) (hq : q = min (t % 81) (81 - t % 81)) :
    TwentyFourToTwentySeven.endpoint 27 t + q * (27 - q) = 27 * t :=
  endpoint27_add_loss_of_le_twentyseven (by omega) hq

private theorem endpoint27_add_loss {t q : ℕ}
    (hhi : q ≤ 6) (hq : q = min (t % 81) (81 - t % 81)) :
    TwentyFourToTwentySeven.endpoint 27 t + q * (27 - q) = 27 * t :=
  endpoint27_add_loss_of_le_fifteen (by omega) hq

private theorem loss_at_least_on_27_of_endpoint {n q : ℕ} (B S : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hS : S.card = 27)
    (he : TwentyFourToTwentySeven.endpoint 27 B.card + q * (27 - q) = 27 * B.card) :
    q * (27 - q) ≤ ∑ a ∈ S, (B.card - shiftCount B a) := by
  have hscore := TwentyFourToTwentySeven.upper27 S B hn hB hS
  have hsum := Twenty.sum_losses_eq S B
  rw [hS] at hsum
  omega

private theorem loss_at_least_on_27 {n q : ℕ} (B S : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hS : S.card = 27)
    (hhi : q ≤ 6) (hq : q = min (B.card % 81) (81 - B.card % 81)) :
    q * (27 - q) ≤ ∑ a ∈ S, (B.card - shiftCount B a) :=
  loss_at_least_on_27_of_endpoint B S hn hB hS (endpoint27_add_loss hhi hq)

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

private theorem sum_shiftCount_le_card_sq {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] (L E : Finset G) :
    (∑ a ∈ L, shiftCount E a) ≤ E.card ^ 2 := by
  let := Fintype.ofFinite G
  calc
    _ ≤ ∑ a ∈ univ, shiftCount E a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => Nat.zero_le _
    _ = _ := by rw [← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ]

/-- Low-loss shifts stabilize the rounded set. A bound on the sum of both edit
overlaps gives a bound on the loss over all selected shifts. -/
private theorem loss_add_sq_ge_of_edit_overlaps {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] (A B C : Finset G) (H : AddSubgroup G) (q w : ℕ)
    (hperiod : ∀ h ∈ H, ∀ x, h + x ∈ C ↔ x ∈ C)
    (hsize : (q - 1) + (B ∆ C).card < Nat.card H)
    (hweight : (B \ C).card + (C \ B).card = q + w)
    (hoverlap : (∑ a ∈ A.filter (fun a => B.card - shiftCount B a < q),
        (shiftCount (B \ C) a + shiftCount (C \ B) a)) ≤
      q ^ 2 + (A.filter fun a => B.card - shiftCount B a < q).card * w) :
    q * A.card ≤ (∑ a ∈ A, (B.card - shiftCount B a)) + q ^ 2 := by
  classical
  let := Fintype.ofFinite G
  let loss (a : G) := B.card - shiftCount B a
  let L := A.filter fun a => loss a < q
  let X := B \ C
  let Y := C \ B
  let overlap (a : G) := shiftCount X a + shiftCount Y a
  have hpoint (a : G) :
      q + (if loss a < q then w else 0) ≤
        loss a + (if loss a < q then overlap a else 0) := by
    split_ifs with hlow
    · have hsmall : loss a + (B ∆ C).card < Nat.card H := by omega
      have hzero := Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt H B C a hperiod hsmall
      have hsplit := Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a
        ((Rounding.loss_eq_zero_iff_stabilizes C a).mp hzero)
      have hX := shiftCount_le_card X a
      have hY := shiftCount_le_card Y a
      change loss a = (X.card - shiftCount X a) + (Y.card - shiftCount Y a) at hsplit
      change X.card + Y.card = q + w at hweight
      dsimp only [overlap]
      omega
    · omega
  have hsum := sum_le_sum (s := A) fun a _ => hpoint a
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at hsum
  change (∑ _ ∈ A, q) + (∑ _ ∈ L, w) ≤ (∑ a ∈ A, loss a) + ∑ a ∈ L, overlap a at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  change (∑ a ∈ L, overlap a) ≤ q ^ 2 + L.card * w at hoverlap
  rw [Nat.mul_comm A.card q] at hsum
  change q * A.card ≤ (∑ a ∈ A, loss a) + q ^ 2
  omega

private theorem loss_add_sq_ge_of_rounding {G : Type*} [AddCommGroup G] [Finite G]
    [DecidableEq G] (A B C : Finset G) (H : AddSubgroup G) (q w : ℕ)
    (hperiod : ∀ h ∈ H, ∀ x, h + x ∈ C ↔ x ∈ C)
    (hsize : (q - 1) + (B ∆ C).card < Nat.card H)
    (hweight : (B \ C).card + (C \ B).card = q + w)
    (hsq : (B \ C).card ^ 2 + (C \ B).card ^ 2 ≤
      q ^ 2 + (A.filter fun a => B.card - shiftCount B a < q).card * w) :
    q * A.card ≤ (∑ a ∈ A, (B.card - shiftCount B a)) + q ^ 2 := by
  apply loss_add_sq_ge_of_edit_overlaps A B C H q w hperiod hsize hweight
  rw [sum_add_distrib]
  exact (Nat.add_le_add (sum_shiftCount_le_card_sq _ _) (sum_shiftCount_le_card_sq _ _)).trans hsq

private theorem loss_add_sq_ge_of_pure_rounding {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B C : Finset G) (H : AddSubgroup G) (q : ℕ)
    (hsize : 2 * q ≤ Nat.card H)
    (hperiod : ∀ h ∈ H, ∀ x, h + x ∈ C ↔ x ∈ C)
    (hpure : (C ⊆ B ∧ (B \ C).card = q) ∨ (B ⊆ C ∧ (C \ B).card = q)) :
    q * A.card ≤ (∑ a ∈ A, (B.card - shiftCount B a)) + q ^ 2 := by
  by_cases hq : q = 0
  · simp [hq]
  apply loss_add_sq_ge_of_rounding A B C H q 0 hperiod
  · have herr : (B ∆ C).card = q := by
      rcases hpure with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
      · simp [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr hsub, hc]
      · simp [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr hsub, hc]
    omega
  · rcases hpure with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
    · simp [sdiff_eq_empty_iff_subset.mpr hsub, hc]
    · simp [sdiff_eq_empty_iff_subset.mpr hsub, hc]
  · rcases hpure with ⟨hsub, hc⟩ | ⟨hsub, hc⟩
    · simp [sdiff_eq_empty_iff_subset.mpr hsub, hc]
    · simp [sdiff_eq_empty_iff_subset.mpr hsub, hc]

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
  have hlargeLoss := loss_at_least_on_27 B S hn hB hcard (by omega) hq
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
    (by change 2 * 6 ≤ Nat.card H; rw [hH]; decide) (majority_stable H B) hpure
  omega

private theorem mixed_loss_of_many_low {n q : ℕ} (A B : Finset (Ambient n))
    (hlo : 7 ≤ q) (hhi : q ≤ 15) (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < q).card) :
    q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a) := by
  classical
  let L := A.filter fun a => B.card - shiftCount B a < q
  change 27 < L.card at hlarge
  obtain ⟨f, hfL, hf⟩ := exists_four_linearlyIndependent_of_card_gt_27 L hlarge
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) := by
    calc
      _ ≤ ∑ _ : Fin 4, (q - 1) :=
        sum_le_sum fun i _ => Nat.le_sub_one_of_lt (mem_filter.mp (hfL i)).2
      _ = _ := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  obtain ⟨hH, hdiv, hround⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  change Nat.card H = 81 at hH
  change 81 ∣ C.card at hdiv
  have herr : (B ∆ C).card ≤ 4 * (q - 1) := hround.trans hbudget
  have hsize : (q - 1) + (B ∆ C).card < Nat.card H.toAddSubgroup := by
    change _ < Nat.card H
    omega
  let x := (B \ C).card
  let y := (C \ B).card
  have hdisj : Disjoint (B \ C) (C \ B) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hedits : x + y ≤ 4 * (q - 1) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint hdisj] at herr
    exact herr
  have hX : x + (B ∩ C).card = B.card := card_sdiff_add_card_inter B C
  have hY : y + (B ∩ C).card = C.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter C B
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  have hdiff : x = y + q ∨ y = x + q := by
    rcases residue_cases hq with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcap : max x y ≤ 28 := by
    by_cases h : q ≤ 12
    · omega
    · refine (rankFour_majority_rounding_edit_cap B f hf (by omega) hhi hq hbudget).trans ?_
      split
      · decide
      · split <;> decide
  have hweight : x + y = q + 2 * min x y := by omega
  have hsq : x ^ 2 + y ^ 2 ≤ q ^ 2 + L.card * (2 * min x y) := by
    rcases hdiff with hx | hy
    · rw [min_eq_right (show y ≤ x by omega)]
      have hl : x ≤ L.card := by omega
      calc
        x ^ 2 + y ^ 2 = q ^ 2 + x * (2 * y) := by rw [hx]; ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
    · rw [min_eq_left (show x ≤ y by omega)]
      have hl : y ≤ L.card := by omega
      calc
        x ^ 2 + y ^ 2 = q ^ 2 + y * (2 * x) := by rw [hy]; ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
  have h := loss_add_sq_ge_of_rounding A B C H.toAddSubgroup q (2 * min x y)
    (majority_stable H B) hsize hweight hsq
  rw [pow_two] at h
  rw [Nat.mul_sub]
  omega

private def editOverlapCap (l z : ℕ) : ℕ :=
  min (z ^ 2) (l * z - (z % 27) * (27 - z % 27))

private theorem edit_overlap_le {n : ℕ} (L E : Finset (Ambient n)) (hn : 4 ≤ n)
    (hL : 27 ≤ L.card) (hE : E.card < 3 ^ n) :
    (∑ a ∈ L, shiftCount E a) ≤ editOverlapCap L.card E.card := by
  unfold editOverlapCap
  refine le_min (sum_shiftCount_le_card_sq L E) ?_
  obtain ⟨S, hSL, hS⟩ := exists_subset_card_eq hL
  have hcore := upper27 S E hn hE hS
  rw [shiftTripleCount_eq_sum_shiftCount] at hcore
  have hrest : (∑ a ∈ L \ S, shiftCount E a) ≤ (L.card - 27) * E.card := by
    calc
      _ ≤ ∑ _ ∈ L \ S, E.card := sum_le_sum fun a _ => shiftCount_le_card E a
      _ = _ := by simp [card_sdiff_of_subset hSL, hS]
  have htotal := Nat.add_le_add hrest hcore
  rw [sum_sdiff hSL] at htotal
  have he := endpoint27_add_residue_loss E.card
  rw [Nat.sub_mul] at htotal
  have hmul := Nat.mul_le_mul_right E.card hL
  omega

private theorem editOverlapCap_add_le {q y l : ℕ} (hlo : 16 ≤ q) (hhi : q ≤ 17)
    (hy : if q = 16 then y ≤ 14 else y ≤ 16 ∨ y = 18) (hl : 28 ≤ l) :
    editOverlapCap l (y + q) + editOverlapCap l y ≤ q ^ 2 + l * (2 * y) := by
  by_cases hlarge : y + q ≤ l
  · calc
      _ ≤ (y + q) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = q ^ 2 + (y + q) * (2 * y) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hlarge) _
  · have h : ∀ (i : Fin 2) (j : Fin 19) (k : Fin 7),
        let q := i.val + 16
        let l := k.val + 28
        (if q = 16 then j.val ≤ 14 else j.val ≤ 16 ∨ j.val = 18) →
        editOverlapCap l (j.val + q) + editOverlapCap l j.val ≤ q ^ 2 + l * (2 * j.val) := by
      decide +kernel
    let i : Fin 2 := ⟨q - 16, by omega⟩
    let k : Fin 7 := ⟨l - 28, by split at hy <;> omega⟩
    have hi : i.val + 16 = q := by dsimp [i]; omega
    have hk : k.val + 28 = l := by dsimp [k]; omega
    have h' := h i ⟨y, by split at hy <;> omega⟩ k
    dsimp only at h'
    rw [hi, hk] at h'
    exact h' hy

private theorem mixed_loss_of_many_low_sixteen_to_seventeen {n q : ℕ}
    (A B : Finset (Ambient n)) (hn : 4 ≤ n) (hlo : 16 ≤ q) (hhi : q ≤ 17)
    (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < q).card) :
    q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a) := by
  let L := A.filter fun a => B.card - shiftCount B a < q
  change 27 < L.card at hlarge
  obtain ⟨f, hfL, hf⟩ := exists_four_linearlyIndependent_of_card_gt_27 L hlarge
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) := by
    calc
      _ ≤ ∑ _ : Fin 4, (q - 1) :=
        sum_le_sum fun i _ => Nat.le_sub_one_of_lt (mem_filter.mp (hfL i)).2
      _ = _ := by simp
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  obtain ⟨hH, _, hround⟩ := rankFour_majority_rounding_le_basis_loss B f hf
  have herr : (B ∆ C).card ≤ 4 * (q - 1) := hround.trans hbudget
  have hsize : (q - 1) + (B ∆ C).card < Nat.card H.toAddSubgroup := by
    change _ < Nat.card H
    change Nat.card H = 81 at hH
    omega
  let X := B \ C
  let Y := C \ B
  let x := max X.card Y.card
  let y := min X.card Y.card
  obtain ⟨hxy, hy, horientation⟩ :=
    rankFour_majority_rounding_sixteen_to_seventeen B f hf hlo hhi hq hbudget
  change x = y + q at hxy
  change (if q = 16 then y ≤ 14 else y ≤ 16 ∨ y = 18) at hy
  change (_ ∧ X.card = Y.card + q) ∨ (_ ∧ Y.card = X.card + q) at horientation
  have hx : x ≤ 35 := by split at hy <;> omega
  have hweight : X.card + Y.card = q + 2 * y := by dsimp [x, y] at hxy ⊢; omega
  have hloss := loss_add_sq_ge_of_edit_overlaps A B C H.toAddSubgroup q (2 * y)
    (majority_stable H B) hsize hweight ?_
  · rw [pow_two] at hloss
    rw [Nat.mul_sub]
    omega
  · change (∑ a ∈ L, (shiftCount X a + shiftCount Y a)) ≤ _
    rw [sum_add_distrib]
    have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    have hX : X.card < 3 ^ n := (le_max_left _ _).trans_lt (by omega : x < 3 ^ n)
    have hY : Y.card < 3 ^ n := (le_max_right _ _).trans_lt (by omega : x < 3 ^ n)
    refine (Nat.add_le_add (edit_overlap_le L X hn hlarge.le hX)
      (edit_overlap_le L Y hn hlarge.le hY)).trans ?_
    change _ ≤ q ^ 2 + L.card * (2 * y)
    have hcap := editOverlapCap_add_le hlo hhi hy hlarge
    rw [← hxy] at hcap
    rcases horientation with ⟨_, hdelete⟩ | ⟨_, hinsert⟩
    · have h : Y.card ≤ X.card := by omega
      simpa only [x, y, max_eq_left h, min_eq_right h] using hcap
    · have h : X.card ≤ Y.card := by omega
      simpa only [x, y, max_eq_right h, min_eq_left h, add_comm] using hcap

private theorem ordinary_overlap_cap {q y l : ℕ} (hlo : 18 ≤ q) (hhi : q ≤ 19)
    (he : q + 2 * y ≤ 72) (hl : 28 ≤ l) :
    editOverlapCap l (y + q) + editOverlapCap l y ≤ q ^ 2 + l * (2 * y) := by
  by_cases hx : y + q ≤ l
  · calc
      _ ≤ (y + q) ^ 2 + y ^ 2 := Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = q ^ 2 + (y + q) * (2 * y) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _
  · have h : ∀ (i : Fin 2) (j : Fin 28) (k : Fin 18),
        let q := i.val + 18
        let l := k.val + 28
        q + 2 * j.val ≤ 72 →
        editOverlapCap l (j.val + q) + editOverlapCap l j.val ≤ q ^ 2 + l * (2 * j.val) := by
      decide +kernel
    have h' := h ⟨q - 18, by omega⟩ ⟨y, by omega⟩ ⟨l - 28, by omega⟩
    dsimp only at h'
    rw [show q - 18 + 18 = q by omega, show l - 28 + 28 = l by omega] at h'
    exact h' he

private theorem loss_of_many_low_eighteen_to_nineteen {n q : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hlo : 18 ≤ q) (hhi : q ≤ 19)
    (hq : q = min (B.card % 81) (81 - B.card % 81))
    (hlarge : 27 < (A.filter fun a => B.card - shiftCount B a < q).card) :
    q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a) := by
  let L := A.filter fun a => B.card - shiftCount B a < q
  change 27 < L.card at hlarge
  obtain ⟨f, hfL, hf⟩ := exists_four_linearlyIndependent_of_card_gt_27 L hlarge
  have hbudget : (∑ i, (B.card - shiftCount B (f i))) ≤ 4 * (q - 1) := by
    calc
      _ ≤ ∑ _ : Fin 4, (q - 1) :=
        sum_le_sum fun i _ => Nat.le_sub_one_of_lt (mem_filter.mp (hfL i)).2
      _ = _ := by simp
  let C := majorityRound (Submodule.span F (Set.range f)) B
  let X := B \ C
  let Y := C \ B
  obtain ⟨_, hdecomp, he, hdifference⟩ := rankFour_low_shift_loss L B f hf hlo hhi hq
    (fun _ ha => (mem_filter.mp ha).2) hbudget
  have hlow : q * (L.card - q) ≤ ∑ a ∈ L, (B.card - shiftCount B a) := by
    rcases hdifference with hxy | hwrapped
    · change max X.card Y.card = min X.card Y.card + q at hxy
      change X.card + Y.card ≤ _ at he
      have hpow : 81 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
      have hX := edit_overlap_le L X hn hlarge.le (by omega)
      have hY := edit_overlap_le L Y hn hlarge.le (by omega)
      let y := min X.card Y.card
      have hy : X.card + Y.card = q + 2 * y := by dsimp [y]; omega
      have hcap := ordinary_overlap_cap (l := L.card) hlo hhi (show q + 2 * y ≤ 72 by omega)
        hlarge
      have hover : editOverlapCap L.card X.card + editOverlapCap L.card Y.card ≤
          q ^ 2 + L.card * (2 * y) := by
        change _ ≤ q ^ 2 + L.card * (2 * min X.card Y.card)
        rcases le_total Y.card X.card with h | h
        · rw [max_eq_left h, min_eq_right h] at hxy
          simpa only [y, min_eq_right h, ← hxy] using hcap
        · rw [max_eq_right h, min_eq_left h] at hxy
          simpa only [y, min_eq_left h, ← hxy, add_comm (editOverlapCap L.card X.card)]
            using hcap
      have hsumX := Twenty.sum_losses_eq L X
      have hsumY := Twenty.sum_losses_eq L Y
      rw [shiftTripleCount_eq_sum_shiftCount] at hsumX hsumY
      have hsum : L.card * X.card + L.card * Y.card = L.card * q + L.card * (2 * y) := by
        rw [← Nat.mul_add, hy, Nat.mul_add]
      have hqsum : q * (L.card - q) + q ^ 2 = L.card * q := by
        rw [pow_two, ← Nat.mul_add, Nat.sub_add_cancel (show q ≤ L.card by omega), Nat.mul_comm]
      change _ = (∑ a ∈ L, (X.card - shiftCount X a)) +
        (∑ a ∈ L, (Y.card - shiftCount Y a)) at hdecomp
      omega
    · change _ = (∑ a ∈ L, (X.card - shiftCount X a)) +
        (∑ a ∈ L, (Y.card - shiftCount Y a)) at hdecomp
      by_cases hXY : Y.card ≤ X.card
      · have hstrict := (hwrapped.2.2.2 hlarge X (Or.inl rfl) (max_eq_left hXY).symm).2.2
        change _ < ∑ a ∈ L, (X.card - shiftCount X a) at hstrict
        omega
      · have hYX : X.card ≤ Y.card := by omega
        have hstrict := (hwrapped.2.2.2 hlarge Y (Or.inr rfl) (max_eq_right hYX).symm).2.2
        change _ < ∑ a ∈ L, (Y.card - shiftCount Y a) at hstrict
        omega
  have hLA : L ⊆ A := filter_subset _ _
  have hrest : (A.card - L.card) * q ≤ ∑ a ∈ A \ L, (B.card - shiftCount B a) := by
    calc
      _ = ∑ _ ∈ A \ L, q := by simp [card_sdiff_of_subset hLA]
      _ ≤ _ := sum_le_sum fun a ha => by
        by_contra! h
        exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  have hcards := card_le_card hLA
  have hadd : A.card - q = (A.card - L.card) + (L.card - q) := by omega
  rw [hadd, Nat.mul_add, Nat.mul_comm q (A.card - L.card), ← sum_sdiff hLA]
  exact Nat.add_le_add hrest hlow

private theorem upper_of_many_low_of_card {n q : ℕ} (A B : Finset (Ambient n))
    (hA : 27 ≤ A.card) (hhi : q ≤ 27)
    (hcore : ∀ S : Finset (Ambient n), S.card = 27 →
      q * (27 - q) ≤ ∑ a ∈ S, (B.card - shiftCount B a))
    (hmany : 27 < (A.filter fun a => B.card - shiftCount B a < q).card →
      q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a)) :
    shiftTripleCount A B ≤ A.card * B.card - q * (A.card - q) := by
  let loss (a : Ambient n) := B.card - shiftCount B a
  let L := A.filter fun a => loss a < q
  have htotal : q * (A.card - q) ≤ ∑ a ∈ A, loss a := by
    by_cases hL : L.card ≤ 27
    · obtain ⟨S, hLS, hSA, hS⟩ :=
        exists_subsuperset_card_eq (filter_subset _ _) hL (show 27 ≤ A.card by omega)
      have hrest : (A.card - 27) * q ≤ ∑ a ∈ A \ S, loss a := by
        calc
          _ = ∑ _ ∈ A \ S, q := by simp [card_sdiff_of_subset hSA, hS]
          _ ≤ _ := sum_le_sum fun a ha => by
            apply Nat.le_of_not_gt
            intro h
            exact (mem_sdiff.mp ha).2 (hLS (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩))
      have hdecomp : A.card - q = (A.card - 27) + (27 - q) := by omega
      rw [hdecomp, Nat.mul_add, Nat.mul_comm q (A.card - 27), ← sum_sdiff (f := loss) hSA]
      exact Nat.add_le_add hrest (hcore S hS)
    · exact hmany (Nat.lt_of_not_ge hL)
  have hscore := Twenty.sum_losses_eq A B
  have hle := score_le_mul_card A B
  change q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a) at htotal
  omega

private theorem upper_of_many_low {n q : ℕ} (A B : Finset (Ambient n))
    (hA : 28 ≤ A.card) (hhi : q ≤ 27)
    (hcore : ∀ S : Finset (Ambient n), S.card = 27 →
      q * (27 - q) ≤ ∑ a ∈ S, (B.card - shiftCount B a))
    (hmany : 27 < (A.filter fun a => B.card - shiftCount B a < q).card →
      q * (A.card - q) ≤ ∑ a ∈ A, (B.card - shiftCount B a)) :
    shiftTripleCount A B ≤ A.card * B.card - q * (A.card - q) :=
  upper_of_many_low_of_card A B (by omega) hhi hcore hmany

private theorem upper {n q : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hA : 28 ≤ A.card)
    (hlo : 2 ≤ q) (hhi : q ≤ 6) (hq : q = min (B.card % 81) (81 - B.card % 81)) :
    shiftTripleCount A B ≤ A.card * B.card - q * (A.card - q) := by
  apply upper_of_many_low A B hA (by omega)
    (fun S hS => loss_at_least_on_27 B S hn hB hS hhi hq)
  intro hlarge
  have h6 : q = 6 := by
    by_contra hne
    exact (not_lt_of_ge (lowLoss_card_le A B hn hB hlo (by omega) hq)) hlarge
  rw [h6] at hlarge ⊢
  exact six_loss_of_many_low A B (by omega) hlarge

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

private theorem publishedInteger_eq_cast_of_le_twentyseven_of_le {s t r q : ℕ} (hs : q ≤ s)
    (hmod : t % 81 = r) (hq : q = min r (81 - r)) (hhi : q ≤ 27) :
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
  rcases hr with hr | hr
  · rw [hr, max_eq_left (show (2 : ℤ) * q - 81 ≤ q - 27 by omega),
      max_eq_left (show (q : ℤ) - 27 ≤ 0 by omega)]
    ring
  · rw [hr, Nat.cast_sub (show q ≤ 81 by omega)]
    simp only [Nat.cast_ofNat]
    rw [max_eq_right (show (81 : ℤ) - q - 27 ≤ 2 * (81 - q) - 81 by omega),
      max_eq_right (show 0 ≤ (2 : ℤ) * (81 - q) - 81 by omega)]
    ring

private theorem publishedInteger_eq_cast_of_le_twentyseven {s t r q : ℕ} (hs : 28 ≤ s)
    (hmod : t % 81 = r) (hq : q = min r (81 - r)) (hhi : q ≤ 27) :
    (s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
      (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)) =
        ((s * t - q * (s - q) : ℕ) : ℤ) :=
  publishedInteger_eq_cast_of_le_twentyseven_of_le (by omega) hmod hq hhi

private theorem publishedInteger_eq_cast_of_le_fifteen {s t r q : ℕ} (hs : 28 ≤ s)
    (hmod : t % 81 = r) (hq : q = min r (81 - r)) (hhi : q ≤ 15) :
    (s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
      (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)) =
        ((s * t - q * (s - q) : ℕ) : ℤ) :=
  publishedInteger_eq_cast_of_le_twentyseven hs hmod hq (by omega)

private theorem publishedInteger_eq_cast {s t r q : ℕ} (hs : 28 ≤ s)
    (hmod : t % 81 = r) (hq : q = min r (81 - r)) (hhi : q ≤ 6) :
    (s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
      (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81)) =
        ((s * t - q * (s - q) : ℕ) : ℤ) :=
  publishedInteger_eq_cast_of_le_fifteen hs hmod hq (by omega)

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
  rw [publishedInteger_eq_cast hs hmod rfl hhi]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

/-- The greatest count of ordered triples satisfying the additive relation
for residue distances seven through twelve. -/
theorem greatest_ordered_triple_count_seven_to_twelve {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1))
    (ht0 : 0 < t) (ht : t < 3 ^ n)
    (hlo : 7 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 12) :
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
    have he := endpoint27_add_loss_of_le_fifteen (t := B.card) (by omega) rfl
    exact upper_of_many_low A B hs (by omega)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (mixed_loss_of_many_low A B hlo (by omega) rfl)

/-- The signed expression in Problem 7.1 on the 81-point slice
at residue distances seven through twelve. -/
theorem problem_7_1_seven_to_twelve {n s t m r : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ n / 3)
    (ht0 : 0 < t) (ht : t < 3 ^ n)
    (htr : t = m * 81 + r) (hr81 : r < 81)
    (hlo : 7 ≤ min r (81 - r)) (hhi : min r (81 - r) ≤ 12) :
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  have hmod : t % 81 = r := by omega
  have hmax := greatest_ordered_triple_count_seven_to_twelve hs hs'
    (lt_grid_div_three hsmall) ht0 ht (by rwa [hmod]) (by rwa [hmod])
  rw [hmod] at hmax
  rw [publishedInteger_eq_cast_of_le_fifteen hs hmod rfl (by omega)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

/-- The greatest count of ordered triples satisfying the additive relation
for residue distances thirteen through fifteen modulo 81. -/
theorem greatest_ordered_triple_count_thirteen_to_fifteen {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1))
    (ht : t < 3 ^ n)
    (hlo : 13 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 15) :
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
    have he := endpoint27_add_loss_of_le_fifteen hhi rfl
    exact upper_of_many_low A B hs (by omega)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (mixed_loss_of_many_low A B (by omega) hhi rfl)

/-- The signed expression in Problem 7.1 on the 81-point slice
at residue distances thirteen through fifteen. -/
theorem problem_7_1_thirteen_to_fifteen {n s t m r : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ n / 3)
    (ht : t < 3 ^ n)
    (htr : t = m * 81 + r)
    (hlo : 13 ≤ min r (81 - r)) (hhi : min r (81 - r) ≤ 15) :
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  have hr81 : r < 81 := by omega
  have hmod : t % 81 = r := by omega
  have hmax := greatest_ordered_triple_count_thirteen_to_fifteen hs hs'
    (lt_grid_div_three hsmall) ht (by rwa [hmod]) (by rwa [hmod])
  rw [hmod] at hmax
  rw [publishedInteger_eq_cast_of_le_fifteen hs hmod rfl (by omega)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

/-- The greatest count of ordered triples satisfying the additive relation
for residue distances sixteen and seventeen modulo 81. -/
theorem greatest_ordered_triple_count_sixteen_to_seventeen {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1))
    (ht : t < 3 ^ n)
    (hlo : 16 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 17) :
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
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (by omega) rfl
    exact upper_of_many_low A B hs (by omega)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht hS he)
      (mixed_loss_of_many_low_sixteen_to_seventeen A B hn hlo hhi rfl)

/-- The signed expression in Problem 7.1 on the 81-point slice
at residue distances sixteen and seventeen. -/
theorem problem_7_1_sixteen_to_seventeen {n s t m r : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ n / 3)
    (ht : t < 3 ^ n)
    (htr : t = m * 81 + r)
    (hlo : 16 ≤ min r (81 - r)) (hhi : min r (81 - r) ≤ 17) :
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  have hr81 : r < 81 := by omega
  have hmod : t % 81 = r := by omega
  have hmax := greatest_ordered_triple_count_sixteen_to_seventeen hs hs'
    (lt_grid_div_three hsmall) ht (by rwa [hmod]) (by rwa [hmod])
  rw [hmod] at hmax
  rw [publishedInteger_eq_cast_of_le_twentyseven hs hmod rfl (by omega)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

/-- The greatest count of ordered triples satisfying the additive relation
for residue distances eighteen and nineteen modulo 81. -/
theorem greatest_ordered_triple_count_eighteen_to_nineteen {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hn : 4 ≤ n)
    (ht : t ≤ 3 ^ n)
    (hlo : 18 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 19) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - min (t % 81) (81 - t % 81) * (s - min (t % 81) (81 - t % 81))) := by
  have hgrid : 81 ∣ 3 ^ n := ⟨3 ^ (n - 4), by
    change 3 ^ n = 3 ^ 4 * 3 ^ (n - 4)
    rw [← pow_add, show 4 + (n - 4) = n by omega]⟩
  have ht' : t < 3 ^ n := lt_of_le_of_ne ht (fun h => by
    have hzero : t % 81 = 0 := Nat.mod_eq_zero_of_dvd (h.symm ▸ hgrid)
    omega)
  constructor
  · exact attainment hn hs hs' ht' (by omega) rfl
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    subst s
    subst t
    have he := endpoint27_add_loss_of_le_twentyseven (t := B.card) (by omega) rfl
    exact upper_of_many_low A B hs (by omega)
      (fun S hS => loss_at_least_on_27_of_endpoint B S hn ht' hS he)
      (loss_of_many_low_eighteen_to_nineteen A B hn hlo hhi rfl)

/-- The signed expression in Problem 7.1 on the 81-point slice
at residue distances eighteen and nineteen. -/
theorem problem_7_1_eighteen_to_nineteen {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hn : 4 ≤ n) (ht : t ≤ 3 ^ n)
    (hlo : 18 ≤ min (t % 81) (81 - t % 81))
    (hhi : min (t % 81) (81 - t % 81) ≤ 19) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  intro r
  have hmax := greatest_ordered_triple_count_eighteen_to_nineteen hs hs' hn ht hlo hhi
  rw [publishedInteger_eq_cast_of_le_twentyseven hs (rfl : t % 81 = r) rfl (by omega)]
  constructor
  · obtain ⟨A, B, hA, hB, hcount⟩ := hmax.1
    exact ⟨A, B, hA, hB, congrArg (fun k : ℕ => (k : ℤ)) hcount⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hmax.2 ⟨A, B, hA, hB, rfl⟩

namespace Endpoint

export LowResidues
  (attainment endpoint27_add_loss_of_le_twentyseven loss_at_least_on_27_of_endpoint
   exists_four_linearlyIndependent_of_card_gt_27 editOverlapCap edit_overlap_le
   upper_of_many_low publishedInteger_eq_cast_of_le_twentyseven
   upper_of_many_low_of_card publishedInteger_eq_cast_of_le_twentyseven_of_le)

end Endpoint

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
