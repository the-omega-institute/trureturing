/- GID: D5/S3/Combinatorics/TernaryDoubleCover/SignedIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TernaryDoubleCover/SignedIncidence
   mirror-E: none(waiver:exact-double-cover-proof)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: Signed incidence, local parity, and coordinate avoidance for exact double covers. -/

import D5.S3.Combinatorics.TernaryDoubleCover.BoxModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

def colorSign (a x : Fin 3) : ℤ := if x = a then -1 else 1

def pointSign (a x : Point d) : ℤ := ∏ j, colorSign (a j) (x j)

def boxSign (a : Point d) (b : Box d) : ℤ :=
  ∏ j, ∑ x ∈ b.side j, colorSign (a j) x

private theorem sum_colorSign (a : Fin 3) : ∑ x, colorSign a x = 1 := by
  fin_cases a <;> decide

private theorem sum_pointSign (a : Point d) : ∑ x, pointSign a x = 1 := by
  rw [show (∑ x, pointSign a x) = ∏ j, ∑ x, colorSign (a j) x by
    simpa [pointSign] using
      (Finset.sum_prod_piFinset (s := (univ : Finset (Fin 3)))
        (g := fun (j : Fin d) x => colorSign (a j) x))]
  simp only [sum_colorSign, prod_const_one]

private theorem boxSign_eq_sum (a : Point d) (b : Box d) :
    boxSign a b = ∑ x ∈ b.pts, pointSign a x := by
  simp only [boxSign, Box.pts, pointSign, Finset.prod_univ_sum]

private theorem weighted_cover (B : ι → Box d) (h : IsDoubleCover B) (w : Point d → ℤ) :
    ∑ i, ∑ x ∈ (B i).pts, w x = 2 * ∑ x, w x := by
  classical
  have hs (i : ι) : (∑ x ∈ (B i).pts, w x) =
      ∑ x, if x ∈ (B i).pts then w x else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hs]
  calc
    (∑ i, ∑ x, if x ∈ (B i).pts then w x else 0) =
        ∑ x, ∑ i, if x ∈ (B i).pts then w x else 0 := Finset.sum_comm
    _ = ∑ x, 2 * w x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, h x, nsmul_eq_mul]
      rfl
    _ = _ := (Finset.mul_sum ..).symm

private theorem signed_cover (B : ι → Box d) (h : IsDoubleCover B) (a : Point d) :
    ∑ i, boxSign a (B i) = 2 := by
  simp_rw [boxSign_eq_sum]
  rw [weighted_cover B h, sum_pointSign, mul_one]

def pairCoords (b : Box d) : Finset (Fin d) :=
  univ.filter fun j => (b.side j).card = 2

def active (b : Box d) (a : Point d) : Prop :=
  ∀ j ∈ pairCoords b, a j ∉ b.side j

instance (b : Box d) (a : Point d) : Decidable (active b a) := by
  unfold active
  infer_instance

private def singletonSign (b : Box d) (a : Point d) : ℤ :=
  ∏ j ∈ univ \ pairCoords b, ∑ x ∈ b.side j, colorSign (a j) x

private theorem sum_colorSign_of_pair {s : Finset (Fin 3)} (hs : s.card = 2) (c : Fin 3) :
    ∑ x ∈ s, colorSign c x = if c ∈ s then 0 else 2 := by
  have hw : ∀ x, colorSign c x = 1 - 2 * (if x = c then 1 else 0) := by
    intro x
    by_cases h : x = c <;> simp [colorSign, h]
  simp_rw [hw, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    hs, nsmul_eq_mul, Finset.sum_ite_eq']
  split <;> norm_num

theorem singletonSign_eq_sign (b : Box d) (a : Point d) :
    singletonSign b a = 1 ∨ singletonSign b a = -1 := by
  unfold singletonSign
  generalize hset : (univ \ pairCoords b : Finset (Fin d)) = s
  have hs : ∀ j ∈ s, j ∉ pairCoords b := by
    subst s
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, imp_self, implies_true]
  clear hset
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj]
    have hcard : (b.side j).card = 1 :=
      (b.side_card j).resolve_right (fun he =>
        hs j (mem_insert_self j s) (mem_filter.mpr ⟨mem_univ _, he⟩))
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have ht := ih (fun k hk => hs k (mem_insert_of_mem hk))
    rw [hx, sum_singleton]
    rcases ht with h | h <;> rw [h] <;>
      by_cases hval : x = a j <;> simp [colorSign, hval]

theorem boxSign_eq (a : Point d) (b : Box d) :
    boxSign a b = if active b a then (2 : ℤ) ^ b.k * singletonSign b a else 0 := by
  have hc : (pairCoords b).card = b.k := rfl
  have hp : pairCoords b ⊆ univ := subset_univ _
  unfold boxSign singletonSign
  rw [← Finset.prod_sdiff hp, mul_comm]
  by_cases h : active b a
  · rw [if_pos h]
    congr 1
    rw [← hc, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by
      rw [sum_colorSign_of_pair (mem_filter.mp hj).2, if_neg (h j hj)]
  · rw [if_neg h]
    unfold active at h
    push Not at h
    obtain ⟨j, hj, hm⟩ := h
    have hz : ∑ x ∈ b.side j, colorSign (a j) x = 0 := by
      rw [sum_colorSign_of_pair (mem_filter.mp hj).2, if_pos hm]
    rw [Finset.prod_eq_zero hj hz, zero_mul]

end BoxCover

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

def lowSign (B : ι → Box d) (a : Point d) : ℤ :=
  ∑ i ∈ univ.filter (fun i => (B i).k ≤ 1), boxSign a (B i)

def activePairs (B : ι → Box d) (a : Point d) : Finset ι :=
  univ.filter fun i => (B i).k = 2 ∧ active (B i) a

def pairsAt (B : ι → Box d) (j : Fin d) : Finset ι :=
  univ.filter fun i => (B i).k = 2 ∧ j ∈ pairCoords (B i)

theorem lowSign_mod_eight (B : ι → Box d) (h : IsDoubleCover B) (a : Point d) :
    (lowSign B a + 4 * (activePairs B a).card) ≡ 2 [ZMOD 8] := by
  have hbox (i : ι) : boxSign a (B i) ≡
      (if (B i).k ≤ 1 then boxSign a (B i) else 0) +
      (if (B i).k = 2 ∧ active (B i) a then 4 else 0) [ZMOD 8] := by
    by_cases hk : (B i).k ≤ 1
    · have he : (B i).k ≠ 2 := by omega
      simp [hk, he]
    rw [boxSign_eq]
    by_cases ha : active (B i) a
    · by_cases he : (B i).k = 2
      · rcases singletonSign_eq_sign (B i) a with hs | hs <;>
          simp [ha, he, hs, Int.ModEq]
      · have hq : 3 ≤ (B i).k := by omega
        simp only [ha, ↓reduceIte, he, false_and, hk, add_zero]
        rw [show (B i).k = 3 + ((B i).k - 3) by omega, pow_add]
        norm_num [Int.ModEq, mul_assoc]
    · simp [ha, hk]
  have hsum : (∑ i, boxSign a (B i)) ≡
      (∑ i, ((if (B i).k ≤ 1 then boxSign a (B i) else 0) +
        (if (B i).k = 2 ∧ active (B i) a then 4 else 0))) [ZMOD 8] := by
    have hs (t : Finset ι) : (∑ i ∈ t, boxSign a (B i)) ≡
        (∑ i ∈ t, ((if (B i).k ≤ 1 then boxSign a (B i) else 0) +
          (if (B i).k = 2 ∧ active (B i) a then 4 else 0))) [ZMOD 8] := by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => simpa only [sum_insert hi] using (hbox i).add ih
    exact hs univ
  rw [signed_cover B h, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
    nsmul_eq_mul] at hsum
  simpa only [lowSign, activePairs, mul_comm (4 : ℤ)] using hsum.symm


theorem avoidance_degree (B : ι → Box d) (h : IsDoubleCover B) (j : Fin d)
    (D : Fin d → Finset (Fin 3)) (s : ℕ) (hj : (D j).Nonempty)
    (hD : ∀ k ≠ j, s ≤ (D k).card)
    (hvar : ∀ a : Point d, (∀ k, a k ∈ D k) →
      ∃ u ∈ D j, ∃ v ∈ D j,
        ¬ lowSign B (Function.update a j u) ≡ lowSign B (Function.update a j v) [ZMOD 8]) :
    s ≤ (pairsAt B j).card := by
  classical
  by_contra! hsmall
  have hpair (i : {i // i ∈ pairsAt B j}) :
      ∃ k ≠ j, k ∈ pairCoords (B i) := by
    have hi := (mem_filter.mp i.property).2
    by_contra! hn
    have hsub : pairCoords (B i) ⊆ {j} := by
      intro k hk
      simp only [mem_singleton]
      by_contra hne
      exact hn k hne hk
    have hc := card_le_card hsub
    change (B i).k ≤ ({j} : Finset (Fin d)).card at hc
    rw [hi.1, card_singleton] at hc
    omega
  choose other hne htest using hpair
  have homit (i : {i // i ∈ pairsAt B j}) :
      ∃ v : Fin 3, v ∉ (B i).side (other i) := by
    by_contra! hall
    exact (B i).proper (other i) (Finset.eq_univ_of_forall hall)
  choose omitted hmiss using homit
  have hunique (i : {i // i ∈ pairsAt B j}) {v : Fin 3}
      (hv : v ∉ (B i).side (other i)) : v = omitted i := by
    have hcard := (mem_filter.mp (htest i)).2
    have hc : ((B i).side (other i))ᶜ.card = 1 := by
      simp [Finset.card_compl, hcard]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hv' : v ∈ ((B i).side (other i))ᶜ := mem_compl.mpr hv
    have ho' : omitted i ∈ ((B i).side (other i))ᶜ := mem_compl.mpr (hmiss i)
    rw [hw, mem_singleton] at hv' ho'
    exact hv'.trans ho'.symm
  let forbidden (k : Fin d) : Finset (Fin 3) :=
    (univ.filter fun i => other i = k).image omitted
  have hchoose (k : Fin d) : ∃ v ∈ D k, v ∉ forbidden k := by
    by_cases hk : k = j
    · obtain ⟨v, hv⟩ := hj
      subst k
      refine ⟨v, hv, ?_⟩
      simp only [forbidden, mem_image, mem_filter, mem_univ, true_and]
      rintro ⟨i, hi, _⟩
      exact hne i hi
    · have hc : (forbidden k).card ≤ (pairsAt B j).card := by
        refine card_image_le.trans ?_
        simpa using card_le_card (filter_subset (fun i => other i = k) univ)
      by_contra! hall
      have := card_le_card hall
      have := hD k hk
      omega
  choose a ha hav using hchoose
  have inactive (i : {i // i ∈ pairsAt B j}) (v : Fin 3) :
      ¬ active (B i) (Function.update a j v) := by
    intro hac
    have hm := hac (other i) (htest i)
    rw [Function.update_of_ne (hne i)] at hm
    apply hav (other i)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, (hunique i hm).symm⟩
  obtain ⟨u, _, v, _, hdiff⟩ := hvar a ha
  have he : activePairs B (Function.update a j u) =
      activePairs B (Function.update a j v) := by
    ext i
    simp only [activePairs, mem_filter, mem_univ, true_and]
    by_cases hk : (B i).k = 2
    · by_cases hi : j ∈ pairCoords (B i)
      · let ii : {i // i ∈ pairsAt B j} :=
          ⟨i, mem_filter.mpr ⟨mem_univ _, hk, hi⟩⟩
        exact iff_of_false (fun hact => inactive ii u hact.2)
          (fun hact => inactive ii v hact.2)
      · have heq : active (B i) (Function.update a j u) ↔
            active (B i) (Function.update a j v) := by
          unfold active
          apply forall₂_congr
          intro k hmem
          have hn : k ≠ j := fun he => hi (he ▸ hmem)
          rw [Function.update_of_ne hn, Function.update_of_ne hn]
        simp only [hk, true_and, heq]
    · simp [hk]
  apply hdiff
  have hu := lowSign_mod_eight B h (Function.update a j u)
  have hv := lowSign_mod_eight B h (Function.update a j v)
  rw [he] at hu
  exact Int.ModEq.add_right_cancel' _ (hu.trans hv.symm)


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

def boxesWith (B : ι → Box d) (k : ℕ) : Finset ι :=
  univ.filter fun i => (B i).k = k

def pointMatches (B : ι → Box d) (j : Fin d) (c : Fin 3) : ℕ :=
  ((boxesWith B 0).filter fun i => c ∈ (B i).side j).card

def oneTests (B : ι → Box d) (j : Fin d) (c : Fin 3) : Finset ι :=
  (boxesWith B 1).filter fun i => pairCoords (B i) = {j} ∧ c ∉ (B i).side j

def oneMatches (B : ι → Box d) (j : Fin d) (c : Fin 3) : ℕ :=
  (oneTests B j c).card

private theorem side_sign_of_single {s : Finset (Fin 3)} (hs : s.card = 1) (c : Fin 3) :
    (∑ x ∈ s, colorSign c x) = 1 - 2 * (if c ∈ s then 1 else 0) := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hs
  by_cases h : c = x <;> simp [colorSign, eq_comm, h]

private theorem boxSign_zero_mod_four (b : Box d) (a : Point d) (hk : b.k = 0) :
    boxSign a b ≡ 1 - 2 * (∑ j, if a j ∈ b.side j then 1 else 0) [ZMOD 4] := by
  have hc : pairCoords b = ∅ := card_eq_zero.mp hk
  have hs (j : Fin d) : (b.side j).card = 1 := by
    rcases b.side_card j with he | he
    · exact he
    · have h : j ∈ pairCoords b := mem_filter.mpr ⟨mem_univ _, he⟩
      rw [hc] at h
      simp at h
  simp only [boxSign, side_sign_of_single (hs _)]
  have hprod (t : Finset (Fin d)) :
      (∏ j ∈ t, (1 - 2 * (if a j ∈ b.side j then 1 else 0))) ≡
      1 - 2 * (∑ j ∈ t, if a j ∈ b.side j then 1 else 0) [ZMOD 4] := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [prod_insert hj, sum_insert hj]
      apply (ih.mul_left _).trans
      rw [Int.modEq_iff_dvd]
      refine ⟨- (if a j ∈ b.side j then 1 else 0) *
        (∑ k ∈ t, if a k ∈ b.side k then 1 else 0), ?_⟩
      ring
  exact hprod univ

private theorem boxSign_one_mod_four (b : Box d) (a : Point d) (hk : b.k = 1) :
    boxSign a b ≡ 2 * (∑ j, if pairCoords b = {j} ∧ a j ∉ b.side j then 1 else 0)
      [ZMOD 4] := by
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (pairCoords b).card = 1 from hk)
  have hact : active b a ↔ a j ∉ b.side j := by simp [active, hj]
  have hsum : (∑ k, if pairCoords b = {k} ∧ a k ∉ b.side k then (1 : ℤ) else 0)
      = if a j ∉ b.side j then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have he : (univ.filter fun k => pairCoords b = {k} ∧ a k ∉ b.side k) =
        if a j ∉ b.side j then {j} else ∅ := by
      ext k
      by_cases hh : k = j
      · subst k
        by_cases hc : a j ∈ b.side j <;> simp [hj, hc]
      · split <;> simp [hj, hh, Ne.symm hh]
    rw [he]
    split <;> simp
  rw [hsum, boxSign_eq]
  by_cases ha : a j ∉ b.side j
  · rcases singletonSign_eq_sign b a with he | he <;>
      simp [hact.mpr ha, ha, hk, he, Int.ModEq]
  · have hn : ¬ active b a := fun h => ha (hact.mp h)
    simp [ha, hn]

private theorem sum_modEq {α : Type*} (s : Finset α) {m : ℤ} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem signed_parity_four (B : ι → Box d) (h : IsDoubleCover B) (a : Point d) :
    ((boxesWith B 0).card - 2 * (∑ j, (pointMatches B j (a j) : ℤ)) +
      2 * (∑ j, (oneMatches B j (a j) : ℤ))) ≡ 2 [ZMOD 4] := by
  have h8 := lowSign_mod_eight B h a
  have h4 := h8.of_dvd (show (4 : ℤ) ∣ 8 by decide)
  have hzero : (4 * (activePairs B a).card : ℤ) ≡ 0 [ZMOD 4] := by
    simp [Int.ModEq]
  have hlow : lowSign B a ≡ 2 [ZMOD 4] := by
    have he := h4.add (hzero.neg)
    simpa [add_assoc] using he
  classical
  have hpart : lowSign B a = (∑ i ∈ boxesWith B 0, boxSign a (B i)) +
      ∑ i ∈ boxesWith B 1, boxSign a (B i) := by
    rw [lowSign, ← sum_union]
    · congr 1
      ext i
      simp only [boxesWith, mem_filter, mem_univ, true_and, mem_union]
      omega
    · exact disjoint_left.mpr fun i hi hj => by
        have h0 := (mem_filter.mp hi).2
        have h1 := (mem_filter.mp hj).2
        omega
  have h0 := sum_modEq (boxesWith B 0) (f := fun i => boxSign a (B i))
    (g := fun i => 1 - 2 * (∑ j, if a j ∈ (B i).side j then 1 else 0))
    (fun i hi => boxSign_zero_mod_four (B i) a (mem_filter.mp hi).2)
  have h1 := sum_modEq (boxesWith B 1) (f := fun i => boxSign a (B i))
    (g := fun i => 2 * (∑ j, if pairCoords (B i) = {j} ∧ a j ∉ (B i).side j then 1 else 0))
    (fun i hi => boxSign_one_mod_four (B i) a (mem_filter.mp hi).2)
  have hsum := (h0.add h1).symm.trans (hpart ▸ hlow)
  have hp (j : Fin d) : (∑ i ∈ boxesWith B 0, if a j ∈ (B i).side j then (1 : ℤ) else 0) =
      (pointMatches B j (a j) : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have ht (j : Fin d) :
      (∑ i ∈ boxesWith B 1, if pairCoords (B i) = {j} ∧ a j ∉ (B i).side j then (1 : ℤ) else 0) =
      (oneMatches B j (a j) : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hsum
  rw [sum_comm (s := boxesWith B 0), sum_comm (s := boxesWith B 1)] at hsum
  simpa only [hp, ht] using hsum

theorem point_count_even (B : ι → Box d) (h : IsDoubleCover B) :
    (boxesWith B 0).card % 2 = 0 := by
  have he := signed_parity_four B h (fun _ => 0)
  unfold Int.ModEq at he
  omega

private theorem parity_at_point (B : ι → Box d) (h : IsDoubleCover B) (a : Point d) :
    (∑ j, (pointMatches B j (a j) + oneMatches B j (a j))) % 2 =
      (1 + (boxesWith B 0).card / 2) % 2 := by
  have he := signed_parity_four B h a
  have hx := point_count_even B h
  unfold Int.ModEq at he
  simp only [← Nat.cast_sum, sum_add_distrib] at he ⊢
  omega

theorem local_parity_constant (B : ι → Box d) (h : IsDoubleCover B)
    (j : Fin d) (u v : Fin 3) :
    (pointMatches B j u + oneMatches B j u) % 2 =
      (pointMatches B j v + oneMatches B j v) % 2 := by
  let a (x : Fin 3) : Point d := Function.update (fun _ => 0) j x
  let f (k : Fin d) (x : Fin 3) := pointMatches B k x + oneMatches B k x
  have hu := parity_at_point B h (a u)
  have hv := parity_at_point B h (a v)
  change (∑ k, f k (a u k)) % 2 = _ at hu
  change (∑ k, f k (a v k)) % 2 = _ at hv
  have hsame : (∑ k ∈ univ.erase j, f k (a u k)) =
      ∑ k ∈ univ.erase j, f k (a v k) := by
    apply sum_congr rfl
    intro k hk
    simp [a, Function.update_of_ne (mem_erase.mp hk).1]
  rw [← sum_erase_add _ _ (mem_univ j), hsame] at hu
  rw [← sum_erase_add _ _ (mem_univ j)] at hv
  simp only [a, Function.update_self] at hu hv
  change f j u % 2 = f j v % 2
  omega


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem point_single (b : Box d) (hk : b.k = 0) (j : Fin d) :
    (b.side j).card = 1 := by
  have hc : pairCoords b = ∅ := card_eq_zero.mp hk
  rcases b.side_card j with he | he
  · exact he
  · have h : j ∈ pairCoords b := mem_filter.mpr ⟨mem_univ _, he⟩
    simp [hc] at h

theorem unique_omitted (b : Box d) {j : Fin d} (hj : j ∈ pairCoords b) :
    ∃! c : Fin 3, c ∉ b.side j := by
  have hc : (b.side j)ᶜ.card = 1 := by simp [Finset.card_compl, (mem_filter.mp hj).2]
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  simp_rw [← mem_compl, hv, mem_singleton]
  exact ⟨v, rfl, fun _ he => he⟩

theorem oneTest_unique (b : Box d) (hk : b.k = 1) :
    ∃! p : Fin d × Fin 3, pairCoords b = {p.1} ∧ p.2 ∉ b.side p.1 := by
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (pairCoords b).card = 1 from hk)
  have hm : j ∈ pairCoords b := by simp [hj]
  obtain ⟨c, hc, hu⟩ := unique_omitted b hm
  refine ⟨(j,c), ⟨hj,hc⟩, ?_⟩
  rintro ⟨k,v⟩ ⟨he,hv⟩
  have hjk : j = k := Finset.singleton_inj.mp (hj.symm.trans he)
  subst k
  rw [hu v hv]

private theorem pointMatches_sum (B : ι → Box d) (j : Fin d) :
    ∑ c, pointMatches B j c = (boxesWith B 0).card := by
  simp only [pointMatches, card_filter, sum_comm (s := (univ : Finset (Fin 3)))]
  rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro i hi
  rw [← card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact point_single (B i) (mem_filter.mp hi).2 j

theorem oneMatches_sum (B : ι → Box d) :
    ∑ j, ∑ c, oneMatches B j c = (boxesWith B 1).card := by
  rw [← Fintype.sum_prod_type']
  simp only [oneMatches, oneTests, card_filter, sum_comm (s := (univ : Finset (Fin d × Fin 3)))]
  rw [card_eq_sum_ones (boxesWith B 1)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨p, hp, huniq⟩ := oneTest_unique (B i) (mem_filter.mp hi).2
  rw [← card_filter]
  apply card_eq_one.mpr
  refine ⟨p, ?_⟩
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hq => huniq q hq, fun he => he.symm ▸ hp⟩

private def localParity (B : ι → Box d) (j : Fin d) : ℕ :=
  (pointMatches B j 0 + oneMatches B j 0) % 2

private theorem parity_of_fiber (B : ι → Box d) (h : IsDoubleCover B) (j : Fin d) :
    (∑ c, oneMatches B j c) % 2 = localParity B j := by
  have hp := pointMatches_sum B j
  have he := point_count_even B h
  have h0 := local_parity_constant B h j 1 0
  have h1 := local_parity_constant B h j 2 0
  simp only [Fin.sum_univ_three] at hp ⊢
  unfold localParity
  omega

theorem parity_of_one_count (B : ι → Box d) (h : IsDoubleCover B) :
    (boxesWith B 1).card % 2 = (1 + (boxesWith B 0).card / 2) % 2 := by
  rw [← oneMatches_sum]
  have ht : (∑ j, (∑ c, oneMatches B j c)) ≡
      (∑ j, (pointMatches B j 0 + oneMatches B j 0)) [MOD 2] := by
    have hs (s : Finset (Fin d)) :
        (∑ j ∈ s, (∑ c, oneMatches B j c)) ≡
          (∑ j ∈ s, (pointMatches B j 0 + oneMatches B j 0)) [MOD 2] := by
        induction s using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | @insert j s hj ih =>
          simpa only [sum_insert hj] using (show (∑ c, oneMatches B j c) ≡
            pointMatches B j 0 + oneMatches B j 0 [MOD 2] from parity_of_fiber B h j).add ih
    exact hs univ
  exact ht.trans (parity_at_point B h (fun _ => 0))

theorem sum_pairsAt (B : ι → Box d) :
    ∑ j, (pairsAt B j).card = 2 * (boxesWith B 2).card := by
  have he (j : Fin d) : pairsAt B j = (boxesWith B 2).filter fun i => j ∈ pairCoords (B i) := by
    ext i
    simp [pairsAt, boxesWith]
  simp_rw [he, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ = ∑ i ∈ boxesWith B 2, 2 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
    _ = _ := by simp [mul_comm]


end BoxCover
