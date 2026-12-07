/- GID: D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix
   mirror-E: none(waiver:exact-double-cover-proof)
   anchors: [mathlib/module/Mathlib.Data.Multiset.Basic]
   utility: none
   digest: Every exact double cover of the ternary six-cube has at least 64 box occurrences. -/

import D5.S3.Combinatorics.TernaryDoubleCover.WhiteInequality
import D5.S3.Combinatorics.TernaryDoubleCover.SignedIncidence
import D5.S3.Combinatorics.TernaryDoubleCover.PlaneRigidity
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BoxCover

open Finset BigOperators

variable {ι : Type*} [Fintype ι]

private def profile (B : ι → Box 6) (k : ℕ) : ℕ :=
  (univ.filter (fun i => (B i).k = k)).card

private theorem sum_by_profile (B : ι → Box 6) (weight : ℕ → ℤ) :
    (∑ i, weight (B i).k) = ∑ k ∈ range 7, (profile B k : ℤ) * weight k := by
  have hmaps : ∀ i ∈ (univ : Finset ι), (B i).k ∈ range 7 := by
    intro i _
    rw [mem_range]
    exact Nat.lt_succ_of_le (B i).k_le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => weight (B i).k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem profile_cost (B : ι → Box 6) (h : IsDoubleCover B) :
    110 * profile B 0 + 86 * profile B 1 + 56 * profile B 2 +
      24 * profile B 3 + 32 * profile B 6 + 9477 ≤ 160 * Fintype.card ι := by
  have hc : (∑ i : ι, (1 : ℤ)) = Fintype.card ι := by simp
  have hv : (∑ i, (2 : ℤ) ^ (B i).k) = 1458 := by
    exact_mod_cast (show (∑ i, 2 ^ (B i).k) = 1458 by
      have he : (2 * 3 ^ 6 : ℕ) = 1458 := by decide
      simpa only [Box.card_pts_eq, he] using volume B h)
  have hr := aggregated_rigidity h
  rw [sum_by_profile B (fun _ => 1)] at hc
  rw [sum_by_profile B (fun k => 2 ^ k)] at hv
  rw [sum_by_profile B (fun k => (3 * (k : ℤ) - 12) * 2 ^ k),
    sum_by_profile B (fun k => ((6 - k).choose 2 : ℤ) * 2 ^ k)] at hr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc hv hr
  norm_num [Nat.choose] at hc hv hr
  omega

private theorem profile_cost_of_le63 (B : ι → Box 6) (h : IsDoubleCover B)
    (hm : Fintype.card ι ≤ 63) :
    110 * profile B 0 + 86 * profile B 1 + 56 * profile B 2 +
      24 * profile B 3 + 32 * profile B 6 ≤ 603 := by
  have := profile_cost B h
  omega


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem pointBox_eq_sign (b : Box d) (a : Point d) (p : Point d)
    (hp : ∀ j, b.side j = {p j}) : boxSign a b = pointSign a p := by
  simp [boxSign, pointSign, hp]

private theorem pointSign_values (a p : Point d) : pointSign a p = 1 ∨ pointSign a p = -1 := by
  unfold pointSign
  have ht (s : Finset (Fin d)) : (∏ j ∈ s, colorSign (a j) (p j)) = 1 ∨
      (∏ j ∈ s, colorSign (a j) (p j)) = -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj]
      rcases ih with he | he <;> rw [he] <;>
        by_cases hh : p j = a j <;> simp [colorSign, hh]
  exact ht univ

private theorem pointSign_flip (a p : Point d) (j : Fin d) (v : Fin 3) (hv : v ≠ p j) :
    pointSign (Function.update a j (p j)) p =
      -pointSign (Function.update a j v) p := by
  unfold pointSign
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ (mem_univ j)]
  have h : (∏ k ∈ univ.erase j, colorSign (Function.update a j (p j) k) (p k)) =
      ∏ k ∈ univ.erase j, colorSign (Function.update a j v k) (p k) := by
    apply prod_congr rfl
    intro k hk
    simp [Function.update_of_ne (mem_erase.mp hk).1]
  rw [h]
  simp [colorSign, Ne.symm hv]

private theorem no_one_lowSign (B : ι → Box d) (a : Point d) (h1 : (boxesWith B 1).card = 0) :
    lowSign B a = ∑ i ∈ boxesWith B 0, boxSign a (B i) := by
  unfold lowSign
  congr 1
  ext i
  simp only [boxesWith, mem_filter, mem_univ, true_and]
  have hne : (B i).k ≠ 1 := fun he => notMem_empty i
    (show i ∈ (∅ : Finset ι) by
      rw [← card_eq_zero.mp h1]
      exact mem_filter.mpr ⟨mem_univ i, he⟩)
  omega

private theorem equal_points_of_two_and_no_one (B : ι → Box d) (h : IsDoubleCover B)
    [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hz : boxesWith B 0 = {u,v})
    (h1 : (boxesWith B 1).card = 0) : ∃ p : Point d,
      (∀ j, (B u).side j = {p j}) ∧ ∀ j, (B v).side j = {p j} := by
  classical
  have hku : (B u).k = 0 := (mem_filter.mp (show u ∈ boxesWith B 0 by simp [hz])).2
  have hkv : (B v).k = 0 := (mem_filter.mp (show v ∈ boxesWith B 0 by simp [hz])).2
  choose p hp using fun j => card_eq_one.mp (point_single (B u) hku j)
  choose q hq using fun j => card_eq_one.mp (point_single (B v) hkv j)
  refine ⟨p,hp,fun j => ?_⟩
  have ht (c : Fin 3) : oneMatches B j c = 0 := by
    simp [oneMatches, oneTests, card_eq_zero.mp h1]
  by_contra! hne
  have hh : q j ≠ p j := by
    intro he
    apply hne
    rw [hq, he]
  rcases (show ∃ c : Fin 3, c ≠ p j ∧ c ≠ q j by
    generalize p j = x
    generalize q j = y
    fin_cases x <;> fin_cases y <;> decide) with ⟨c, hcp, hcq⟩
  have he := local_parity_constant B h j (p j) c
  simp only [ht, Nat.add_zero, pointMatches, hz, card_filter] at he
  rw [sum_insert (by simpa using huv), sum_singleton, hp, hq] at he
  have hc : (Finset.filter (fun x => c ∈ (B x).side j) {u, v}).card = 0 := by
    simp [Finset.filter_insert, hp, hq, hcp, hcq]
  rw [← card_filter, hc] at he
  simp [Ne.symm hh] at he

private theorem two_points_no_one_requires_pairs (B : ι → Box 6) (h : IsDoubleCover B)
    (h0 : (boxesWith B 0).card = 2) (h1 : (boxesWith B 1).card = 0) :
    9 ≤ (boxesWith B 2).card := by
  classical
  obtain ⟨u, v, huv, hz⟩ := card_eq_two.mp h0
  obtain ⟨p, hp, hq⟩ := equal_points_of_two_and_no_one B h huv hz h1
  have hlow (a : Point 6) : lowSign B a = 2 * pointSign a p := by
    rw [no_one_lowSign B a h1, hz, sum_insert (by simpa using huv), sum_singleton,
      pointBox_eq_sign (B u) a p hp, pointBox_eq_sign (B v) a p hq]
    ring
  have hdegree (j : Fin 6) : 3 ≤ (pairsAt B j).card := by
    refine avoidance_degree B h j (fun _ => univ) 3 univ_nonempty (by simp) ?_
    intro a _
    let v := p j + 1
    have hv : v ≠ p j := by
      dsimp [v]
      generalize p j = c
      fin_cases c <;> decide
    refine ⟨p j, mem_univ _, v, mem_univ _, ?_⟩
    rw [hlow, hlow, pointSign_flip a p j v hv]
    rcases pointSign_values (Function.update a j v) p with he | he <;>
      simp [he, Int.ModEq]
  have hs : (∑ _ : Fin 6, 3) ≤ ∑ j, (pairsAt B j).card :=
    sum_le_sum fun j _ => hdegree j
  rw [sum_pairsAt] at hs
  norm_num at hs
  omega

set_option maxHeartbeats 1000000 in
private theorem remaining_profiles (B : ι → Box 6) (h : IsDoubleCover B)
    (hm : Fintype.card ι ≤ 63) :
    ((boxesWith B 0).card = 0 ∧
      (((boxesWith B 1).card = 3 ∧ (boxesWith B 2).card ≤ 6) ∨
       ((boxesWith B 1).card = 5 ∧ (boxesWith B 2).card ≤ 3) ∨
       ((boxesWith B 1).card = 7 ∧ (boxesWith B 2).card = 0))) ∨
    ((boxesWith B 0).card = 2 ∧
      (((boxesWith B 1).card = 2 ∧ (boxesWith B 2).card ≤ 3) ∨
       ((boxesWith B 1).card = 4 ∧ (boxesWith B 2).card = 0))) ∨
    ((boxesWith B 0).card = 4 ∧ (boxesWith B 1).card = 1 ∧ (boxesWith B 2).card ≤ 1) := by
  have hbudget := profile_cost_of_le63 B h hm
  change 110 * (boxesWith B 0).card + 86 * (boxesWith B 1).card + 56 * (boxesWith B 2).card +
      24 * profile B 3 + 32 * profile B 6 ≤ 603 at hbudget
  have hEven := point_count_even B h
  have hparity := parity_of_one_count B h
  have hmin : (boxesWith B 0).card = 0 → (boxesWith B 1).card ≠ 1 := by
    intro hz h1
    have hp (j : Fin 6) (c : Fin 3) : pointMatches B j c = 0 := by
      simp [pointMatches, card_eq_zero.mp hz]
    have hconst (j : Fin 6) (c : Fin 3) :
        (oneMatches B j c) % 2 = (oneMatches B j 0) % 2 := by
      simpa only [hp, zero_add] using local_parity_constant B h j c 0
    have hall := oneMatches_sum B
    have hz' (j : Fin 6) : (∑ c, oneMatches B j c) = 0 := by
      have he : (∑ c, oneMatches B j c) ≤ 1 := by
        rw [← h1, ← hall]
        exact single_le_sum (f := fun k : Fin 6 => ∑ c, oneMatches B k c)
          (fun _ _ => Nat.zero_le _) (mem_univ j)
      have h10 := hconst j 1
      have h20 := hconst j 2
      simp only [Fin.sum_univ_three] at he ⊢
      omega
    simp only [hz', sum_const_zero, h1] at hall
    omega
  have hex0 : (boxesWith B 0).card = 0 ∨ (boxesWith B 0).card = 2 ∨
      (boxesWith B 0).card = 4 := by omega
  rcases hex0 with hz | hz | hz
  · have := hmin hz
    omega
  · by_cases ho : (boxesWith B 1).card = 0
    · have := two_points_no_one_requires_pairs B h hz ho
      omega
    · omega
  · omega


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {ι : Type*} [Fintype ι]

private theorem boxSign_singleton_update {d : ℕ} (b : Box d) (a : Point d) (j : Fin d)
    (hj : j ∉ pairCoords b) :
    ∃ u v : Fin 3, boxSign (Function.update a j u) b =
      -boxSign (Function.update a j v) b := by
  have hcard : (b.side j).card = 1 := (b.side_card j).resolve_right
    (fun he => hj (mem_filter.mpr ⟨mem_univ _, he⟩))
  obtain ⟨u, hu⟩ := card_eq_one.mp hcard
  let v := u + 1
  have hv : v ≠ u := by
    dsimp [v]
    fin_cases u <;> decide
  refine ⟨u,v,?_⟩
  unfold boxSign
  rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ (mem_univ j)]
  have he : (∏ k ∈ univ.erase j, ∑ x ∈ b.side k,
        colorSign (Function.update a j u k) x) =
      ∏ k ∈ univ.erase j, ∑ x ∈ b.side k, colorSign (Function.update a j v k) x := by
    apply prod_congr rfl
    intro k hk
    simp [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he]
  simp [hu, colorSign, Ne.symm hv]

private theorem lowSign_eq_add (B : ι → Box 6) (a : Point 6) :
    lowSign B a = (∑ i ∈ boxesWith B 0, boxSign a (B i)) +
      ∑ i ∈ boxesWith B 1, boxSign a (B i) := by
  classical
  rw [lowSign, ← sum_union]
  · congr 1
    ext i
    simp only [boxesWith, mem_filter, mem_univ, true_and, mem_union]
    omega
  · exact disjoint_left.mpr fun i hi hj => by
      have h0 := (mem_filter.mp hi).2
      have h1 := (mem_filter.mp hj).2
      omega

private theorem odd_coord_exists (B : ι → Box 6) (h : IsDoubleCover B)
    (hz : (boxesWith B 0).card = 0) (hb : (boxesWith B 1).card ≤ 7) :
    ∃ j : Fin 6, ∀ k c, oneMatches B k c % 2 = if k = j then 1 else 0 := by
  let odd : Finset (Fin 6) := univ.filter fun j => oneMatches B j 0 % 2 = 1
  have hconst (j : Fin 6) (c : Fin 3) :
      oneMatches B j c % 2 = oneMatches B j 0 % 2 := by
    have hp (v : Fin 3) : pointMatches B j v = 0 := by
      simp [pointMatches, card_eq_zero.mp hz]
    simpa only [hp, zero_add] using local_parity_constant B h j c 0
  have hsum (j : Fin 6) :
      (∑ c, oneMatches B j c) = (if j ∈ odd then 3 else 0) +
        2 * (∑ c, oneMatches B j c / 2) := by
    have h10 := hconst j 1
    have h20 := hconst j 2
    simp only [Fin.sum_univ_three, odd, mem_filter, mem_univ, true_and]
    split <;> omega
  have hs := oneMatches_sum B
  simp_rw [hsum] at hs
  have hodd : (∑ j : Fin 6, if j ∈ odd then (3 : ℕ) else 0) = odd.card * 3 := by
    rw [← sum_filter, sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Nat.nsmul_eq_mul _ _
  rw [sum_add_distrib, hodd, ← mul_sum] at hs
  have hp := parity_of_one_count B h
  rw [hz] at hp
  have hc : odd.card = 1 := by omega
  obtain ⟨j, hj⟩ := card_eq_one.mp hc
  refine ⟨j, fun k c => ?_⟩
  rw [hconst]
  by_cases he : k = j
  · subst k
    have hm : j ∈ odd := by simp [hj]
    simpa using (mem_filter.mp hm).2
  · have hm : k ∉ odd := by simp [hj, he]
    have hh : oneMatches B k 0 % 2 ≠ 1 := fun h => hm (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [he]
    omega

set_option maxHeartbeats 1700000 in
private theorem no_points_requires_pairs (B : ι → Box 6) (h : IsDoubleCover B)
    (h0 : (boxesWith B 0).card = 0) (h1 : (boxesWith B 1).card ≤ 7) :
    (5 - ((boxesWith B 1).card - 3) / 2) * (3 - ((boxesWith B 1).card - 3) / 2)
      ≤ 2 * (boxesWith B 2).card := by
  classical
  obtain ⟨j, hj⟩ := odd_coord_exists B h h0 h1
  let half (k : Fin 6) (c : Fin 3) := oneMatches B k c / 2
  let extra := ((boxesWith B 1).card - 3) / 2
  have hnum (k : Fin 6) (c : Fin 3) :
      oneMatches B k c = (if k = j then 1 else 0) + 2 * half k c := by
    have := hj k c
    dsimp [half]
    omega
  have htotal : (∑ k, ∑ c, half k c) = extra := by
    have hs := oneMatches_sum B
    simp_rw [hnum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
    have he : (∑ k : Fin 6, (3 : ℕ) * (if k = j then 1 else 0)) = 3 := by
      rw [← mul_sum]
      simp
    change (∑ k : Fin 6, 3 * (if k = j then 1 else 0)) + _ = _ at hs
    rw [he] at hs
    dsimp [extra]
    omega
  have hextra : extra ≤ 2 := by dsimp [extra]; omega
  let D (k : Fin 6) := univ.filter fun c => half k c = 0
  have hD (k : Fin 6) : 3 - extra ≤ (D k).card := by
    let E : Finset (Fin 3) := univ.filter fun c => half k c ≠ 0
    have hcard : (D k).card + E.card = 3 := by
      simpa only [D, E, card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) (p := fun c => half k c = 0))
    have hle : E.card ≤ extra := by
      rw [← htotal]
      calc
        E.card = ∑ _ ∈ E, 1 := card_eq_sum_ones _
        _ ≤ ∑ c ∈ E, half k c := sum_le_sum fun c hc =>
          Nat.pos_of_ne_zero (mem_filter.mp hc).2
        _ ≤ ∑ c, half k c := sum_le_sum_of_subset (subset_univ _)
        _ ≤ ∑ k, ∑ c, half k c := single_le_sum (f := fun k => ∑ c, half k c) (fun _ _ => Nat.zero_le _) (mem_univ k)
    omega
  let good : Finset (Fin 6) := univ.filter fun k => k ≠ j ∧ ∀ c, half k c = 0
  have hgood : 5 - extra ≤ good.card := by
    let bad := (univ.erase j).filter fun k => ¬ ∀ c, half k c = 0
    have hcards : good.card + bad.card = 5 := by
      have he : good = (univ.erase j).filter fun k => ∀ c, half k c = 0 := by
        ext k
        simp [good]
      rw [he]
      simpa [bad] using
        (card_filter_add_card_filter_not (s := (univ.erase j : Finset (Fin 6)))
          (p := fun k => ∀ c, half k c = 0))
    have hbad : bad.card ≤ extra := by
      rw [← htotal, card_eq_sum_ones]
      calc
        (∑ _ ∈ bad, 1) ≤ ∑ k ∈ bad, ∑ c, half k c := by
          apply sum_le_sum
          intro k hk
          obtain ⟨c,hc⟩ := not_forall.mp (mem_filter.mp hk).2
          exact (Nat.pos_of_ne_zero hc).trans_le
            (single_le_sum (f := half k) (fun _ _ => Nat.zero_le _) (mem_univ c))
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    omega
  have honly (a : Point 6) (ha : ∀ k, a k ∈ D k) :
      ∃ i, oneTests B j (a j) = {i} ∧ lowSign B a = boxSign a (B i) := by
    have hzero (k : Fin 6) : half k (a k) = 0 := (mem_filter.mp (ha k)).2
    have hone : (oneTests B j (a j)).card = 1 := by
      change oneMatches B j (a j) = 1
      simp [hnum, hzero]
    obtain ⟨i, hi⟩ := card_eq_one.mp hone
    refine ⟨i,hi,?_⟩
    have hactives : ((boxesWith B 1).filter fun z => active (B z) a) = {i} := by
      ext z
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hz, hact⟩
        obtain ⟨p,hp,_⟩ := oneTest_unique (B z) (mem_filter.mp hz).2
        have hmem : z ∈ oneTests B p.1 (a p.1) := by
          apply mem_filter.mpr
          exact ⟨hz,hp.1,hact p.1 (by simp [hp.1])⟩
        by_cases he : p.1 = j
        · rw [he, hi] at hmem
          exact mem_singleton.mp hmem
        · have hh : (oneTests B p.1 (a p.1)).card = 0 := by
            change oneMatches B p.1 (a p.1) = 0
            simp [hnum, hzero, he]
          simp [card_eq_zero.mp hh] at hmem
      · intro he
        subst z
        have hh : i ∈ oneTests B j (a j) := by simp [hi]
        obtain ⟨hk,hj',hm⟩ := mem_filter.mp hh
        exact ⟨hk, by simpa [active,hj'] using hm⟩
    rw [lowSign_eq_add, card_eq_zero.mp h0, sum_empty, zero_add]
    suffices he : (∑ z ∈ boxesWith B 1, boxSign a (B z)) =
        ∑ z ∈ (boxesWith B 1).filter (fun z => active (B z) a), boxSign a (B z) by
      rw [he, hactives, sum_singleton]
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases hh : active (B z) a
      · simp [hh]
      · simp [hh, boxSign_eq]
  have hdegree (k : Fin 6) (hk : k ∈ good) : 3 - extra ≤ (pairsAt B k).card := by
    have hk' := (mem_filter.mp hk).2
    have hkD : D k = univ := by simp [D,hk'.2]
    refine avoidance_degree B h k D (3 - extra) (by simp [hkD]) (fun l _ => hD l) ?_
    intro a ha
    obtain ⟨i, hi, _⟩ := honly a ha
    have himem : i ∈ oneTests B j (a j) := by simp [hi]
    have hp := (mem_filter.mp himem).2.1
    obtain ⟨u,v,he⟩ := boxSign_singleton_update (B i) a k (by simpa [hp] using hk'.1)
    have ht (w : Fin 3) : lowSign B (Function.update a k w) = boxSign (Function.update a k w) (B i) := by
      have ha' (l : Fin 6) : Function.update a k w l ∈ D l := by
        by_cases hh : l = k
        · subst l
          simp [hkD]
        · rw [Function.update_of_ne hh]
          exact ha l
      obtain ⟨z,hz,hlow⟩ := honly _ ha'
      rw [Function.update_of_ne (Ne.symm hk'.1), hi, singleton_inj] at hz
      simpa [← hz] using hlow
    refine ⟨u,by simp [hkD],v,by simp [hkD],?_⟩
    rw [ht, ht, he]
    have ha' : active (B i) (Function.update a k v) := by
      simpa [active, hp, Function.update_of_ne (Ne.symm hk'.1)] using (mem_filter.mp himem).2.2
    have hk1 : (B i).k = 1 := (mem_filter.mp (mem_filter.mp himem).1).2
    rw [boxSign_eq]
    rcases singletonSign_eq_sign (B i) (Function.update a k v) with hs | hs <;>
      simp [ha', hk1, hs, Int.ModEq]
  have hb : good.card * (3 - extra) ≤ 2 * (boxesWith B 2).card := by
    rw [← sum_pairsAt B]
    calc
      _ = ∑ _ ∈ good, (3 - extra) := by simp
      _ ≤ ∑ k ∈ good, (pairsAt B k).card := sum_le_sum hdegree
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact (Nat.mul_le_mul_right _ hgood).trans hb


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {d : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem weighted_bins (rows : Finset ι) (color : ι → Fin 3) (w : ι → ℤ)
    (r : ℤ) (hr : r % 4 = 2)
    (h : ∀ c, (∑ i ∈ rows, w i * colorSign c (color i)) ≡ r [ZMOD 8]) :
    6 ≤ ∑ i ∈ rows, |w i| := by
  let bin (c : Fin 3) := rows.filter fun i => color i = c
  let t (c : Fin 3) := ∑ i ∈ bin c, w i
  let a (c : Fin 3) := ∑ i ∈ bin c, |w i|
  have aggregate (f : ι → ℤ) : ∑ i ∈ rows, f i = ∑ c, ∑ i ∈ bin c, f i := by
    exact (Finset.sum_fiberwise_of_maps_to (t := univ) (fun _ _ => mem_univ _) f).symm
  have ht (c : Fin 3) :
      (∑ i ∈ rows, w i * colorSign c (color i)) =
      t 0 + t 1 + t 2 - 2 * t c := by
    rw [← show (∑ v, t v) = t 0 + t 1 + t 2 by simp only [Fin.sum_univ_three],
      ← aggregate w]
    simp only [colorSign, mul_ite, mul_neg, mul_one]
    have he (i : ι) : (if color i = c then -w i else w i) =
        w i - 2 * (if color i = c then w i else 0) := by
      split <;> ring
    simp_rw [he, sum_sub_distrib, ← mul_sum, ← sum_filter]
    rfl
  have hk (c : Fin 3) : t c % 4 = 2 := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [ht] at h0 h1 h2
    unfold Int.ModEq at h0 h1 h2
    fin_cases c
    · change t 0 % 4 = 2
      omega
    · change t 1 % 4 = 2
      omega
    · change t 2 % 4 = 2
      omega
  have ha (c : Fin 3) : 2 ≤ a c := by
    have habs : |t c| ≤ a c := Finset.abs_sum_le_sum_abs _ _
    have := hk c
    rw [abs_le] at habs
    omega
  rw [aggregate, ← show (∑ c, a c) = ∑ c, ∑ i ∈ bin c, |w i| from rfl,
    Fin.sum_univ_three]
  have := ha 0
  have := ha 1
  have := ha 2
  omega

private theorem low_weight_on_line (B : ι → Box d) (h : IsDoubleCover B)
    (j : Fin d) (a : Point d)
    (hj : ∀ i ∈ boxesWith B 1, j ∉ pairCoords (B i))
    (hdead : ∀ i ∈ pairsAt B j, ∀ c, ¬ active (B i) (Function.update a j c)) :
    6 ≤ (boxesWith B 0).card + 2 * ((boxesWith B 1).filter fun i => active (B i) a).card := by
  classical
  let rows := univ.filter fun i => (B i).k ≤ 1
  let color (i : ι) : Fin 3 := (B i).ne j |>.choose
  have hs (i : ι) (hi : i ∈ rows) : (B i).side j = {color i} := by
    have h1 : (B i).k ≤ 1 := (mem_filter.mp hi).2
    have he : ((B i).side j).card = 1 := by
      rcases Nat.eq_zero_or_pos (B i).k with h0 | h0
      · exact point_single (B i) h0 j
      · have hh : (B i).k = 1 := by omega
        have hnj := hj i (mem_filter.mpr ⟨mem_univ _,hh⟩)
        rcases (B i).side_card j with hh | hh
        · exact hh
        · exact False.elim (hnj (mem_filter.mpr ⟨mem_univ _,hh⟩))
    symm
    exact eq_of_subset_of_card_le
      (singleton_subset_iff.mpr ((B i).ne j).choose_spec)
      (by simp [he])
  let w (i : ι) : ℤ :=
    ∏ k ∈ univ.erase j, ∑ c ∈ (B i).side k, colorSign (a k) c
  have hfactor (i : ι) (hi : i ∈ rows) (c : Fin 3) :
      boxSign (Function.update a j c) (B i) = w i * colorSign c (color i) := by
    unfold boxSign
    rw [← prod_erase_mul _ _ (mem_univ j)]
    have he : (∏ k ∈ univ.erase j, ∑ x ∈ (B i).side k,
        colorSign (Function.update a j c k) x) = w i := by
      apply prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [he, hs i hi]
    simp
  have hact (i : ι) (hni : j ∉ pairCoords (B i)) (c : Fin 3) :
      active (B i) (Function.update a j c) ↔ active (B i) a := by
    unfold active
    apply forall₂_congr
    intro k hk
    have hkj : k ≠ j := fun e => hni (e ▸ hk)
    rw [Function.update_of_ne hkj]
  have hconst (c : Fin 3) : activePairs B (Function.update a j c) =
      activePairs B (Function.update a j 0) := by
    ext i
    simp only [activePairs, mem_filter, mem_univ, true_and]
    by_cases he : (B i).k = 2
    · by_cases ht : j ∈ pairCoords (B i)
      · have hz : i ∈ pairsAt B j := mem_filter.mpr ⟨mem_univ _,he,ht⟩
        simp [hdead i hz c, hdead i hz 0]
      · simp [hact i ht]
    · simp [he]
  let r : ℤ := 2 - 4 * (activePairs B (Function.update a j 0)).card
  have hr : r % 4 = 2 := by dsimp [r]; omega
  have hline (c : Fin 3) :
      (∑ i ∈ rows, w i * colorSign c (color i)) ≡ r [ZMOD 8] := by
    have hm := (lowSign_mod_eight B h (Function.update a j c)).sub_right
      (4 * (activePairs B (Function.update a j 0)).card)
    rw [hconst, add_sub_cancel_right] at hm
    have he : lowSign B (Function.update a j c) =
        ∑ i ∈ rows, w i * colorSign c (color i) := by
      exact sum_congr rfl fun i hi => hfactor i hi c
    rwa [he] at hm
  have hbin := weighted_bins rows color w r hr hline
  have hw (i : ι) (hi : i ∈ rows) :
      |w i| ≤ (if (B i).k = 0 then 1 else 0) +
        (if (B i).k = 1 ∧ active (B i) a then 2 else 0) := by
    have hni : j ∉ pairCoords (B i) := by
      simp [pairCoords, hs i hi]
    have he := hfactor i hi (color i)
    simp [colorSign] at he
    rw [← abs_neg, ← he, boxSign_eq]
    simp only [hact i hni]
    have hk : (B i).k ≤ 1 := (mem_filter.mp hi).2
    have hk' : (B i).k = 0 ∨ (B i).k = 1 := by omega
    rcases singletonSign_eq_sign (B i) (Function.update a j (color i)) with hsg | hsg <;>
      rcases hk' with heq | heq <;> by_cases ha : active (B i) a <;>
      norm_num [hsg, heq, ha]
  have heq0 : rows.filter (fun i => (B i).k = 0) = boxesWith B 0 := by
    ext i
    simp only [rows, boxesWith, mem_filter, mem_univ, true_and]
    omega
  have heq1 : rows.filter (fun i => (B i).k = 1 ∧ active (B i) a) =
      (boxesWith B 1).filter (fun i => active (B i) a) := by
    ext i
    simp only [rows, boxesWith, mem_filter, mem_univ, true_and]
    refine and_iff_right_of_imp ?_
    rintro ⟨e,_⟩
    omega
  have hsum := sum_le_sum (s := rows) hw
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, heq0, heq1, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  exact_mod_cast (show (6 : ℤ) ≤ ((boxesWith B 0).card : ℤ) +
      2 * (((boxesWith B 1).filter fun i => active (B i) a).card : ℤ) by omega)


end BoxCover

namespace BoxCover

open Finset BigOperators

variable {ι : Type*} [Fintype ι]

private theorem unused_coord (B : ι → Box 6) (degree : ℕ)
    (hm : (6 - (boxesWith B 1).card) * (degree + 1) > 2 * (boxesWith B 2).card) :
    ∃ j, (∀ i ∈ boxesWith B 1, j ∉ pairCoords (B i)) ∧ (pairsAt B j).card ≤ degree := by
  let tests := (boxesWith B 1).biUnion fun i => pairCoords (B i)
  let free := univ \ tests
  have htests : tests.card ≤ (boxesWith B 1).card := by
    calc
      _ ≤ ∑ i ∈ boxesWith B 1, (pairCoords (B i)).card := card_biUnion_le
      _ = _ := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun i hi => (mem_filter.mp hi).2
  have hfree : 6 - (boxesWith B 1).card ≤ free.card := by
    have he : free.card = 6 - tests.card := by
      simp [free, card_sdiff_of_subset (subset_univ _)]
    rw [he]
    omega
  by_contra! hn
  have hsmall (j : Fin 6) (hj : j ∈ free) : degree + 1 ≤ (pairsAt B j).card := by
    exact hn j (by simpa [free, tests] using hj)
  have hh : free.card * (degree+1) ≤ 2 * (boxesWith B 2).card := by
    rw [← sum_pairsAt]
    calc
      _ = ∑ _ ∈ free, (degree+1) := by simp
      _ ≤ ∑ j ∈ free, (pairsAt B j).card := sum_le_sum hsmall
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact (not_le_of_gt hm) ((Nat.mul_le_mul_right _ hfree).trans hh)

private theorem activeOnes_card (B : ι → Box 6) (a : Point 6) :
    ((boxesWith B 1).filter fun i => active (B i) a).card =
      ∑ j, oneMatches B j (a j) := by
  rw [card_filter]
  simp only [oneMatches, oneTests, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨p, hp, _⟩ := oneTest_unique (B i) (mem_filter.mp hi).2
  have hs : (∑ j : Fin 6, if pairCoords (B i) = {j} ∧ a j ∉ (B i).side j then (1 : ℕ) else 0) =
      if a p.1 ∉ (B i).side p.1 then 1 else 0 := by
    have he (j : Fin 6) : (pairCoords (B i) = {j} ∧ a j ∉ (B i).side j) ↔
        (j = p.1 ∧ a p.1 ∉ (B i).side p.1) := by
      by_cases hh : j = p.1
      · subst j
        simp [hp.1]
      · simp [hp.1, hh, Ne.symm hh]
    simp_rw [he]
    by_cases hc : a p.1 ∉ (B i).side p.1 <;> simp [hc]
  rw [hs]
  simp [active, hp.1]

private theorem choose_few_oneTests (B : ι → Box 6) :
    ∃ a : Point 6, 3 * ((boxesWith B 1).filter fun i => active (B i) a).card ≤
      (boxesWith B 1).card := by
  have h (j : Fin 6) : ∃ c, 3 * oneMatches B j c ≤ ∑ v, oneMatches B j v := by
    by_contra! hh
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    simp only [Fin.sum_univ_three] at h0 h1 h2
    omega
  choose a ha using h
  refine ⟨a,?_⟩
  rw [activeOnes_card, mul_sum, ← oneMatches_sum]
  exact sum_le_sum fun j _ => ha j

omit [Fintype ι] in
private theorem avoid_at_most_two (B : ι → Box 6) (j : Fin 6) (s : Finset ι)
    (hs : s.card ≤ 2) (hpair : ∀ i ∈ s, ∃ k ≠ j, k ∈ pairCoords (B i)) :
    ∃ a : Point 6, ∀ i ∈ s, ∀ c, ¬ active (B i) (Function.update a j c) := by
  classical
  have he (i : s) : ∃ k ≠ j, k ∈ pairCoords (B i) := hpair i i.property
  choose k hk hmem using he
  have ho (i : s) : ∃! c : Fin 3, c ∉ (B i).side (k i) := unique_omitted (B i) (hmem i)
  choose omitted hm hu using ho
  let F : Finset (Fin 3) := univ.image omitted
  have hF : F.card ≤ 2 := by
    apply card_image_le.trans
    simpa using hs
  have hne : F ≠ univ := by
    intro he
    rw [he] at hF
    simp at hF
  obtain ⟨v,hv⟩ : ∃ v, v ∉ F := by
    by_contra! hall
    exact hne (Finset.eq_univ_of_forall hall)
  refine ⟨fun _ => v, fun i hi c hact => hv ?_⟩
  let ii : s := ⟨i,hi⟩
  have hv' := hact (k ii) (hmem ii)
  rw [Function.update_of_ne (hk ii)] at hv'
  exact mem_image.mpr ⟨ii, mem_univ _, (hu ii v hv').symm⟩

private theorem twoCoords_other (b : Box 6) (hk : b.k = 2) (j : Fin 6) :
    ∃ k ≠ j, k ∈ pairCoords b := by
  by_contra! hn
  have hc : (pairCoords b).card ≤ ({j} : Finset (Fin 6)).card := by
    apply card_le_card
    intro k h
    simp only [mem_singleton]
    by_contra ht
    exact hn k ht h
  change b.k ≤ _ at hc
  simp [hk] at hc

private theorem exclude_two_points_two_tests (B : ι → Box 6) (h : IsDoubleCover B)
    (h0 : (boxesWith B 0).card = 2) (h1 : (boxesWith B 1).card = 2)
    (h2 : (boxesWith B 2).card ≤ 3) : False := by
  classical
  obtain ⟨j, hj, hd⟩ := unused_coord B 1 (by rw [h1]; omega)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (boxesWith B 1).card by omega)
  let s := insert i (pairsAt B j)
  have hs : s.card ≤ 2 := (card_insert_le _ _).trans (by omega)
  have he (z : ι) (hz : z ∈ s) : ∃ k ≠ j, k ∈ pairCoords (B z) := by
    rcases mem_insert.mp hz with rfl | he
    · obtain ⟨k,hk⟩ := card_eq_one.mp (show (pairCoords (B z)).card = 1 from (mem_filter.mp hi).2)
      have hm : k ∈ pairCoords (B z) := by simp [hk]
      exact ⟨k, fun hjk => hj z hi (hjk ▸ hm), hm⟩
    · exact twoCoords_other (B z) (mem_filter.mp he).2.1 j
  obtain ⟨a,ha⟩ := avoid_at_most_two B j s hs he
  have hiDead : ¬ active (B i) a := by
    exact fun hh => ha i (mem_insert_self i _) (a j)
      (by simpa only [Function.update_eq_self] using hh)
  have hsmall : ((boxesWith B 1).filter fun z => active (B z) a).card ≤ 1 := by
    refine (card_le_card (t := (boxesWith B 1).erase i) ?_).trans ?_
    · intro z hz
      obtain ⟨hb,ha'⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun he => hiDead (he ▸ ha'), hb⟩
    · rw [card_erase_of_mem hi, h1]
  have hh := low_weight_on_line B h j a hj (fun z hz => ha z (mem_insert_of_mem hz))
  omega

private theorem exclude_two_points_four_tests (B : ι → Box 6) (h : IsDoubleCover B)
    (h0 : (boxesWith B 0).card = 2) (h1 : (boxesWith B 1).card = 4)
    (h2 : (boxesWith B 2).card = 0) : False := by
  obtain ⟨j,hj,hd⟩ := unused_coord B 0 (by rw [h1,h2]; decide)
  obtain ⟨a,ha⟩ := choose_few_oneTests B
  have hdead (i : ι) (hi : i ∈ pairsAt B j) : ∀ c, ¬ active (B i) (Function.update a j c) := by
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have := low_weight_on_line B h j a hj hdead
  omega

private theorem exclude_four_points (B : ι → Box 6) (h : IsDoubleCover B)
    (h0 : (boxesWith B 0).card = 4) (h1 : (boxesWith B 1).card = 1)
    (h2 : (boxesWith B 2).card ≤ 1) : False := by
  obtain ⟨j,hj,hd⟩ := unused_coord B 0 (by rw [h1]; omega)
  obtain ⟨a,ha⟩ := choose_few_oneTests B
  have hdead (i : ι) (hi : i ∈ pairsAt B j) : ∀ c, ¬ active (B i) (Function.update a j c) := by
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have := low_weight_on_line B h j a hj hdead
  omega

end BoxCover

namespace BoxCover

/-- Every exact double cover of the ternary six-cube has at least 64 box occurrences. -/
theorem f6_ge_64 {ι : Type*} [Fintype ι] (B : ι → Box 6)
    (h : IsDoubleCover B) : 64 ≤ Fintype.card ι := by
  by_contra! hn
  have hm : Fintype.card ι ≤ 63 := by omega
  rcases remaining_profiles B h hm with ⟨h0, h3 | h5 | h7⟩ | ⟨h0, h2 | h4⟩ | ⟨h0, h1, h2⟩
  · have hdeg := no_points_requires_pairs B h h0 (by rw [h3.1]; decide)
    rw [h3.1] at hdeg
    norm_num at hdeg
    omega
  · have hdeg := no_points_requires_pairs B h h0 (by rw [h5.1]; decide)
    rw [h5.1] at hdeg
    norm_num at hdeg
    omega
  · have hdeg := no_points_requires_pairs B h h0 (by rw [h7.1])
    rw [h7.1, h7.2] at hdeg
    norm_num at hdeg
  · exact exclude_two_points_two_tests B h h0 h2.1 h2.2
  · exact exclude_two_points_four_tests B h h0 h4.1 h4.2
  · exact exclude_four_points B h h0 h1 h2


end BoxCover

namespace BoxCover

open Finset

private theorem card_filter_get {α : Type*} (l : List α) (p : α → Prop)
    [DecidablePred p] :
    (univ.filter fun i : Fin l.length => p (l.get i)).card = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    calc
      _ = (if p x then 1 else 0) + (univ.filter fun i : Fin xs.length => p (xs.get i)).card := by
        exact Fin.card_filter_univ_succ' (fun i : Fin (xs.length + 1) => p ((x :: xs).get i))
      _ = _ := by rw [ih, List.countP_cons]; simp [Nat.add_comm]

/-- The lower bound for multisets, with containment counted once per occurrence. -/
theorem multiset_f6_ge_64 (boxes : Multiset (Box 6))
    (h : ∀ x : Point 6, boxes.countP (fun b => x ∈ b.pts) = 2) : 64 ≤ boxes.card := by
  let l := boxes.toList
  have hcover : IsDoubleCover (fun i : Fin l.length => l.get i) := by
    intro x
    change (univ.filter fun i : Fin l.length => x ∈ (l.get i).pts).card = 2
    rw [card_filter_get l (fun b => x ∈ b.pts), ← Multiset.coe_countP]
    simpa [l] using h x
  have hb := f6_ge_64 _ hcover
  simpa [l] using hb


end BoxCover
