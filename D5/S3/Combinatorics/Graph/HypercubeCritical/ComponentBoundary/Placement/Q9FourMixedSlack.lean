/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FourMixedSlack
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma]
   utility: none
   digest: Mixed fibres with four chosen vertices constrain transverse degree on the opposite parity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! The transverse slack of the opposite banks in a mixed five-cube fibre
with four chosen points. -/

set_option autoImplicit false

namespace Q9FourMixedSlack

open Finset Q9MixedOppositeBank
open scoped BigOperators symmDiff

open private agreement agreementLayer mem_agreementLayer card_agreementLayer
  card_agreement_add_hammingDist hammingDist_eq_card_symmDiff card_symmDiff_add_twice_inter
  adj_iff_agreement_subset neighborCount_agreementLayer_one
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank

private def slack (L R : Finset Q5) : ℕ :=
  ∑ r ∈ R, (3 - neighborCount L r)

private theorem slack_add_incidence (L T : Finset Q5)
    (hcap : ∀ r ∈ T, neighborCount L r ≤ 3) :
    slack L T + (∑ y ∈ L, neighborCount T y) = T.card * 3 := by
  have hswap : (∑ y ∈ L, neighborCount T y) = ∑ r ∈ T, neighborCount L r := by
    simp only [neighborCount, card_eq_sum_ones, sum_filter]
    rw [sum_comm (s := L) (t := T)]
    refine sum_congr rfl fun r _ => sum_congr rfl fun y _ => ?_
    rw [hammingDist_comm y r]
  rw [slack, hswap, ← sum_add_distrib]
  exact sum_const_nat fun r hr => Nat.sub_add_cancel (hcap r hr)

private theorem slack_le_card_mul (L T : Finset Q5) (k : ℕ)
    (h : ∀ r ∈ T, 3 - neighborCount L r ≤ k) :
    slack L T ≤ T.card * k := by
  unfold slack
  exact (sum_le_sum h).trans_eq (sum_const_nat fun _ _ => rfl)

private def shellWord (x : Q5) : Fin 5 ↪ Q5 where
  toFun i := (agreement x).symm {i}
  inj' := fun _ _ h => Finset.singleton_injective ((agreement x).symm.injective h)

private theorem agreement_shellWord (x : Q5) (i : Fin 5) :
    agreement x (shellWord x i) = {i} :=
  (agreement x).apply_symm_apply {i}

private theorem exists_shellCoordinates (x : Q5) (L : Finset Q5)
    (h : ∀ y ∈ L, hammingDist x y = 4) :
    ∃ K : Finset (Fin 5), K.map (shellWord x) = L := by
  refine ⟨univ.filter (fun i => shellWord x i ∈ L), ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hi).2
  · intro hy
    have hsum := card_agreement_add_hammingDist x y
    have hdist := h y hy
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (agreement x y).card = 1 by omega)
    have heq : shellWord x i = y := by
      apply (agreement x).injective
      rw [agreement_shellWord, hi]
    refine mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, heq⟩
    rw [heq]
    exact hy

private theorem odd_agreement_cases (x r : Q5) (hodd : Odd (hammingDist x r)) :
    (agreement x r).card = 0 ∨ (agreement x r).card = 2 ∨ (agreement x r).card = 4 := by
  have hsum := card_agreement_add_hammingDist x r
  have hp := Nat.odd_iff.mp hodd
  omega

private theorem adjacent_of_agreement_empty {x r y : Q5}
    (hr : (agreement x r).card = 0) (hy : (agreement x y).card = 1) :
    hammingDist r y = 1 := by
  simpa [hammingDist_eq_card_symmDiff x, card_eq_zero.mp hr, Finset.symmDiff_def] using hy

private theorem separated_opposite_cases (x r : Q5) {K : Finset (Fin 5)}
    (hK : K.Nonempty) (hodd : Odd (hammingDist x r))
    (hsep : ∀ y ∈ K.map (shellWord x), 2 ≤ hammingDist r y) :
    (agreement x r).card = 4 ∨
      ((agreement x r).card = 2 ∧ agreement x r ⊆ univ \ K) := by
  rcases odd_agreement_cases x r hodd with hz | hp | hn
  · obtain ⟨i, hi⟩ := hK
    have h := hsep (shellWord x i) (mem_map.mpr ⟨i, hi, rfl⟩)
    have hadj : hammingDist r (shellWord x i) = 1 :=
      adjacent_of_agreement_empty hz (by rw [agreement_shellWord, card_singleton])
    omega
  · right
    refine ⟨hp, ?_⟩
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ i, ?_⟩
    intro hiK
    have h := hsep (shellWord x i) (mem_map.mpr ⟨i, hiK, rfl⟩)
    have hs : (agreement x (shellWord x i)).card = 1 := by
      rw [agreement_shellWord, card_singleton]
    have hadj := (adj_iff_agreement_subset hp hs).mpr
      (by rw [agreement_shellWord]; exact singleton_subset_iff.mpr hi)
    omega
  · exact Or.inl hn

private theorem card_of_agreement_pairs_le (x : Q5) (T : Finset Q5) (S : Finset (Fin 5))
    (h : ∀ r ∈ T, (agreement x r).card = 2 ∧ agreement x r ⊆ S) :
    T.card ≤ Nat.choose S.card 2 := by
  rw [← card_powersetCard]
  exact card_le_card_of_injOn (agreement x)
    (fun r hr => mem_powersetCard.mpr ⟨(h r hr).2, (h r hr).1⟩) (agreement x).injective.injOn

private theorem adjacent_iff_agreement_subset_succ (x r y : Q5)
    (h : (agreement x r).card + 1 = (agreement x y).card) :
    hammingDist r y = 1 ↔ agreement x r ⊆ agreement x y := by
  have hc := card_symmDiff_add_twice_inter (agreement x r) (agreement x y)
  rw [hammingDist_eq_card_symmDiff x]
  constructor
  · intro hadj
    have heq : agreement x r ∩ agreement x y = agreement x r :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    exact inter_eq_left.mp heq
  · intro hsub
    rw [inter_eq_left.mpr hsub] at hc
    omega

-- A neighbour in the next agreement layer adds one coordinate.
private theorem neighborCount_layer_succ (x y : Q5) (k : ℕ)
    (hk : (agreement x y).card + 1 = k) :
    neighborCount (agreementLayer x k) y = 5 - (agreement x y).card := by
  let S := agreement x y
  let T := (agreementLayer x k).filter (fun r => hammingDist y r = 1)
  let U := ((univ : Finset (Fin 5)) \ S).powersetCard 1
  have hsub (r : Q5) (hr : r ∈ T) : S ⊆ agreement x r := by
    obtain ⟨hl, ha⟩ := mem_filter.mp hr
    have hrk := (mem_agreementLayer x r k).mp hl
    exact (adjacent_iff_agreement_subset_succ x y r (hk.trans hrk.symm)).mp ha
  have hdisj (s : Finset (Fin 5)) (hs : s ∈ U) : Disjoint S s :=
    disjoint_left.mpr fun i hi hj => (mem_sdiff.mp ((mem_powersetCard.mp hs).1 hj)).2 hi
  change T.card = 5 - S.card
  calc
    T.card = U.card := by
      refine card_bij' (fun r _ => agreement x r \ S)
        (fun s _ => (agreement x).symm (S ∪ s)) ?_ ?_ ?_ ?_
      · intro r hr
        have hrk := (mem_agreementLayer x r k).mp (mem_filter.mp hr).1
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro i hi
          exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
        · rw [card_sdiff_of_subset (hsub r hr), hrk]
          change k - (agreement x y).card = 1
          omega
      · intro s hs
        have hc : (agreement x ((agreement x).symm (S ∪ s))).card = k := by
          rw [Equiv.apply_symm_apply, card_union_of_disjoint (hdisj s hs),
            (mem_powersetCard.mp hs).2]
          exact hk
        apply mem_filter.mpr
        exact ⟨(mem_agreementLayer _ _ _).mpr hc,
          (adjacent_iff_agreement_subset_succ x y _ (hk.trans hc.symm)).mpr
            (by rw [Equiv.apply_symm_apply]; exact subset_union_left)⟩
      · intro r hr
        apply (agreement x).injective
        rw [Equiv.apply_symm_apply, union_sdiff_of_subset (hsub r hr)]
      · intro s hs
        rw [Equiv.apply_symm_apply, union_sdiff_cancel_left (hdisj s hs)]
    _ = _ := by
      simp only [U, card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset (subset_univ S),
        card_univ, Fintype.card_fin]

private theorem one_three_slack (x : Q5) (L M R : Finset Q5)
    (hL : L.card = 3)
    (hCross : ∀ y ∈ L, hammingDist x y = 4)
    (hOddM : ∀ r ∈ M, Odd (hammingDist x r))
    (hOddR : ∀ r ∈ R, Odd (hammingDist x r))
    (hSepM : ∀ r ∈ M, ∀ y ∈ L, 2 ≤ hammingDist r y)
    (hSepR : ∀ r ∈ R, 2 ≤ hammingDist x r)
    (hDegree : neighborCount M x ≤ 3) :
    slack {x} M + slack L R ≤ 27 := by
  obtain ⟨K, hKmap⟩ := exists_shellCoordinates x L hCross
  have hKcard : K.card = 3 := by rw [← card_map (shellWord x), hKmap, hL]
  have hK : K.Nonempty := card_pos.mp (by omega)

  -- The singleton side can use three neighbours and at most one agreement pair.
  let Near := M.filter (fun r => hammingDist x r = 1)
  let Far := M.filter (fun r => ¬ hammingDist x r = 1)
  have hNearCard : Near.card ≤ 3 := hDegree
  have hAwayCard : ((univ : Finset (Fin 5)) \ K).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin, hKcard]
  have hFarCard : Far.card ≤ 1 := by
    calc
      _ ≤ Nat.choose ((univ : Finset (Fin 5)) \ K).card 2 := by
        apply card_of_agreement_pairs_le x
        intro r hr
        obtain ⟨hMr, hfar⟩ := mem_filter.mp hr
        rcases separated_opposite_cases x r hK (hOddM r hMr)
            (fun y hy => hSepM r hMr y (hKmap ▸ hy)) with hn | hp
        · have hsum := card_agreement_add_hammingDist x r
          exact (hfar (by omega)).elim
        · exact hp
      _ = 1 := by rw [hAwayCard] <;> decide
  have hNearSlack : slack {x} Near ≤ Near.card * 2 := by
    apply slack_le_card_mul
    intro r hr
    have ha := (hammingDist_comm r x).trans (mem_filter.mp hr).2
    simp [neighborCount, filter_singleton, ha]
  have hFarSlack : slack {x} Far ≤ Far.card * 3 :=
    slack_le_card_mul _ _ _ fun _ _ => Nat.sub_le _ _
  have hsplit : slack {x} Near + slack {x} Far = slack {x} M :=
    sum_filter_add_sum_filter_not M (fun r => hammingDist x r = 1) _

  -- The majority is bounded by the full layer of ten pairs. Each of the
  -- three chosen points meets four pairs, and the antipode has zero slack.
  let T := agreementLayer x 2
  have hTcard : T.card = 10 := by simp only [T, card_agreementLayer]; decide
  have hLsub : L ⊆ agreementLayer x 1 := by
    intro y hy
    apply (mem_agreementLayer x y 1).mpr
    have h := card_agreement_add_hammingDist x y
    have hd := hCross y hy
    omega
  have hTcap : ∀ r ∈ T, neighborCount L r ≤ 3 := by
    intro r hr
    have hPair := (mem_agreementLayer x r 2).mp hr
    have hd : neighborCount L r ≤ neighborCount (agreementLayer x 1) r :=
      card_le_card (filter_subset_filter (p := fun y => hammingDist r y = 1) hLsub)
    rw [neighborCount_agreementLayer_one hPair] at hd
    omega
  have hTcount : (∑ y ∈ L, neighborCount T y) = L.card * 4 := by
    apply sum_const_nat
    intro y hy
    have hy1 := (mem_agreementLayer x y 1).mp (hLsub hy)
    have h := neighborCount_layer_succ x y 2 (by omega)
    rw [hy1] at h
    exact h
  have hTSlack := slack_add_incidence L T hTcap
  rw [hTcount, hL, hTcard] at hTSlack
  have hRSlack : slack L R ≤ slack L T := by
    have hfilter : slack L (R.filter (fun r => r ∈ T)) = slack L R := by
      unfold slack
      apply sum_filter_of_ne
      intro r hr hne
      rcases odd_agreement_cases x r (hOddR r hr) with hz | hp | hn
      · have hall : ∀ y ∈ L, hammingDist r y = 1 := fun y hy =>
          adjacent_of_agreement_empty hz ((mem_agreementLayer x y 1).mp (hLsub hy))
        exact (hne (by rw [neighborCount, filter_eq_self.mpr hall, hL] <;> decide)).elim
      · exact (mem_agreementLayer x r 2).mpr hp
      · have hsum := card_agreement_add_hammingDist x r
        have hd := hSepR r hr
        omega
    rw [← hfilter]
    unfold slack
    exact sum_le_sum_of_subset fun r hr => (mem_filter.mp hr).2
  omega

-- With two chosen points on each side, the distance-four constraint forces
-- the two singleton agreement coordinates on the far side to be precisely
-- the two coordinates on which the near chosen points differ.
private theorem two_two_one_side (C D M : Finset Q5)
    (hC : C.card = 2) (hD : D.card = 2)
    (hCross : ∀ u ∈ C, ∀ v ∈ D, hammingDist u v = 4)
    (hOdd : ∀ u ∈ C, ∀ r ∈ M, Odd (hammingDist u r))
    (hSep : ∀ r ∈ M, ∀ v ∈ D, 2 ≤ hammingDist r v) :
    slack C M ≤ 14 := by
  obtain ⟨x, z, hxz, rfl⟩ := card_eq_two.mp hC
  have hx : x ∈ ({x, z} : Finset Q5) := by simp
  have hz : z ∈ ({x, z} : Finset Q5) := by simp
  obtain ⟨K, hKmap⟩ := exists_shellCoordinates x D (hCross x hx)
  have hKcard : K.card = 2 := by rw [← card_map (shellWord x), hKmap, hD]
  have hK : K.Nonempty := card_pos.mp (by omega)
  let E := agreement x z
  have hEmax : E.card ≤ 4 := by
    have hsum := card_agreement_add_hammingDist x z
    have hpos : hammingDist x z ≠ 0 := fun h => hxz (hammingDist_eq_zero.mp h)
    change E.card + hammingDist x z = 5 at hsum
    omega
  have hcoordinates (i : Fin 5) (hi : i ∈ K) : E.card = 3 ∧ i ∉ E := by
    have hy : shellWord x i ∈ D := by
      rw [← hKmap]
      exact mem_map.mpr ⟨i, hi, rfl⟩
    have hc := card_symmDiff_add_twice_inter (agreement x z) (agreement x (shellWord x i))
    rw [← hammingDist_eq_card_symmDiff x, hCross z hz _ hy, agreement_shellWord,
      card_singleton] at hc
    change 4 + 2 * (E ∩ {i}).card = E.card + 1 at hc
    refine ⟨by omega, ?_⟩
    intro hiE
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr hiE), card_singleton] at hc
    omega
  obtain ⟨i, hi⟩ := hK
  have hEcard : E.card = 3 := (hcoordinates i hi).1
  have hEcomp : E = univ \ K := by
    apply eq_of_subset_of_card_le
    · intro j hj
      exact mem_sdiff.mpr ⟨mem_univ j, fun hjK => (hcoordinates j hjK).2 hj⟩
    · rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin, hKcard, hEcard]

  let T := agreementLayer x 4
  let Near := M.filter (fun r => r ∈ T)
  let Far := M.filter (fun r => ¬ r ∈ T)
  have hfar (r : Q5) (hr : r ∈ Far) :
      (agreement x r).card = 2 ∧ agreement x r ⊆ E := by
    obtain ⟨hrM, hrT⟩ := mem_filter.mp hr
    rcases separated_opposite_cases x r ⟨i, hi⟩ (hOdd x hx r hrM)
        (fun y hy => hSep r hrM y (hKmap ▸ hy)) with hn | hp
    · exact (hrT ((mem_agreementLayer x r 4).mpr hn)).elim
    · refine ⟨hp.1, ?_⟩
      rw [hEcomp]
      exact hp.2
  have hFarCard : Far.card ≤ 3 := by
    calc
      _ ≤ Nat.choose E.card 2 := card_of_agreement_pairs_le x Far E hfar
      _ = 3 := by rw [hEcard] <;> decide
  have hFarSlack : slack {x, z} Far ≤ Far.card * 2 := by
    apply slack_le_card_mul
    intro r hr
    have hp := hfar r hr
    have hd := (adjacent_iff_agreement_subset_succ x r z (by
      change (agreement x r).card + 1 = E.card
      omega)).mpr hp.2
    have hpos : 0 < neighborCount {x, z} r := by
      apply card_pos.mpr
      exact ⟨z, mem_filter.mpr ⟨hz, hd⟩⟩
    omega

  -- The five near words meet x five times and z twice.
  have hTcard : T.card = 5 := by simp only [T, card_agreementLayer]; decide
  have hTx : neighborCount T x = 5 := by
    have hall : ∀ r ∈ T, hammingDist x r = 1 := by
      intro r hr
      have hr4 := (mem_agreementLayer x r 4).mp hr
      have hsum := card_agreement_add_hammingDist x r
      omega
    rw [neighborCount, filter_eq_self.mpr hall, hTcard]
  have hTz : neighborCount T z = 2 := by
    have h := neighborCount_layer_succ x z 4 (by
      change E.card + 1 = 4
      omega)
    change neighborCount T z = 5 - E.card at h
    rw [hEcard] at h
    exact h
  have hTcap : ∀ r ∈ T, neighborCount {x, z} r ≤ 3 := by
    intro r _
    calc
      neighborCount {x, z} r ≤ ({x, z} : Finset Q5).card := card_filter_le _ _
      _ = 2 := card_pair_eq_two_iff.mpr hxz
      _ ≤ 3 := by decide
  have hTSlack := slack_add_incidence {x, z} T hTcap
  have hxnot : x ∉ ({z} : Finset Q5) := by simpa using hxz
  rw [sum_insert hxnot, sum_singleton, hTx, hTz, hTcard] at hTSlack
  have hNearSlack : slack {x, z} Near ≤ slack {x, z} T := by
    unfold slack
    exact sum_le_sum_of_subset fun r hr => (mem_filter.mp hr).2
  have hsplit : slack {x, z} Near + slack {x, z} Far = slack {x, z} M :=
    sum_filter_add_sum_filter_not M (fun r => r ∈ T) _
  omega

/-- Four chosen points in a mixed five-cube fibre leave total opposite-parity
transverse slack at most thirty. The two chosen banks are nonempty and at
cross distance four. Parity is stated as odd distance from each chosen point
to each opposite point. Cubicity is used at a singleton chosen point. -/
theorem four_mixed_slack_le_thirty (C D M R : Finset Q5)
    (hC : C.Nonempty) (hD : D.Nonempty) (hFour : C.card + D.card = 4)
    (hCross : ∀ u ∈ C, ∀ v ∈ D, hammingDist u v = 4)
    (hOdd : ∀ u ∈ C ∪ D, ∀ r ∈ M ∪ R, Odd (hammingDist u r))
    (hSep : ∀ u ∈ C ∪ M, ∀ v ∈ D ∪ R, 2 ≤ hammingDist u v)
    (hDegreeC : ∀ u ∈ C, neighborCount M u ≤ 3)
    (hDegreeD : ∀ v ∈ D, neighborCount R v ≤ 3) :
    (∑ r ∈ M, (3 - neighborCount C r)) +
      (∑ r ∈ R, (3 - neighborCount D r)) ≤ 30 := by
  change slack C M + slack D R ≤ 30
  have hCpos := card_pos.mpr hC
  have hDpos := card_pos.mpr hD
  by_cases hC1 : C.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hC1
    simp only [card_singleton] at hFour
    have hx : x ∈ ({x} : Finset Q5) := mem_singleton_self x
    have h := one_three_slack x D M R (by omega) (hCross x hx)
      (fun r hr => hOdd x (mem_union_left D hx) r (mem_union_left R hr))
      (fun r hr => hOdd x (mem_union_left D hx) r (mem_union_right M hr))
      (fun r hr y hy => hSep r (mem_union_right {x} hr) y (mem_union_left R hy))
      (fun r hr => hSep x (mem_union_left M hx) r (mem_union_right D hr))
      (hDegreeC x hx)
    omega
  · by_cases hD1 : D.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hD1
      simp only [card_singleton] at hFour
      have hx : x ∈ ({x} : Finset Q5) := mem_singleton_self x
      have h := one_three_slack x C R M (by omega)
        (fun y hy => (hammingDist_comm x y).trans (hCross y hy x hx))
        (fun r hr => hOdd x (mem_union_right C hx) r (mem_union_right M hr))
        (fun r hr => hOdd x (mem_union_right C hx) r (mem_union_left R hr))
        (fun r hr y hy => by
          rw [hammingDist_comm r y]
          exact hSep y (mem_union_left M hy) r (mem_union_right {x} hr))
        (fun r hr => by
          rw [hammingDist_comm x r]
          exact hSep r (mem_union_right C hr) x (mem_union_left R hx))
        (hDegreeD x hx)
      omega
    · have hLeft := two_two_one_side C D M (by omega) (by omega) hCross
        (fun u hu r hr => hOdd u (mem_union_left D hu) r (mem_union_left R hr))
        (fun r hr v hv => hSep r (mem_union_right C hr) v (mem_union_left R hv))
      have hRight := two_two_one_side D C R (by omega) (by omega)
        (fun v hv u hu => (hammingDist_comm v u).trans (hCross u hu v hv))
        (fun v hv r hr => hOdd v (mem_union_right C hv) r (mem_union_right M hr))
        (fun r hr u hu => by
          rw [hammingDist_comm r u]
          exact hSep u (mem_union_left M hu) r (mem_union_right D hr))
      omega

end Q9FourMixedSlack
