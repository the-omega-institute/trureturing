/- GID: D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual pair and triple counting in the high-fault Kneser strip. -/

import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Mutual counting for the high-fault strip of Kneser graphs

Identify the vertices of `K(n, 2)` with pairs of ground points. If a triple
contains two selected pairs, at most `r` selected pairs may avoid it.
The exact maximum is obtained by bounding the residual edges at a vertex of
maximum degree and constructing attaining stars and cliques.
-/

namespace D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting

open Finset

set_option autoImplicit false

private abbrev Edge (n : ℕ) := Kneser.Vertex n 2

private def Feasible {n : ℕ} (r : ℕ) (X : Finset (Edge n)) : Prop :=
  ∀ T : Finset (Fin n), T.card = 3 →
    2 ≤ (X.filter (fun e => e.val ⊆ T)).card →
    (X.filter (fun e => Disjoint e.val T)).card ≤ r

/-- Exact size of a mutual pair family on `n` points with residual cap `r`
in the strip `7 ≤ n` and `2 * r + 3 ≤ n`. -/
def mutualValue (n r : ℕ) : ℕ :=
  if r = 1 ∧ 7 ≤ n ∧ n ≤ 9 then 10
  else if r = 2 ∧ 7 ≤ n ∧ n ≤ 9 then 11
  else if r = 3 ∧ 9 ≤ n ∧ n ≤ 12 then 15
  else if r = 4 ∧ n = 11 then 16
  else if 2 * r + 5 ≤ n then n - 1 + r else n + r

private theorem feasible_mono {n r : ℕ} {X Y : Finset (Edge n)} (hYX : Y ⊆ X)
    (hX : Feasible r X) : Feasible r Y := by
  intro T hT ht
  exact (card_le_card (filter_subset_filter _ hYX)).trans
    (hX T hT (ht.trans (card_le_card (filter_subset_filter _ hYX))))

private theorem base_le_mutualValue (n r : ℕ) :
    (if 2 * r + 5 ≤ n then n - 1 + r else n + r) ≤ mutualValue n r := by
  unfold mutualValue
  split_ifs <;> omega

private theorem large_mutual_arithmetic (d N r : ℕ) (hN : 13 ≤ N)
    (hr : 2 * r + 4 ≤ N) (hd : d ≤ r + 3) (htr : N ≤ 3 * d - 2)
    (hsharp : d.choose 2 * (N - d) ≤
        (d - 1) * (N + r - d) + (d - 2) * min (N + r - d) (d.choose 2))
    (hweak : d.choose 2 * (N - d) ≤ (2 * d - 3) * (N + r - d)) : False := by
  have hd5 : 5 ≤ d := by omega
  have hdN : d ≤ N := by omega
  rcases eq_or_lt_of_le hd5 with rfl | hd5
  · change 10 * (N - 5) ≤ 4 * (N + r - 5) + 3 * min (N + r - 5) 10 at hsharp
    norm_num at htr
    have he : N = 13 := by omega
    have hr4 : r ≤ 4 := by omega
    subst N
    norm_num at hsharp
    have hm : min (13 + r - 5) 10 ≤ 10 := min_le_right _ _
    omega
  rcases eq_or_lt_of_le (show 6 ≤ d by omega) with rfl | hd6
  · change 15 * (N - 6) ≤ 9 * (N + r - 6) at hweak
    omega
  have hd7 : 7 ≤ d := hd6
  have hchoose : 2 * d.choose 2 = d * (d - 1) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd7
    subst d
    rw [show 7 + j = (6 + j) + 1 by omega, Nat.choose_succ_succ', Nat.choose_one_right,
      Nat.add_sub_cancel]
    have aux : ∀ a : ℕ, 2 * a.choose 2 + a = a * a := by
      intro a
      induction a with
      | zero => decide
      | succ a ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        nlinarith only [ih]
    nlinarith only [aux (6 + j)]
  have hc : (2 : ℤ) * (d.choose 2 : ℕ) = (d : ℤ) * ((d : ℤ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ d by omega)] using congrArg (fun x : ℕ => (x : ℤ)) hchoose
  have hw : (d.choose 2 : ℕ) * ((N : ℤ) - d) ≤
      (2 * (d : ℤ) - 3) * ((N : ℤ) + r - d) := by
    have h1 : 3 ≤ 2 * d := by omega
    have h2 : d ≤ N + r := by omega
    simpa only [Nat.cast_mul, Nat.cast_sub hdN, Nat.cast_sub h1, Nat.cast_sub h2,
      Nat.cast_add, Nat.cast_ofNat] using
      (Int.ofNat_le.mpr hweak)
  have hri : (0 : ℤ) ≤ (N : ℤ) - 4 - 2 * r := by omega
  have hNi : (0 : ℤ) ≤ (N : ℤ) - (2 * d - 2) := by omega
  let x : ℤ := (d : ℤ) - 7
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hxD : (d : ℤ) = x + 7 := by dsimp [x]; ring
  have hdpoly : 0 ≤ (d : ℤ)^2 - 7 * d + 9 := by
    rw [hxD]
    nlinarith only [sq_nonneg x, hx]
  have hprod := mul_nonneg hNi hdpoly
  have hprodR := mul_nonneg hri (show 0 ≤ 2 * (d : ℤ) - 3 by omega)
  have hpair : (d : ℤ) * ((d : ℤ) - 1) * ((N : ℤ) - d) ≤
      2 * (2 * (d : ℤ) - 3) * ((N : ℤ) + r - d) := by
    rw [← hc]
    nlinarith only [hw]
  have hresult : (2 * (d : ℤ) - 2) * ((d : ℤ)^2 - 7 * d + 9) ≤
      (d : ℤ)^3 - 5 * (d : ℤ)^2 - 2 * d + 12 := by
    nlinarith only [hprod, hprodR, hpair]
  have heq : (2 * (d : ℤ) - 2) * ((d : ℤ)^2 - 7 * d + 9) -
      ((d : ℤ)^3 - 5 * (d : ℤ)^2 - 2 * d + 12) = x^3 + 10 * x^2 + 27 * x + 12 := by
    rw [hxD]
    ring
  nlinarith only [hresult, heq, pow_nonneg hx 3, sq_nonneg x, hx]

/-- In orders below thirteen, the degree bounds leave one possible overfull
family. The incidence constraints reduce to linear inequalities at each
possible maximum degree. -/
private theorem small_mutual_arithmetic {n r d q : ℕ} (hn : 7 ≤ n) (hn' : n < 13)
    (hr : 2 * r + 3 ≤ n) (hd : 2 ≤ d) (hd' : d ≤ r + 3)
    (hq : q = mutualValue n r + 1) (htr : q - r ≤ 3 * d - 2)
    (hsharp : d.choose 2 * (q - r - d) ≤
      (d - 1) * (q - d) + (d - 2) * min (q - d) (d.choose 2)) :
    r = 2 ∧ q = 12 ∧ d = 4 := by
  have hd7 : d ≤ 7 := by omega
  have hmin : min (q - d) (d.choose 2) ≤ d.choose 2 := min_le_right _ _
  unfold mutualValue at hq
  interval_cases d <;> norm_num [Nat.choose_two_right] at hsharp hmin htr ⊢ <;>
    (split_ifs at hq <;> omega)

section Counting

variable {n r : ℕ} {X : Finset (Edge n)}

private def edge (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨{u, v}, by simp [h]⟩

@[simp] private theorem edge_val (u v : Fin n) (h : u ≠ v) :
    (edge u v h).val = {u, v} := rfl

private theorem other_endpoint {e : Edge n} {v : Fin n} (hv : v ∈ e.val) :
    ∃ w, w ≠ v ∧ e.val = {v, w} := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp e.property
  rw [he, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hab.symm, he⟩
  · exact ⟨a, hab, he.trans (pair_comm _ _)⟩

private def incident (X : Finset (Edge n)) (v : Fin n) := X.filter (fun e => v ∈ e.val)
private def residual (X : Finset (Edge n)) (v : Fin n) := X.filter (fun e => v ∉ e.val)

private def neighbors (X : Finset (Edge n)) (v : Fin n) : Finset (Fin n) :=
  (incident X v).biUnion (fun e => e.val.erase v)

@[simp] private theorem mem_incident {e : Edge n} {v : Fin n} :
    e ∈ incident X v ↔ e ∈ X ∧ v ∈ e.val := mem_filter

@[simp] private theorem mem_residual {e : Edge n} {v : Fin n} :
    e ∈ residual X v ↔ e ∈ X ∧ v ∉ e.val := mem_filter

private theorem mem_neighbors {v w : Fin n} :
    w ∈ neighbors X v ↔ w ≠ v ∧ ∃ e ∈ X, e.val = {v, w} := by
  simp only [neighbors, mem_biUnion, mem_incident, mem_erase]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, hwv, hw⟩
    refine ⟨hwv, e, he, (eq_of_subset_of_card_le ?_ (by simp [e.property, hwv.symm])).symm⟩
    simp [insert_subset_iff, hv, hw]
  · rintro ⟨hwv, e, he, hval⟩
    exact ⟨e, ⟨he, by simp [hval]⟩, hwv, by simp [hval]⟩

private theorem card_neighbors (X : Finset (Edge n)) (v : Fin n) :
    (neighbors X v).card = (incident X v).card := by
  symm
  rw [neighbors, card_biUnion]
  · rw [card_eq_sum_ones (s := incident X v)]
    apply sum_congr rfl
    intro e he
    simp [card_erase_of_mem (mem_incident.mp he).2, e.property]
  · intro e he f hf hef
    apply disjoint_left.mpr
    intro w hw hwf
    have hv := (mem_incident.mp he).2
    have hv' := (mem_incident.mp hf).2
    have hwe := mem_erase.mp hw
    have hwf' := mem_erase.mp hwf
    have aux {g : Edge n} (hvg : v ∈ g.val) (hwg : w ∈ g.val) : {v, w} = g.val :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hvg, hwg])
        (by simp [g.property, hwe.1.symm])
    exact hef (Subtype.ext ((aux hv hwe.2).symm.trans (aux hv' hwf'.2)))

private theorem degree_lt_order (X : Finset (Edge n)) (v : Fin n) :
    (incident X v).card < n := by
  have hsub : neighbors X v ⊆ (univ : Finset (Fin n)).erase v := by
    intro w hw
    simp [(mem_neighbors.mp hw).1]
  have h := card_le_card hsub
  rw [card_neighbors] at h
  simpa [card_erase_of_mem] using (show (incident X v).card < n by
    have hv := v.isLt
    simp [card_erase_of_mem] at h
    omega)

private theorem card_residual_add_incident (X : Finset (Edge n)) (v : Fin n) :
    (residual X v).card + (incident X v).card = X.card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (s := X) (fun e => v ∈ e.val)

private def inside (A : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter (fun e => e.val ⊆ A)

@[simp] private theorem mem_inside {e : Edge n} {A : Finset (Fin n)} :
    e ∈ inside A ↔ e.val ⊆ A := by simp [inside]

private theorem inside_map (A : Finset (Fin n)) :
    (inside A).map ⟨Subtype.val, Subtype.val_injective⟩ = A.powersetCard 2 := by
  ext e
  simp only [mem_map, mem_inside, Function.Embedding.coeFn_mk, mem_powersetCard]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, f.property⟩
  · exact fun ⟨he, hc⟩ => ⟨⟨e, hc⟩, he, rfl⟩

private theorem card_inside (A : Finset (Fin n)) : (inside A).card = A.card.choose 2 := by
  rw [← card_powersetCard, ← inside_map, card_map]

private def hits (X : Finset (Edge n)) (T : Finset (Fin n)) :=
  X.filter (fun e => ¬ Disjoint e.val T)

private theorem hits_add_outside (X : Finset (Edge n)) (T : Finset (Fin n)) :
    (hits X T).card + (X.filter (fun e => Disjoint e.val T)).card = X.card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (s := X) (fun e : Edge n => Disjoint e.val T)

private theorem wedge_active {v a b : Fin n} (ha : a ∈ neighbors X v)
    (hb : b ∈ neighbors X v) (hab : a ≠ b) :
    (insert v ({a, b} : Finset (Fin n))).card = 3 ∧
    2 ≤ (X.filter (fun e => e.val ⊆ {v, a, b})).card := by
  obtain ⟨hav, e, he, hea⟩ := mem_neighbors.mp ha
  obtain ⟨hbv, f, hf, hfb⟩ := mem_neighbors.mp hb
  refine ⟨by simp [hav.symm, hbv.symm, hab], ?_⟩
  have hef : e ≠ f := by
    intro h
    have hmem : a ∈ f.val := by rw [← h, hea]; simp
    rw [hfb, mem_insert, mem_singleton] at hmem
    exact hmem.elim hav hab
  have hsub : ({e, f} : Finset (Edge n)) ⊆ X.filter (fun e => e.val ⊆ {v, a, b}) := by
    simp [insert_subset_iff, he, hf, hea, hfb]
  simpa [hef] using card_le_card hsub

private theorem wedge_exists {X : Finset (Edge n)} (h : n < 2 * X.card) :
    ∃ v a b, a ∈ neighbors X v ∧ b ∈ neighbors X v ∧ a ≠ b := by
  by_contra! hex
  have hp : (X : Set (Edge n)).PairwiseDisjoint (fun e => e.val) := by
    intro e he f hf hef
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a, hav, hea⟩ := other_endpoint hv
    obtain ⟨b, hbv, hfb⟩ := other_endpoint hv'
    have heq := hex v a b (mem_neighbors.mpr ⟨hav, e, he, hea⟩)
      (mem_neighbors.mpr ⟨hbv, f, hf, hfb⟩)
    exact hef (Subtype.ext (hea.trans (heq ▸ hfb.symm)))
  have hC := card_biUnion hp
  simp [show ∀ e : Edge n, e.val.card = 2 from fun e => e.property] at hC
  have hu : (X.biUnion (fun e => e.val)).card ≤ n := by
    simpa using card_le_card (subset_univ (X.biUnion (fun e => e.val)))
  omega

private theorem wedge_degree_bound (hX : Feasible r X) {d : ℕ}
    (hdegree : ∀ v, (incident X v).card ≤ d) (hn : n < 2 * X.card) :
    X.card - r ≤ 3 * d - 2 := by
  obtain ⟨v, a, b, ha, hb, hab⟩ := wedge_exists hn
  obtain ⟨hcard, hactive⟩ := wedge_active ha hb hab
  obtain ⟨_, e, he, hea⟩ := mem_neighbors.mp ha
  obtain ⟨_, f, hf, hfb⟩ := mem_neighbors.mp hb
  have hea' : e ∈ incident X a := mem_incident.mpr ⟨he, by simp [hea]⟩
  have hfb' : f ∈ incident X b := mem_incident.mpr ⟨hf, by simp [hfb]⟩
  have hsub : hits X {v, a, b} ⊆
      incident X v ∪ ((incident X a).erase e ∪ (incident X b).erase f) := by
    intro g hg
    have ⟨hgX, hgT⟩ := mem_filter.mp hg
    obtain ⟨z, hzg, hzt⟩ := Finset.not_disjoint_iff.mp hgT
    simp only [mem_insert, mem_singleton] at hzt
    rcases hzt with rfl | rfl | rfl
    · exact mem_union_left _ (mem_incident.mpr ⟨hgX, hzg⟩)
    · by_cases hge : g = e
      · exact mem_union_left _ (mem_incident.mpr ⟨hgX, by simp [hge, hea]⟩)
      · exact mem_union_right _
          (mem_union_left _ (mem_erase.mpr ⟨hge, mem_incident.mpr ⟨hgX, hzg⟩⟩))
    · by_cases hgf : g = f
      · exact mem_union_left _ (mem_incident.mpr ⟨hgX, by simp [hgf, hfb]⟩)
      · exact mem_union_right _
          (mem_union_right _ (mem_erase.mpr ⟨hgf, mem_incident.mpr ⟨hgX, hzg⟩⟩))
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have he' := card_union_le ((incident X a).erase e) ((incident X b).erase f)
  rw [card_erase_of_mem hea', card_erase_of_mem hfb'] at he'
  have hpa := hX {v, a, b} hcard hactive
  have hcards := hits_add_outside X {v, a, b}
  have hposA := card_pos.mpr ⟨e, hea'⟩
  have hposB := card_pos.mpr ⟨f, hfb'⟩
  have hv := hdegree v
  have ha' := hdegree a
  have hb' := hdegree b
  omega

private theorem outside_insert (X : Finset (Edge n)) (v : Fin n) (P : Finset (Fin n)) :
    X.filter (fun e => Disjoint e.val (insert v P)) =
      (residual X v).filter (fun e => Disjoint e.val P) := by
  ext e
  simp only [mem_filter, mem_residual, disjoint_insert_right]
  tauto

private theorem pair_hits_bound (A : Finset (Fin n)) {e : Edge n} (hd : 2 ≤ A.card) :
    ((A.powersetCard 2).filter (fun P => ¬Disjoint e.val P)).card ≤
      (if Disjoint e.val A then 0 else A.card - 1) +
      (if e.val ⊆ A then A.card - 2 else 0) := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp e.property
  let S (x : Fin n) := (A.powersetCard 2).filter (fun P => x ∈ P)
  have hS (x : Fin n) : (S x).card = if x ∈ A then A.card - 1 else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, ite_true, S]
      simpa [singleton_subset_iff] using
        (card_filter_powersetCard_subset ({x} : Finset (Fin n)) A 2
          (singleton_subset_iff.mpr hx) (by simp))
    · rw [ite_eq_right hx]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hPA, hPx⟩ := mem_filter.mp hP
      exact hx ((mem_powersetCard.mp hPA).1 hPx)
  have hU : (A.powersetCard 2).filter (fun P => ¬Disjoint e.val P) = S a ∪ S b := by
    ext P
    simp [S, he, disjoint_insert_left]
    tauto
  rw [hU]
  have hcard := card_union_add_card_inter (S a) (S b)
  rw [hS, hS] at hcard
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · have hi : {a, b} ∈ S a ∩ S b := by
      simp [S, insert_subset_iff, ha, hb, hab]
    have hp := card_pos.mpr ⟨_, hi⟩
    simp [he, ha, hb, disjoint_insert_left, insert_subset_iff] at hcard ⊢
    omega
  · simp [he, ha, hb, disjoint_insert_left, insert_subset_iff] at hcard ⊢
    omega
  · simp [he, ha, hb, disjoint_insert_left, insert_subset_iff] at hcard ⊢
    omega
  · have h := card_union_le (S a) (S b)
    rw [hS, hS, ite_eq_right ha, ite_eq_right hb] at h
    exact h.trans (Nat.zero_le _)

/-- Count incidences between pairs of neighbors of `v` and residual edges.
Every neighbor pair forms an active triple with `v`. A residual edge meeting
the neighborhood accounts for at most `d - 1` incidences, plus `d - 2`
when both of its endpoints are neighbors. -/
private theorem paired_neighbor_count (hX : Feasible r X) (v : Fin n)
    (hd : 2 ≤ (incident X v).card) :
    let A := neighbors X v
    let R := residual X v
    let d := (incident X v).card
    d.choose 2 * (X.card - r - d) ≤
      (d - 1) * (hits R A).card + (d - 2) * (R.filter (fun e => e.val ⊆ A)).card := by
  dsimp only
  set A := neighbors X v
  set R := residual X v
  set d := (incident X v).card
  have hA : A.card = d := card_neighbors X v
  let P := A.powersetCard 2
  let rel (p : Finset (Fin n)) (e : Edge n) := ¬Disjoint e.val p
  have hlower : ∀ p ∈ P, X.card - r - d ≤ (R.bipartiteAbove rel p).card := by
    intro p hp
    obtain ⟨hpa, hpc⟩ := mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hpc
    have ha := hpa (show a ∈ ({a, b} : Finset (Fin n)) by simp)
    have hb := hpa (show b ∈ ({a, b} : Finset (Fin n)) by simp)
    obtain ⟨hcard, hactive⟩ := wedge_active ha hb hab
    have h := hX _ hcard hactive
    rw [outside_insert] at h
    change (R.filter (fun e => Disjoint e.val {a, b})).card ≤ r at h
    have hs := hits_add_outside R {a, b}
    have hc := card_residual_add_incident X v
    change X.card - r - d ≤ (hits R {a, b}).card
    change R.card + d = X.card at hc
    omega
  have hs : P.card * (X.card - r - d) ≤ ∑ p ∈ P, (R.bipartiteAbove rel p).card := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using P.card_nsmul_le_sum _ _ hlower
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hs
  have hu : ∑ e ∈ R, (P.bipartiteBelow rel e).card ≤
      ∑ e ∈ R, ((if ¬Disjoint e.val A then d - 1 else 0) +
        if e.val ⊆ A then d - 2 else 0) := by
    apply sum_le_sum
    intro e _
    have h := pair_hits_bound A (e := e) (hA ▸ hd)
    change ((A.powersetCard 2).filter (fun p => ¬Disjoint e.val p)).card ≤ _
    rw [hA] at h
    by_cases hD : Disjoint e.val A <;> simpa [hD] using h
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at hu
  simp only [nsmul_eq_mul] at hu
  change _ ≤ (hits R A).card * (d - 1) +
    (R.filter (fun e => e.val ⊆ A)).card * (d - 2) at hu
  have hP : P.card = d.choose 2 := by simp [P, hA]
  rw [hP] at hs
  simpa only [mul_comm] using hs.trans hu

private theorem paired_neighbor_inequalities (hX : Feasible r X) (v : Fin n)
    {d : ℕ} (hdeg : (incident X v).card = d) (hd : 2 ≤ d) :
    d.choose 2 * (X.card - r - d) ≤ (d - 1) * (X.card - d) +
        (d - 2) * min (X.card - d) (d.choose 2) ∧
    d.choose 2 * (X.card - r - d) ≤ (2 * d - 3) * (X.card - d) := by
  have hc := paired_neighbor_count hX v (hdeg ▸ hd)
  dsimp only at hc
  rw [hdeg] at hc
  have hRA : (residual X v).card = X.card - d := by
    have h := card_residual_add_incident X v
    omega
  have hhit : (hits (residual X v) (neighbors X v)).card ≤ X.card - d := by
    rw [← hRA]
    exact card_filter_le _ _
  have hboth : ((residual X v).filter (fun e => e.val ⊆ neighbors X v)).card ≤
      min (X.card - d) (d.choose 2) := by
    apply le_min
    · rw [← hRA]
      exact card_filter_le _ _
    · rw [← hdeg, ← card_neighbors X v, ← card_inside]
      exact card_le_card (fun e he => mem_inside.mpr (mem_filter.mp he).2)
  have hs := hc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hhit) (Nat.mul_le_mul_left _ hboth))
  refine ⟨hs, hs.trans ?_⟩
  have hcoef : d - 1 + (d - 2) = 2 * d - 3 := by omega
  rw [← hcoef, Nat.add_mul]
  gcongr
  exact min_le_left _ _

private theorem active_contains_large_center (hX : Feasible r X) {v : Fin n}
    (hd : r + 4 ≤ (incident X v).card) {T : Finset (Fin n)}
    (hT : T.card = 3) (ha : 2 ≤ (X.filter (fun e => e.val ⊆ T)).card) : v ∈ T := by
  by_contra hv
  have ht : neighbors (hits X T) v ⊆ T := by
    intro w hw
    obtain ⟨_, e, he, hev⟩ := mem_neighbors.mp hw
    have he' := (mem_filter.mp he).2
    rw [hev, disjoint_insert_left] at he'
    simpa [hv] using he'
  have hsub : incident X v ⊆
      incident (hits X T) v ∪ X.filter (fun e => Disjoint e.val T) := by
    intro e he
    have ⟨hx, hv'⟩ := mem_incident.mp he
    by_cases hD : Disjoint e.val T
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hD⟩)
    · exact mem_union_left _ (mem_incident.mpr ⟨mem_filter.mpr ⟨hx, hD⟩, hv'⟩)
  have hH := card_le_card ht
  rw [card_neighbors, hT] at hH
  have hbound := (card_le_card hsub).trans (card_union_le _ _)
  have hr := hX T hT ha
  omega

private theorem residual_matching (hX : Feasible r X) {v : Fin n}
    (hd : r + 4 ≤ (incident X v).card) :
    (residual X v : Set (Edge n)).PairwiseDisjoint (fun e => e.val) := by
  intro e he f hf hne
  by_contra hD
  obtain ⟨z, hze, hzf⟩ := Finset.not_disjoint_iff.mp hD
  obtain ⟨a, haz, hea⟩ := other_endpoint hze
  obtain ⟨b, hbz, hfb⟩ := other_endpoint hzf
  have hab : a ≠ b := fun h => hne (Subtype.ext (hea.trans (h ▸ hfb.symm)))
  have ha := (mem_neighbors (X := residual X v)).mpr ⟨haz, e, he, hea⟩
  have hb := (mem_neighbors (X := residual X v)).mpr ⟨hbz, f, hf, hfb⟩
  have ⟨hT, hact⟩ := wedge_active ha hb hab
  have hsubset : residual X v ⊆ X := filter_subset _ _
  have hact' := hact.trans (card_le_card (filter_subset_filter _ hsubset))
  have hV := active_contains_large_center hX hd hT hact'
  have hvE := (mem_residual.mp he).2
  have hvF := (mem_residual.mp hf).2
  simp only [hea, hfb, mem_insert, mem_singleton, not_or] at hvE hvF
  simp [hvE.1, hvE.2, hvF.2] at hV

private theorem matching_degree {M : Finset (Edge n)}
    (hm : (M : Set (Edge n)).PairwiseDisjoint (fun e => e.val)) (v : Fin n) :
    (incident M v).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨heM, hev⟩ := mem_incident.mp he
  obtain ⟨hfM, hfv⟩ := mem_incident.mp hf
  by_contra hne
  exact disjoint_left.mp (hm heM hfM hne) hev hfv

private theorem hits_pair (M : Finset (Edge n)) (a b : Fin n) :
    hits M {a, b} = incident M a ∪ incident M b := by
  ext e
  simp [hits, disjoint_insert_right]
  tauto

/-- All active triples contain a large center. Its residual edges form a
matching, and each pair of center neighbors meets enough matching edges to
bound the size of that matching. -/
private theorem large_center_bound (hX : Feasible r X) {v : Fin n}
    (hd : r + 4 ≤ (incident X v).card) :
    X.card ≤ n + r ∧ (2 * r + 5 ≤ n → X.card ≤ n - 1 + r) := by
  let A := neighbors X v
  let M := residual X v
  have hA : A.card = (incident X v).card := card_neighbors X v
  have hdA : r + 4 ≤ A.card := by omega
  have hM : (M : Set (Edge n)).PairwiseDisjoint (fun e => e.val) := residual_matching hX hd
  have hdegM := matching_degree hM
  have hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      M.card ≤ r + (incident M a ∪ incident M b).card := by
    intro a ha b hb hab
    have ⟨ht, ha⟩ := wedge_active ha hb hab
    have h := hX _ ht ha
    rw [outside_insert] at h
    change (M.filter (fun e => Disjoint e.val {a, b})).card ≤ r at h
    have hc := hits_add_outside M {a, b}
    rw [hits_pair] at hc
    omega
  have ex_pair {a : Fin n} (ha : a ∈ A) : ∃ b ∈ A, a ≠ b := by
    have h := card_erase_of_mem ha
    have hpos : 0 < (A.erase a).card := by omega
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1.symm⟩
  have hbound : M.card ≤ r + 1 := by
    by_contra! hbig
    have hall : ∀ a ∈ A, (incident M a).Nonempty := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := ex_pair ha
      have h := hpair a ha b hb hab
      have hu := card_union_le (incident M a) (incident M b)
      have hb' := hdegM b
      exact card_pos.mp (by omega)
    have htwo : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        2 ≤ (incident M a ∪ incident M b).card := by
      intro a ha b hb hab
      have h := hpair a ha b hb hab
      omega
    have hcount : A.card ≤ M.card := by
      classical
      have hmpos : 0 < M.card := by omega
      let fallback := (card_pos.mp hmpos).choose
      let f (a : Fin n) : Edge n := if ha : a ∈ A then (hall a ha).choose else fallback
      have hdef : ∀ a (ha : a ∈ A), f a ∈ incident M a := by
        intro a ha
        simpa [f, ha] using (hall a ha).choose_spec
      apply card_le_card_of_injOn f
      · intro a ha
        exact (mem_incident.mp (hdef a ha)).1
      · intro a ha b hb h
        by_contra hab
        have hIa := card_le_one.mp (hdegM a)
        have hIb := card_le_one.mp (hdegM b)
        have hs : incident M a ∪ incident M b ⊆ {f a} := by
          intro e he
          rw [mem_singleton]
          rcases mem_union.mp he with he | he
          · exact hIa e he (f a) (hdef a ha)
          · exact (hIb e he (f b) (hdef b hb)).trans h.symm
        have hc : (incident M a ∪ incident M b).card ≤ 1 := by
          simpa using card_le_card hs
        have ht := htwo a ha b hb hab
        omega
    have hpos : 0 < A.card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨b, hb, hab⟩ := ex_pair ha
    have hp := hpair a ha b hb hab
    have hu := card_union_le (incident M a) (incident M b)
    have ha' := hdegM a
    have hb' := hdegM b
    omega
  have hsplit : M.card + A.card = X.card := by
    rw [hA]
    exact card_residual_add_incident X v
  have hn := degree_lt_order X v
  refine ⟨by omega, ?_⟩
  intro hn'
  by_contra! hq
  have hcard : A.card = n - 1 := by omega
  have hmcard : M.card = r + 1 := by omega
  let U := M.biUnion (fun e => e.val)
  have hU : U.card ≤ 2 * M.card := calc
    _ ≤ ∑ e ∈ M, e.val.card := card_biUnion_le
    _ = _ := by simp [show ∀ e : Edge n, e.val.card = 2 from fun e => e.property, mul_comm]
  have hab : 2 ≤ (A \ U).card := by
    have h := le_card_sdiff U A
    omega
  obtain ⟨P, hPA, hP⟩ := le_card_iff_exists_subset_card.mp hab
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP
  have ha := mem_sdiff.mp (hPA (show a ∈ ({a, b} : Finset (Fin n)) by simp))
  have hb := mem_sdiff.mp (hPA (show b ∈ ({a, b} : Finset (Fin n)) by simp))
  have hz {z : Fin n} (hz : z ∉ U) : incident M z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hz (mem_biUnion.mpr ⟨e, (mem_incident.mp he).1, (mem_incident.mp he).2⟩)
  have h := hpair a ha.1 b hb.1 hab
  simp [hz ha.2, hz hb.2, hmcard] at h

private theorem clique_degree (A : Finset (Fin n)) {a : Fin n} (ha : a ∈ A) :
    (incident (inside A) a).card = A.card - 1 := by
  rw [← card_neighbors]
  have heq : neighbors (inside A) a = A.erase a := by
    ext b
    rw [mem_neighbors, mem_erase]
    constructor
    · rintro ⟨hba, e, he, hab⟩
      exact ⟨hba, mem_inside.mp he (by simp [hab])⟩
    · rintro ⟨hba, hb⟩
      refine ⟨hba, edge a b hba.symm, ?_, rfl⟩
      simp [insert_subset_iff, ha, hb]
  rw [heq, card_erase_of_mem ha]

/-- In the remaining arithmetic case, equality in the incidence bound forces
all six edges among the four neighbors. Each neighbor has degree four with its
edge to the center, so no other residual edge can meet the neighborhood. -/
private theorem saturated_neighborhood (hX : Feasible 2 X) (v : Fin n) (hq : X.card = 12)
    (hdeg : (incident X v).card = 4) (hmax : ∀ a, (incident X a).card ≤ 4) : False := by
  let A := neighbors X v
  let R := residual X v
  let I := R.filter (fun e => e.val ⊆ A)
  let H := hits R A
  have hA : A.card = 4 := (card_neighbors X v).trans hdeg
  have hR : R.card = 8 := by
    have hs := card_residual_add_incident X v
    change R.card + (incident X v).card = X.card at hs
    omega
  have hI : I ⊆ inside A := fun e he => mem_inside.mpr (mem_filter.mp he).2
  have hC : (inside A).card = 6 := by rw [card_inside, hA]; decide
  have hIcard := card_le_card hI
  have hHR : H.card ≤ R.card := card_filter_le _ _
  have hcnt := paired_neighbor_count hX v (by omega)
  dsimp only at hcnt
  rw [hdeg, hq] at hcnt
  change 36 ≤ 3 * H.card + 2 * I.card at hcnt
  have heq : I = inside A := eq_of_subset_of_card_le hI (by omega)
  have hclique : inside A ⊆ R := by
    rw [← heq]
    exact filter_subset _ _
  have hsub : H ⊆ inside A := by
    intro e he
    obtain ⟨heR, hhit⟩ := mem_filter.mp he
    obtain ⟨a, hae, haA⟩ := Finset.not_disjoint_iff.mp hhit
    obtain ⟨_, f, hfX, hfa⟩ := mem_neighbors.mp haA
    have hfnot : f ∉ incident (inside A) a := by
      intro hf
      have hvA := mem_inside.mp (mem_incident.mp hf).1 (show v ∈ f.val by simp [hfa])
      exact (mem_neighbors.mp hvA).1 rfl
    let S := insert f (incident (inside A) a)
    have hS : S.card = 4 := by
      rw [card_insert_of_notMem hfnot, clique_degree A haA, hA]
    have hSsub : S ⊆ incident X a := by
      apply insert_subset_iff.mpr
      refine ⟨mem_incident.mpr ⟨hfX, by simp [hfa]⟩, ?_⟩
      intro g hg
      obtain ⟨hgI, hga⟩ := mem_incident.mp hg
      exact mem_incident.mpr ⟨(mem_residual.mp (hclique hgI)).1, hga⟩
    have hS' := eq_of_subset_of_card_le hSsub (hS ▸ hmax a)
    have heS := (hS'.symm.subset) (mem_incident.mpr ⟨(mem_residual.mp heR).1, hae⟩)
    rcases mem_insert.mp heS with heq' | he'
    · exact False.elim ((mem_residual.mp heR).2 (by simp [heq', hfa]))
    · exact (mem_incident.mp he').1
  have hf := card_le_card hsub
  omega

private theorem mutual_upper {n r : ℕ} (hn : 7 ≤ n) (hr : 2 * r + 3 ≤ n)
    (X : Finset (Edge n)) (hX : Feasible r X) : X.card ≤ mutualValue n r := by
  by_contra! hbig
  obtain ⟨Y, hYX, hYq⟩ := le_card_iff_exists_subset_card.mp
    (show mutualValue n r + 1 ≤ X.card by omega)
  have hY := feasible_mono hYX hX
  have hbase := base_le_mutualValue n r
  have hN : n ≤ Y.card - r := by split_ifs at hbase <;> omega
  have hNr : 2 * r + 4 ≤ Y.card - r := by split_ifs at hbase <;> omega
  have hlarge : n < 2 * Y.card := by omega
  have hmaxex : ∃ v : Fin n, ∀ w : Fin n, (incident Y w).card ≤ (incident Y v).card := by
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨v, _, hv⟩ := exists_max_image univ (fun v => (incident Y v).card) hne
    exact ⟨v, fun w => hv w (mem_univ _)⟩
  obtain ⟨v, hv⟩ := hmaxex
  let d := (incident Y v).card
  have hmax : ∀ w, (incident Y w).card ≤ d := hv
  by_cases hdhigh : r + 4 ≤ d
  · obtain ⟨h₁, h₂⟩ := large_center_bound hY hdhigh
    split_ifs at hbase with hc
    · have h := h₂ hc
      omega
    · omega
  have hd : d ≤ r + 3 := by omega
  obtain ⟨z, a, b, ha, hb, hab⟩ := wedge_exists hlarge
  have hdmin : 2 ≤ d := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ neighbors Y z :=
      insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
    have h := card_le_card hsub
    have hz := hv z
    rw [card_neighbors] at h
    simp [hab] at h
    exact h.trans hz
  have htr := wedge_degree_bound hY hmax hlarge
  obtain ⟨hsharp, hweak⟩ := paired_neighbor_inequalities hY v rfl hdmin
  by_cases h13 : 13 ≤ n
  · have hq : Y.card - r + r = Y.card := by omega
    exact large_mutual_arithmetic d (Y.card - r) r (by omega) hNr hd htr
      (by simpa only [hq] using hsharp) (by simpa only [hq] using hweak)
  · obtain ⟨rfl, hq, hd4⟩ := small_mutual_arithmetic hn (by omega) hr hdmin hd hYq htr hsharp
    exact saturated_neighborhood hY v hq hd4 (fun w => hd4 ▸ hmax w)

end Counting

section Constructions

variable {n r : ℕ}

private theorem card_edge_support (M : Finset (Edge n))
    (hM : (M : Set (Edge n)).PairwiseDisjoint (fun e => e.val)) :
    (M.biUnion (fun e => e.val)).card = 2 * M.card := by
  rw [card_biUnion hM]
  simp [show ∀ e : Edge n, e.val.card = 2 from fun e => e.property, mul_comm]

private theorem exists_matching (S : Finset (Fin n)) (m : ℕ) (h : 2 * m ≤ S.card) :
    ∃ M : Finset (Edge n), M.card = m ∧
      (∀ e ∈ M, e.val ⊆ S) ∧
      (M : Set (Edge n)).PairwiseDisjoint (fun e => e.val) := by
  induction m generalizing S with
  | zero =>
    exact ⟨∅, rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨P, hPS, hP⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ S.card by omega)
    let e : Edge n := ⟨P, hP⟩
    have hS := card_sdiff_of_subset hPS
    obtain ⟨M, hM, hsub, hdis⟩ := ih (S \ P) (by omega)
    have hd : ∀ f ∈ M, Disjoint e.val f.val := by
      intro f hf
      refine disjoint_left.mpr fun x hx hx' => ?_
      exact (mem_sdiff.mp (hsub f hf hx')).2 hx
    have he : e ∉ M := by
      intro he
      have h0 := disjoint_self.mp (hd e he)
      change P = ∅ at h0
      simp [h0] at hP
    refine ⟨insert e M, by rw [card_insert_of_notMem he, hM], ?_, ?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact hPS
      · exact (hsub f hf).trans sdiff_subset
    · intro f hf g hg hfg
      simp only [mem_coe, mem_insert] at hf hg
      rcases hf with rfl | hf <;> rcases hg with rfl | hg
      · exact (hfg rfl).elim
      · exact hd _ hg
      · exact (hd _ hf).symm
      · exact hdis hf hg hfg

private theorem no_two_disjoint_inside_triple {e f : Edge n} {T : Finset (Fin n)}
    (hT : T.card = 3) (he : e.val ⊆ T) (hf : f.val ⊆ T) :
    ¬Disjoint e.val f.val := by
  intro hd
  have hc := card_le_card (union_subset he hf)
  rw [card_union_of_disjoint hd, e.property, f.property, hT] at hc
  omega

private theorem matching_inside_small {M : Finset (Edge n)}
    (hM : (M : Set (Edge n)).PairwiseDisjoint (fun e => e.val))
    {T : Finset (Fin n)} (hT : T.card = 3) :
    (M.filter (fun e => e.val ⊆ T)).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  by_contra hne
  obtain ⟨heM, heT⟩ := mem_filter.mp he
  obtain ⟨hfM, hfT⟩ := mem_filter.mp hf
  exact no_two_disjoint_inside_triple hT heT hfT (hM heM hfM hne)

private theorem exists_star_matching (hn : 0 < n) (m r : ℕ) (hm : 2 * m ≤ n - 1)
    (hfeas : m ≤ r ∨ (m = r + 1 ∧ n - 1 ≤ 2 * m + 1)) :
    ∃ X : Finset (Edge n), X.card = n - 1 + m ∧ Feasible r X := by
  let v : Fin n := ⟨0, hn⟩
  let S := (univ : Finset (Fin n)).erase v
  let C := incident (inside (univ : Finset (Fin n))) v
  have hS : S.card = n - 1 := by simp [S, card_erase_of_mem]
  have hC : C.card = n - 1 := by simpa [C] using clique_degree univ (mem_univ v)
  obtain ⟨M, hM, hMS, hpair⟩ := exists_matching S m (by omega)
  have hdis : Disjoint C M := by
    apply disjoint_left.mpr
    intro e heC heM
    exact (mem_erase.mp (hMS e heM (mem_incident.mp heC).2)).1 rfl
  refine ⟨C ∪ M, by rw [card_union_of_disjoint hdis, hC, hM], ?_⟩
  intro T hT ha
  have hvT : v ∈ T := by
    by_contra hvT
    have hsub : ((C ∪ M).filter (fun e => e.val ⊆ T)) ⊆ M.filter (fun e => e.val ⊆ T) := by
      intro e he
      obtain ⟨he, heT⟩ := mem_filter.mp he
      rcases mem_union.mp he with heC | heM
      · exact (hvT (heT (mem_incident.mp heC).2)).elim
      · exact mem_filter.mpr ⟨heM, heT⟩
    have h := (card_le_card hsub).trans (matching_inside_small hpair hT)
    omega
  have hsub : ((C ∪ M).filter (fun e => Disjoint e.val T)) ⊆
      M.filter (fun e => Disjoint e.val T) := by
    intro e he
    obtain ⟨he, heT⟩ := mem_filter.mp he
    rcases mem_union.mp he with heC | heM
    · exact (disjoint_left.mp heT (mem_incident.mp heC).2 hvT).elim
    · exact mem_filter.mpr ⟨heM, heT⟩
  apply (card_le_card hsub).trans
  rcases hfeas with hmr | ⟨hmr, htight⟩
  · exact (card_filter_le _ _).trans (hM ▸ hmr)
  · let U := M.biUnion (fun e => e.val)
    have hU : U.card = 2 * m := by rw [card_edge_support M hpair, hM]
    have hUS : U ⊆ S := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact hMS e he hxe
    have hrem : (S \ U).card ≤ 1 := by
      rw [card_sdiff_of_subset hUS, hS, hU]
      omega
    by_contra! hbad
    have hEq : M.filter (fun e => Disjoint e.val T) = M :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hsub' : T.erase v ⊆ S \ U := by
      intro w hw
      obtain ⟨hwv, hwT⟩ := mem_erase.mp hw
      refine mem_sdiff.mpr ⟨by simp [S, hwv], ?_⟩
      intro hwU
      obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hwU
      have he' : e ∈ M.filter (fun e => Disjoint e.val T) := by rw [hEq]; exact he
      exact disjoint_left.mp (mem_filter.mp he').2 hwe hwT
    have hh := (card_le_card hsub').trans hrem
    rw [card_erase_of_mem hvT, hT] at hh
    omega

private theorem exists_clique_matching (s m : ℕ) (hs : s + 2 * m ≤ n)
    (hr : (s - 3).choose 2 + m ≤ r) :
    ∃ X : Finset (Edge n), X.card = s.choose 2 + m ∧ Feasible r X := by
  let U : Finset (Fin n) := univ
  obtain ⟨C, hCU, hC⟩ := (le_card_iff_exists_subset_card (s := U)).mp
    (show s ≤ U.card by simp [U]; omega)
  have hrest : (U \ C).card = n - s := by rw [card_sdiff_of_subset hCU, hC]; simp [U]
  obtain ⟨M, hM, hMS, hpair⟩ := exists_matching (U \ C) m (by omega)
  have hdis : Disjoint (inside C) M := by
    apply disjoint_left.mpr
    intro e heC heM
    have hne : e.val.Nonempty := card_pos.mp (by rw [e.property]; decide)
    obtain ⟨a, ha⟩ := hne
    exact (mem_sdiff.mp (hMS e heM ha)).2 (mem_inside.mp heC ha)
  refine ⟨inside C ∪ M, by rw [card_union_of_disjoint hdis, card_inside, hC, hM], ?_⟩
  intro T hT hactive
  have hnoM : ∀ e ∈ ((inside C ∪ M).filter (fun e => e.val ⊆ T)), e ∉ M := by
    intro e he heM
    have hother : (((inside C ∪ M).filter (fun e => e.val ⊆ T)).erase e).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem he]; omega)
    obtain ⟨f, hf⟩ := hother
    obtain ⟨hfe, hf⟩ := mem_erase.mp hf
    obtain ⟨hfU, hfT⟩ := mem_filter.mp hf
    have heT := (mem_filter.mp he).2
    apply no_two_disjoint_inside_triple hT hfT heT
    rcases mem_union.mp hfU with hfC | hfM
    · apply disjoint_left.mpr
      intro a haf hae
      exact (mem_sdiff.mp (hMS e heM hae)).2 (mem_inside.mp hfC haf)
    · exact hpair hfM heM hfe
  have hTC : T ⊆ C := by
    obtain ⟨Q, hQA, hQ⟩ := le_card_iff_exists_subset_card.mp hactive
    obtain ⟨e, f, hef, rfl⟩ := card_eq_two.mp hQ
    have he := hQA (show e ∈ ({e, f} : Finset (Edge n)) by simp)
    have hf := hQA (show f ∈ ({e, f} : Finset (Edge n)) by simp)
    have heC : e ∈ inside C := (mem_union.mp (mem_filter.mp he).1).resolve_right (hnoM e he)
    have hfC : f ∈ inside C := (mem_union.mp (mem_filter.mp hf).1).resolve_right (hnoM f hf)
    have hsub : e.val ∪ f.val ⊆ T := union_subset (mem_filter.mp he).2 (mem_filter.mp hf).2
    have hunion : 3 ≤ (e.val ∪ f.val).card := by
      by_contra! h
      have heq := eq_of_subset_of_card_le
        (show e.val ⊆ e.val ∪ f.val from subset_union_left) (by rw [e.property]; omega)
      have hfe : f.val ⊆ e.val := heq ▸ subset_union_right
      exact hef (Subtype.ext (eq_of_subset_of_card_le hfe (by rw [e.property, f.property])).symm)
    rw [← eq_of_subset_of_card_le hsub (hT ▸ hunion)]
    exact union_subset (mem_inside.mp heC) (mem_inside.mp hfC)
  have hout : ((inside C ∪ M).filter (fun e => Disjoint e.val T)) ⊆ inside (C \ T) ∪ M := by
    intro e he
    obtain ⟨he, heT⟩ := mem_filter.mp he
    rcases mem_union.mp he with heC | heM
    · apply mem_union_left
      exact mem_inside.mpr fun a ha =>
        mem_sdiff.mpr ⟨mem_inside.mp heC ha, disjoint_left.mp heT ha⟩
    · exact mem_union_right _ heM
  have hcard := (card_le_card hout).trans (card_union_le _ _)
  rw [card_inside, card_sdiff_of_subset hTC, hC, hT, hM] at hcard
  exact hcard.trans hr

private theorem mutual_attained (hn : 7 ≤ n) (hr : 2 * r + 3 ≤ n) :
    ∃ X : Finset (Edge n), X.card = mutualValue n r ∧ Feasible r X := by
  unfold mutualValue
  split_ifs with h1 h2 h3 h4 hfar
  · exact exists_clique_matching 5 0 (by omega) (by change 1 ≤ r; omega)
  · exact exists_clique_matching 5 1 (by omega) (by change 2 ≤ r; omega)
  · exact exists_clique_matching 6 0 (by omega) (by change 3 ≤ r; omega)
  · exact exists_clique_matching 6 1 (by omega) (by change 4 ≤ r; omega)
  · exact exists_star_matching (by omega) r r (by omega) (Or.inl le_rfl)
  · obtain ⟨X, hX, hf⟩ := exists_star_matching (by omega : 0 < n) (r + 1) r
      (by omega) (Or.inr ⟨rfl, by omega⟩)
    exact ⟨X, by omega, hf⟩

end Constructions

/-- The greatest cardinality of a family of pairs for which each triple
containing at least two selected pairs has at most `r` disjoint selected pairs. -/
theorem mutual_exact (n r : ℕ) (hn : 7 ≤ n) (hr : 2 * r + 3 ≤ n) :
    IsGreatest
      {q : ℕ | ∃ X : Finset (Kneser.Vertex n 2), X.card = q ∧
        ∀ T : Finset (Fin n), T.card = 3 →
          2 ≤ (X.filter (fun e => e.val ⊆ T)).card →
          (X.filter (fun e => Disjoint e.val T)).card ≤ r}
      (mutualValue n r) := by
  refine ⟨mutual_attained hn hr, ?_⟩
  rintro q ⟨X, rfl, hX⟩
  exact mutual_upper hn hr X hX

end D5.S3.Combinatorics.Graph.Kneser.CiceroneHighFaultMutualCounting
