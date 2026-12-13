/- GID: D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Convexity/yanxiehuangxu2026median]
   utility: none
   digest: Every finite connected regular graph with a medico vertex is isomorphic to the Hamming hypercube. -/

module

public import D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
public import D5.S3.Combinatorics.Graph.Hypercube
import all D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoLayers
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset

/-!
# Yan, Xie, Huang and Xu, Problem 5.1

Label each vertex by the neighbors of the root on shortest paths to it.
The layer induction realizes every subset of the root's neighbors uniquely,
and identifies increasing edges with insertion of one neighbor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube

open SimpleGraph Finset
open MedicoConvexSubgraph (Between Median Medico)
open Hypercube (hypercube)

noncomputable section
open scoped Classical symmDiff

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : V} {r : ℕ}

local notation "d" => G.dist μ
local infix:50 " ⋖ " => Up (G := G) (μ := μ)
local notation "L" => lower (G := G) (μ := μ)
local notation "U" => upper (G := G) (μ := μ)

private def support (v : V) : Finset (G.neighborSet μ) :=
  univ.filter fun a => G.dist (a : V) v + 1 = G.dist μ v

local notation "S" => support (G := G) (μ := μ)
local notation "Atom" => G.neighborSet μ

@[simp] private theorem mem_support {a : Atom} {v : V} :
    a ∈ S v ↔ G.dist (a : V) v + 1 = d v := by simp [support]

omit [Fintype V] in
private theorem atom_depth (a : Atom) : d (a : V) = 1 :=
  dist_eq_one_iff_adj.mpr a.property

private theorem support_step (hc : G.Connected) {x y : V} (hxy : x ⋖ y) : S x ⊆ S y := by
  intro a hx
  have h₁ := mem_support.mp hx
  have h₂ := adj_dist_bound hc hxy.1.symm (a : V)
  have h₃ := hc.dist_triangle (u := μ) (v := (a : V)) (w := y)
  rw [atom_depth] at h₃
  have h₄ := hxy.2
  exact mem_support.mpr (by omega)

private theorem support_has_lower (hc : G.Connected) {y : V} (hy : 2 ≤ d y)
    {a : Atom} (ha : a ∈ S y) : ∃ x, x ⋖ y ∧ a ∈ S x := by
  have h₁ := mem_support.mp ha
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist y (a : V)
  rw [dist_comm (u := y)] at hw
  have hnonempty : ¬ w.Nil := fun h => by
    rw [h.eq] at hy
    have := atom_depth a
    omega
  have hAdj := w.adj_snd hnonempty
  have hTail := w.length_tail_add_one hnonempty
  have hUpper := G.dist_le w.tail
  rw [dist_comm (v := (a : V))] at hUpper
  have hLower := adj_dist_bound hc hAdj (a : V)
  have hTri := hc.dist_triangle (u := μ) (v := (a : V)) (w := w.snd)
  rw [atom_depth] at hTri
  have hRank := adj_dist_bound hc hAdj μ
  exact ⟨w.snd, ⟨hAdj.symm, by omega⟩, mem_support.mpr (by omega)⟩

private theorem support_root : S μ = ∅ := by ext a; simp

private theorem support_atom (hc : G.Connected) (a : Atom) : S (a : V) = {a} := by
  ext b
  simp only [mem_support, atom_depth, mem_singleton]
  constructor
  · intro h
    exact Subtype.ext (hc.dist_eq_zero_iff.mp (by omega))
  · rintro rfl
    simp

private structure Layer (i : ℕ) : Prop where
  size : ∀ x : V, d x = i → (S x).card = i
  realize : ∀ A : Finset Atom, A.card = i → ∃! x : V, d x = i ∧ S x = A
  indegree : ∀ x : V, d x = i → (L x).card = i
  edge : ∀ {x y : V}, d x + 1 = i → d y = i → S x ⊆ S y → x ⋖ y

private theorem Layer.inj {i : ℕ} (h : Layer (G := G) (μ := μ) i)
    {x y : V} (hx : d x = i) (hy : d y = i) (he : S x = S y) : x = y := by
  obtain ⟨z, _, hu⟩ := h.realize (S y) (h.size y hy)
  exact (hu x ⟨hx, he⟩).trans (hu y ⟨hy, rfl⟩).symm

private theorem layer_zero (hc : G.Connected) : Layer (G := G) (μ := μ) 0 := by
  constructor
  · intro x hx
    rw [hc.dist_eq_zero_iff.mp hx, support_root, card_empty]
  · intro A hA
    obtain rfl := card_eq_zero.mp hA
    exact ⟨μ, ⟨by simp, support_root⟩, fun x hx => hc.dist_eq_zero_iff.mp hx.1 |>.symm⟩
  · intro x hx
    rw [hc.dist_eq_zero_iff.mp hx, lower_root, card_empty]
  · intro x y hx
    omega

private theorem layer_one (hc : G.Connected) : Layer (G := G) (μ := μ) 1 := by
  let atom (x : V) (hx : d x = 1) : Atom := ⟨x, dist_eq_one_iff_adj.mp hx⟩
  constructor
  · intro x hx
    simpa [atom] using congrArg Finset.card (support_atom hc (atom x hx))
  · intro A hA
    obtain ⟨a, rfl⟩ := card_eq_one.mp hA
    refine ⟨a, ⟨atom_depth a, support_atom hc a⟩, ?_⟩
    rintro x ⟨hx, hS⟩
    have he : ({atom x hx} : Finset Atom) = {a} := (support_atom hc (atom x hx)).symm.trans hS
    exact congrArg Subtype.val (singleton_injective he)
  · intro x hx
    rw [lower_rank_one hx hc, card_singleton]
  · intro x y hx hy _
    have he : x = μ := (hc.dist_eq_zero_iff.mp (by omega)).symm
    subst x
    exact ⟨dist_eq_one_iff_adj.mp hy, by simpa using hy.symm⟩

private theorem one_insert {α : Type*} [DecidableEq α] {A B : Finset α}
    (hsub : A ⊆ B) (hc : B.card = A.card + 1) :
    ∃ a ∉ A, B = insert a A := by
  obtain ⟨a, haB, haA⟩ := exists_mem_notMem_of_card_lt_card (show A.card < B.card by omega)
  refine ⟨a, haA, (eq_of_subset_of_card_le (insert_subset haB hsub) ?_).symm⟩
  rw [card_insert_of_notMem haA, hc]

private theorem pair_inter (hc : G.Connected) (hm : Medico G μ) {i : ℕ}
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {v p q : V} (hp : p ⋖ v) (hq : q ⋖ v) (hd : d v = i + 2) (hn : p ≠ q) :
    (S p ∩ S q).card = i := by
  have hdp : d p = i + 1 := by have := hp.2; omega
  have hdq : d q = i + 1 := by have := hq.2; omega
  have hne : S p ≠ S q := fun e => hn (hcur.inj hdp hdq e)
  obtain ⟨w, ⟨hwp, hwq⟩, _⟩ := lower_square hc hm hp hq hn
  have hw : d w = i := by have := hwp.2; omega
  have hlow := card_le_card (subset_inter_iff.mpr ⟨support_step hc hwp, support_step hc hwq⟩)
  rw [hprev.size w hw] at hlow
  have hstrict : S p ∩ S q ⊂ S p := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he => hne ?_⟩
    refine eq_of_subset_of_card_le (he ▸ inter_subset_right) ?_
    rw [hcur.size p hdp, hcur.size q hdq]
  have hu := card_lt_card hstrict
  rw [hcur.size p hdp] at hu
  omega

omit [Fintype V] in
private theorem rank_diff_ne_two (hc : G.Connected) (hm : Medico G μ)
    {w v : V} (h : d w + 1 = d v) : G.dist w v ≠ 2 := by
  intro he
  have he' : G.edist w v = 2 := by rw [← (hc w v).coe_dist_eq_edist, he]; rfl
  obtain ⟨u, hu⟩ := (edist_eq_two_iff.mp he').2.2
  rw [mem_commonNeighbors] at hu
  rcases orient hc hm hu.1 with ha | ha <;> rcases orient hc hm hu.2 with hb | hb <;>
    have h₁ := ha.2 <;> have h₂ := hb.2 <;> omega

omit [Fintype V] in
private theorem rank_two_path (hc : G.Connected) {a p v : V}
    (ha : a ⋖ p) (hp : p ⋖ v) : G.dist a v = 2 := by
  have ht := hc.dist_triangle (u := a) (v := p) (w := v)
  rw [dist_eq_one_iff_adj.mpr ha.1, dist_eq_one_iff_adj.mpr hp.1] at ht
  have hTri := hc.dist_triangle (u := μ) (v := a) (w := v)
  have h₁ := ha.2
  have h₂ := hp.2
  omega

omit [Fintype V] in
private theorem not_two_medians (hc : G.Connected) (hm : Medico G μ)
    {v p q w a b : V} (hp : p ⋖ v) (hq : q ⋖ v)
    (hap : a ⋖ p) (hbq : b ⋖ q) (haw : a ⋖ w) (hbw : b ⋖ w)
    (hw : ¬ w ⋖ v) (hn : a ≠ b) : False := by
  have h₁ := hp.2
  have h₂ := hap.2
  have h₃ := haw.2
  have hd : d w + 1 = d v := by omega
  have h₄ := rank_two_path hc hap hp
  have h₅ := rank_two_path hc hbq hq
  have hgt : 1 < G.dist w v := hc.one_lt_dist_of_ne_of_not_adj
    (fun he => by rw [he] at hd; omega) (fun he => hw ⟨he, hd⟩)
  have hne₂ := rank_diff_ne_two hc hm hd
  have hle := hc.dist_triangle (u := w) (v := a) (w := v)
  rw [dist_eq_one_iff_adj.mpr haw.1.symm] at hle
  have heq : G.dist w v = 3 := by omega
  have median (m : V) (hmw : m ⋖ w) (hmv : G.dist m v = 2) (hRank : d m + 2 = d v) :
      Median G μ w v m := by
    have h₆ := hmw.2
    have h₇ := dist_eq_one_iff_adj.mpr hmw.1
    have h₈ := dist_eq_one_iff_adj.mpr hmw.1.symm
    exact ⟨by unfold Between; omega, by unfold Between; omega, by unfold Between; omega⟩
  obtain ⟨m, _, hu⟩ := metric_median hc hm w v
  have h₆ := hbw.2
  exact hn ((hu a (median a haw h₄ (by omega))).trans
    (hu b (median b hbw h₅ (by omega))).symm)

private theorem star_impossible (hc : G.Connected) (hm : Medico G μ) {i : ℕ} (hi : 0 < i)
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {v p q t : V} (hd : d v = i + 2) (hp : p ⋖ v) (hq : q ⋖ v) (ht : t ⋖ v)
    {C : Finset Atom} (hC : C.card = i) {a b c : Atom}
    (ha : a ∉ C) (hb : b ∉ C) (hc' : c ∉ C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : S p = insert a C) (hQ : S q = insert b C) (hT : S t = insert c C) : False := by
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < C.card by omega)
  let D := C.erase s
  have hDC : D ⊆ C := erase_subset ..
  have hD : D.card + 1 = i := by
    dsimp [D]; rw [card_erase_of_mem hs, hC]; omega
  have haD : a ∉ D := fun h => ha (hDC h)
  have hbD : b ∉ D := fun h => hb (hDC h)
  have hcD : c ∉ D := fun h => hc' (hDC h)
  have hA : (insert a D).card = i := by rw [card_insert_of_notMem haD, hD]
  have hB : (insert b D).card = i := by rw [card_insert_of_notMem hbD, hD]
  have hW : (insert a (insert b D)).card = i + 1 := by
    rw [card_insert_of_notMem (by simp [hab, haD]), hB]
  obtain ⟨x, ⟨hxd, hxS⟩, _⟩ := hprev.realize _ hA
  obtain ⟨y, ⟨hyd, hyS⟩, _⟩ := hprev.realize _ hB
  obtain ⟨w, ⟨hwd, hwS⟩, _⟩ := hcur.realize _ hW
  have hxp : x ⋖ p := by
    apply hcur.edge (by omega) (by have := hp.2; omega)
    rw [hxS, hP]
    exact insert_subset_insert _ hDC
  have hyq : y ⋖ q := by
    apply hcur.edge (by omega) (by have := hq.2; omega)
    rw [hyS, hQ]
    exact insert_subset_insert _ hDC
  have hxw : x ⋖ w := by
    apply hcur.edge (by omega) hwd
    rw [hxS, hwS]
    exact insert_subset_insert _ (subset_insert _ _)
  have hyw : y ⋖ w := by
    apply hcur.edge (by omega) hwd
    rw [hyS, hwS]
    exact subset_insert _ _
  have hxy : x ≠ y := by
    intro he
    have h : a ∈ S x := by simp [hxS]
    rw [he, hyS] at h
    simp [hab, haD] at h
  have hwt : w ≠ t := by
    intro he
    have h : c ∈ S t := by simp [hT]
    rw [← he, hwS] at h
    simp [hac.symm, hbc.symm, hcD] at h
  have hwv : ¬ w ⋖ v := by
    intro hwv
    have hI := pair_inter hc hm hprev hcur hwv ht hd hwt
    have he : insert a (insert b D) ∩ insert c C = D := by
      ext j
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hj, hj'⟩
        rcases hj with rfl | rfl | hj
        · exact False.elim ((Or.resolve_left hj' hac) |> ha)
        · exact False.elim ((Or.resolve_left hj' hbc) |> hb)
        · exact hj
      · intro hj
        exact ⟨Or.inr (Or.inr hj), Or.inr (hDC hj)⟩
    rw [hwS, hT, he] at hI
    omega
  exact not_two_medians hc hm hp hq hxp hyq hxw hyw hwv hxy

private theorem top_support (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {i : ℕ}
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {v p q : V} (hd : d v = i + 2) (hp : p ⋖ v) (hq : q ⋖ v) (hn : p ≠ q) :
    S v = S p ∪ S q := by
  refine Subset.antisymm ?_ (union_subset (support_step hc hp) (support_step hc hq))
  intro j hj
  obtain ⟨t, ht, hjt⟩ := support_has_lower hc (by omega) hj
  by_contra hjpq
  have htp : t ≠ p := fun he => hjpq (mem_union_left _ (he ▸ hjt))
  have htq : t ≠ q := fun he => hjpq (mem_union_right _ (he ▸ hjt))
  by_cases hi : i = 0
  · have hcard := rank_two_lower hc hm hr (show d v = 2 by omega)
    have hsub : ({p, q} : Finset V) ⊆ L v := by
      simp [insert_subset_iff, hp, hq]
    have he := eq_of_subset_of_card_le hsub
      (by rw [hcard, card_insert_of_notMem (by simpa using hn), card_singleton])
    have h := mem_lower.mpr ht
    rw [← he] at h
    simp [htp, htq] at h
  have hdp : d p = i + 1 := by have := hp.2; omega
  have hdq : d q = i + 1 := by have := hq.2; omega
  have hdt : d t = i + 1 := by have := ht.2; omega
  let C := S p ∩ S q
  have hC : C.card = i := pair_inter hc hm hprev hcur hp hq hd hn
  obtain ⟨a, ha, hP⟩ := one_insert (A := C) (B := S p) inter_subset_left
    (by rw [hC, hcur.size p hdp])
  obtain ⟨b, hb, hQ⟩ := one_insert (A := C) (B := S q) inter_subset_right
    (by rw [hC, hcur.size q hdq])
  have hab : a ≠ b := fun he => hn (hcur.inj hdp hdq (by rw [hP, hQ, he]))
  have hjp : j ∉ S p := fun h => hjpq (mem_union_left _ h)
  have hjq : j ∉ S q := fun h => hjpq (mem_union_right _ h)
  have hjC : j ∉ C := fun h => hjp (inter_subset_left h)
  have haj : a ≠ j := fun he => hjp (by rw [hP, ← he]; simp)
  have hbj : b ≠ j := fun he => hjq (by rw [hQ, ← he]; simp)
  have hErase : ((S t).erase j).card = i := by
    rw [card_erase_of_mem hjt, hcur.size t hdt]
    omega
  have cap (z : V) (hz : z ⋖ v) (hnt : t ≠ z) (hjz : j ∉ S z) :
      S t ∩ S z = (S t).erase j := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_inter.mp hx with ⟨h₁, h₂⟩
      exact mem_erase.mpr ⟨fun h => hjz (h ▸ h₂), h₁⟩
    · rw [hErase, pair_inter hc hm hprev hcur ht hz hd hnt]
  have hEC : (S t).erase j = C := by
    apply eq_of_subset_of_card_le
    · apply subset_inter_iff.mpr
      exact ⟨(cap p hp htp hjp) ▸ inter_subset_right, (cap q hq htq hjq) ▸ inter_subset_right⟩
    · rw [hErase, hC]
  have hT : S t = insert j C := by rw [← hEC, insert_erase hjt]
  exact star_impossible hc hm (by omega) hprev hcur hd hp hq ht hC ha hb hjC hab haj hbj hP hQ hT

private theorem union_size (hc : G.Connected) (hm : Medico G μ) {i : ℕ}
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {v p q : V} (hd : d v = i + 2) (hp : p ⋖ v) (hq : q ⋖ v) (hn : p ≠ q) :
    (S p ∪ S q).card = i + 2 := by
  have hdp : d p = i + 1 := by have := hp.2; omega
  have hdq : d q = i + 1 := by have := hq.2; omega
  have h := card_union_add_card_inter (S p) (S q)
  rw [hcur.size p hdp, hcur.size q hdq, pair_inter hc hm hprev hcur hp hq hd hn] at h
  omega

private theorem adjacent_subsets {α : Type*} [DecidableEq α] {A B T : Finset α} {i : ℕ}
    (ha : A.card = i + 1) (hb : B.card = i + 1) (ht : T.card = i + 2)
    (haT : A ⊆ T) (hbT : B ⊆ T) (hne : A ≠ B) :
    A ∪ B = T ∧ (A ∩ B).card = i := by
  have hss : A ⊂ A ∪ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
    intro he
    have hle : B ⊆ A := he ▸ subset_union_right
    exact hne (eq_of_subset_of_card_le hle (by omega)).symm
  have hu := card_lt_card hss
  have he := eq_of_subset_of_card_le (union_subset haT hbT) (by omega)
  have h := card_union_add_card_inter A B
  rw [he, ht, ha, hb] at h
  exact ⟨he, by omega⟩

private theorem common_upper (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {i : ℕ}
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {x y : V} (hx : d x = i + 1) (hy : d y = i + 1)
    (hn : x ≠ y) (hI : (S x ∩ S y).card = i) :
    ∃ v, x ⋖ v ∧ y ⋖ v ∧ S v = S x ∪ S y := by
  obtain ⟨p, ⟨hd, hS⟩, _⟩ := hprev.realize _ hI
  have hpx := hcur.edge (show d p + 1 = i + 1 by omega) hx
    (show S p ⊆ S x by rw [hS]; exact inter_subset_left)
  have hpy := hcur.edge (show d p + 1 = i + 1 by omega) hy
    (show S p ⊆ S y by rw [hS]; exact inter_subset_right)
  obtain ⟨v, hvx, hvy⟩ := upper_square hc hm hr hpx hpy hn
  have hv : d v = i + 2 := by have := hvx.2; omega
  exact ⟨v, hvx, hvy, top_support hc hm hr hprev hcur hv hvx hvy hn⟩

private theorem atom_count (hr : G.IsRegularOfDegree r) : Fintype.card Atom = r := by
  rw [card_neighborSet_eq_degree, hr μ]

private theorem successor_bij (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {i : ℕ}
    (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1))
    {p : V} (hp : d p = i + 1) {T : Finset Atom} (hT : T.card = i + 2)
    (hsub : S p ⊆ T) :
    ∃! v, p ⋖ v ∧ S v = T := by
  have hs := hcur.size p hp
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (S p).card by omega)
  let extras := (univ : Finset Atom) \ S p
  have hex (a : Atom) (ha : a ∈ extras) :
      ∃ v, p ⋖ v ∧ S v = insert a (S p) := by
    have haS := (mem_sdiff.mp ha).2
    let B := insert a ((S p).erase b)
    have haE : a ∉ (S p).erase b := fun h => haS (erase_subset _ _ h)
    have hB : B.card = i + 1 := by
      dsimp [B]
      rw [card_insert_of_notMem haE, card_erase_of_mem hb, hs]
      omega
    obtain ⟨y, ⟨hy, hyS⟩, _⟩ := hcur.realize B hB
    have he : a ∈ S y := by simp [hyS, B]
    have hn : p ≠ y := fun e => haS (e ▸ he)
    have heI : S p ∩ S y = (S p).erase b := by
      ext j
      simp only [hyS, B, mem_inter, mem_insert]
      constructor
      · rintro ⟨hj, rfl | hj'⟩
        · exact False.elim (haS hj)
        · exact hj'
      · exact fun hj => ⟨erase_subset _ _ hj, Or.inr hj⟩
    have hI : (S p ∩ S y).card = i := by
      rw [heI, card_erase_of_mem hb, hs]
      omega
    obtain ⟨v, hpv, _, hv⟩ := common_upper hc hm hr hprev hcur hp hy hn hI
    refine ⟨v, hpv, hv.trans ?_⟩
    rw [hyS]
    ext j
    simp only [B, mem_union, mem_insert]
    grind
  let f (a : Atom) : V := if ha : a ∈ extras then (hex a ha).choose else μ
  have hf (a : Atom) (ha : a ∈ extras) : p ⋖ f a ∧ S (f a) = insert a (S p) := by
    simpa [f, ha] using (hex a ha).choose_spec
  have hmap : Set.MapsTo f extras (U p) := fun a ha => mem_upper.mpr (hf a ha).1
  have hinj : Set.InjOn f extras := by
    intro a ha b hb he
    have h₁ := (hf a ha).2
    have h₂ := (hf b hb).2
    have hh : a ∈ insert b (S p) := by rw [← h₂, ← he, h₁]; simp
    exact (mem_insert.mp hh).resolve_right (mem_sdiff.mp ha).2
  have hcards : (U p).card ≤ extras.card := by
    have hh := degree_split hc hm hr p
    rw [hcur.indegree p hp] at hh
    dsimp [extras]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, atom_count hr, hs]
    omega
  have hsurj := Finset.surjOn_of_injOn_of_card_le f hmap hinj hcards
  obtain ⟨a, ha, hTa⟩ := one_insert hsub (by omega)
  have ham : a ∈ extras := mem_sdiff.mpr ⟨mem_univ _, ha⟩
  refine ⟨f a, ⟨(hf a ham).1, (hf a ham).2.trans hTa.symm⟩, ?_⟩
  rintro v ⟨hpv, hv⟩
  obtain ⟨b, hb, rfl⟩ := hsurj (mem_upper.mpr hpv)
  have h₁ := (hf b hb).2
  have hh : b ∈ insert a (S p) := by rw [← hTa, ← hv, h₁]; simp
  rw [(mem_insert.mp hh).resolve_right (mem_sdiff.mp hb).2]


private theorem two_predecessors (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {v : V} (hv : 2 ≤ d v) :
    ∃ p q, p ⋖ v ∧ q ⋖ v ∧ p ≠ q := by
  have hcard := no_single_lower hc hm hr hv
  obtain ⟨p, hp⟩ := lower_exists hc (by omega : 0 < d v)
  have hlt : ({p} : Finset V).card < (L v).card := by rw [card_singleton]; omega
  obtain ⟨q, hq, hqn⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨p, q, hp, mem_lower.mp hq, by simpa [eq_comm] using hqn⟩

private theorem layer_next (hc : G.Connected) (hm : Medico G μ) (hr : G.IsRegularOfDegree r)
    {i : ℕ} (hprev : Layer (G := G) (μ := μ) i) (hcur : Layer (G := G) (μ := μ) (i + 1)) :
    Layer (G := G) (μ := μ) (i + 2) := by
  have hsize (v : V) (hv : d v = i + 2) : (S v).card = i + 2 := by
    obtain ⟨p, q, hp, hq, hn⟩ := two_predecessors hc hm hr (show 2 ≤ d v by omega)
    rw [top_support hc hm hr hprev hcur hv hp hq hn]
    exact union_size hc hm hprev hcur hv hp hq hn
  have hedge {p v : V} (hp : d p + 1 = i + 2) (hv : d v = i + 2)
      (hpT : S p ⊆ S v) : p ⋖ v := by
    obtain ⟨q, hq⟩ := lower_exists hc (show 0 < d v by omega)
    by_cases he : p = q
    · exact he ▸ hq
    have hdq : d q = i + 1 := by have := hq.2; omega
    have hdp : d p = i + 1 := by omega
    have hn : S p ≠ S q := fun e => he (hcur.inj hdp hdq e)
    have ⟨hU, hI⟩ := adjacent_subsets (hcur.size p hdp) (hcur.size q hdq)
      (hsize v hv) hpT (support_step hc hq) hn
    obtain ⟨w, hpw, hqw, hwS⟩ := common_upper hc hm hr hprev hcur hdp hdq he hI
    obtain ⟨z, _, hu⟩ := successor_bij hc hm hr hprev hcur hdq (hsize v hv) (support_step hc hq)
    have heq := (hu w ⟨hqw, hwS.trans hU⟩).trans (hu v ⟨hq, rfl⟩).symm
    exact heq ▸ hpw
  refine ⟨hsize, ?_, ?_, hedge⟩
  · intro T hT
    have hle : i + 1 ≤ T.card := by omega
    obtain ⟨B, hBT, hB⟩ := exists_subset_card_eq hle
    obtain ⟨p, ⟨hp, hpS⟩, _⟩ := hcur.realize B hB
    have hsub : S p ⊆ T := hpS.symm ▸ hBT
    obtain ⟨v, ⟨hpv, hvS⟩, hu⟩ := successor_bij hc hm hr hprev hcur hp hT hsub
    refine ⟨v, ⟨by have := hpv.2; omega, hvS⟩, ?_⟩
    rintro w ⟨hw, hwS⟩
    exact hu w ⟨hedge (by omega) hw (hwS ▸ hsub), hwS⟩
  · intro v hv
    have hbij : (L v).card = ((S v).powersetCard (i + 1)).card := by
      apply Finset.card_nbij S
      · intro x hx
        have h := mem_lower.mp hx
        have hd := h.2
        apply mem_powersetCard.mpr
        exact ⟨support_step hc h, hcur.size x (by omega)⟩
      · intro x hx y hy he
        have h₁ := (mem_lower.mp hx).2
        have h₂ := (mem_lower.mp hy).2
        exact hcur.inj (by omega) (by omega) he
      · intro B hB
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hB
        obtain ⟨x, ⟨hx, hS⟩, _⟩ := hcur.realize B hcard
        exact ⟨x, mem_lower.mpr (hedge (by omega) hv (hS.symm ▸ hsub)), hS⟩
    rw [hbij, card_powersetCard, hsize v hv, Nat.choose_succ_self_right]

private theorem all_layers (hc : G.Connected) (hm : Medico G μ) (hr : G.IsRegularOfDegree r)
    (i : ℕ) : Layer (G := G) (μ := μ) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact layer_zero hc
    | 1 => exact layer_one hc
    | j + 2 => exact layer_next hc hm hr (ih j (by omega)) (ih (j + 1) (by omega))

private theorem support_bijective (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) : Function.Bijective (S : V → Finset Atom) := by
  have hsize (x : V) : (S x).card = d x := (all_layers hc hm hr (d x)).size x rfl
  constructor
  · intro x y he
    have hsx := hsize x
    have hsy := hsize y
    rw [he] at hsx
    exact (all_layers hc hm hr (d y)).inj (hsx.symm.trans hsy) rfl he
  · intro A
    obtain ⟨x, ⟨_, hS⟩, _⟩ := (all_layers hc hm hr A.card).realize A rfl
    exact ⟨x, hS⟩

private theorem symmDiff_card_one_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card = 1 ↔
    (A ⊆ B ∧ A.card + 1 = B.card) ∨ (B ⊆ A ∧ B.card + 1 = A.card) := by
  have hpair : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff, sup_eq_union, card_union_of_disjoint]
    exact disjoint_left.mpr (by simp [mem_sdiff]; grind)
  have hAB := card_sdiff_add_card_inter A B
  have hBA := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hBA
  rw [hpair, ← sdiff_eq_empty_iff_subset, ← sdiff_eq_empty_iff_subset,
    ← card_eq_zero, ← card_eq_zero]
  omega

private theorem supports_adj (hc : G.Connected) (hm : Medico G μ) (hr : G.IsRegularOfDegree r)
    (x y : V) : G.Adj x y ↔ (S x ∆ S y).card = 1 := by
  have hx := (all_layers hc hm hr (d x)).size x rfl
  have hy := (all_layers hc hm hr (d y)).size y rfl
  rw [symmDiff_card_one_iff, hx, hy]
  constructor
  · intro hxy
    rcases orient hc hm hxy with h | h
    · exact Or.inl ⟨support_step hc h, h.2⟩
    · exact Or.inr ⟨support_step hc h, h.2⟩
  · rintro (⟨hs, hd⟩ | ⟨hs, hd⟩)
    · exact ((all_layers hc hm hr (d y)).edge hd rfl hs).1
    · exact ((all_layers hc hm hr (d x)).edge hd rfl hs).1.symm

private def indicatorEquiv (e : Atom ≃ Fin r) : Finset Atom ≃ (Fin r → Bool) where
  toFun A i := decide (e.symm i ∈ A)
  invFun f := univ.filter fun a => f (e a) = true
  left_inv A := by ext a; simp
  right_inv f := by funext i; simp

private theorem hamming_indicator (e : Atom ≃ Fin r) (A B : Finset Atom) :
    hammingDist (indicatorEquiv e A) (indicatorEquiv e B) = (A ∆ B).card := by
  unfold hammingDist
  rw [← card_map e.toEmbedding]
  congr 1
  ext i
  have himage : i ∈ (A ∆ B).map e.toEmbedding ↔ e.symm i ∈ A ∆ B := by
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := mem_map.mp h
      have he' : e a = i := he
      rwa [← he', e.symm_apply_apply]
    · intro h
      exact mem_map.mpr ⟨e.symm i, h, e.apply_symm_apply i⟩
  rw [himage]
  simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
  change (decide (e.symm i ∈ A) ≠ decide (e.symm i ∈ B)) ↔ _
  by_cases ha : e.symm i ∈ A <;> by_cases hb : e.symm i ∈ B <;> simp [ha, hb]

/-- A finite connected regular simple graph with a medico vertex is a hypercube. -/
private theorem regular_medico_is_hypercube (hc : G.Connected) (hr : G.IsRegularOfDegree r)
    (hm : Medico G μ) : Nonempty (G ≃g hypercube r) := by
  let e := Fintype.equivFinOfCardEq (atom_count (μ := μ) hr)
  let f := (Equiv.ofBijective S (support_bijective hc hm hr)).trans (indicatorEquiv e)
  refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
  intro x y
  change hammingDist (indicatorEquiv e (S x)) (indicatorEquiv e (S y)) = 1 ↔ G.Adj x y
  rw [hamming_indicator, supports_adj hc hm hr]

/-- Yan, Xie, Huang and Xu, Problem 5.1. The root has a unique median with
every pair of vertices, including coincident entries. -/
public theorem yan_xie_huang_xu_problem_5_1 {V : Type*} [Finite V] (G : SimpleGraph V)
    (r : ℕ) (hc : G.Connected) (hr : ∀ x, (G.neighborSet x).ncard = r)
    (hm : ∃ root : V, ∀ x y, ∃! m, Median G root x y m) :
    Nonempty (G ≃g hypercube r) := by
  let := Fintype.ofFinite V
  obtain ⟨root, hroot⟩ := hm
  apply regular_medico_is_hypercube hc (μ := root)
  · intro x
    rw [← ncard_neighborSet]
    exact hr x
  · intro x y _ _ _
    exact hroot x y

end
end D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
