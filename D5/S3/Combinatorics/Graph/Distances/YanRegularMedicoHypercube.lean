/- GID: D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanRegularMedicoHypercube
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Convexity/yanxiehuangxu2026median]
   utility: none
   digest: Every finite connected regular graph with a medico vertex is isomorphic to the Hamming hypercube. -/

import D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
import D5.S3.Combinatorics.Graph.Hypercube
import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

private def Up (a b : V) : Prop :=
  G.Adj a b ∧ G.dist μ a + 1 = G.dist μ b

private def lower (v : V) := univ.filter fun a => Up (G := G) (μ := μ) a v
private def upper (v : V) := univ.filter fun b => Up (G := G) (μ := μ) v b

@[simp] private theorem mem_lower {a b : V} :
    a ∈ lower (G := G) (μ := μ) b ↔ Up (G := G) (μ := μ) a b := by simp [lower]

@[simp] private theorem mem_upper {a b : V} :
    b ∈ upper (G := G) (μ := μ) a ↔ Up (G := G) (μ := μ) a b := by simp [upper]

local notation "d" => G.dist μ
local infix:50 " ⋖ " => Up (G := G) (μ := μ)
local notation "L" => lower (G := G) (μ := μ)
local notation "U" => upper (G := G) (μ := μ)

omit [Fintype V] in
private theorem metric_median (hc : G.Connected) (hm : Medico G μ) (x y : V) :
    ∃! m, Median G μ x y m := by
  by_cases h₁ : μ = x
  · subst x
    refine ⟨μ, by simp [Median, Between], ?_⟩
    intro u hu
    have hh := hu.1
    unfold Between at hh
    rw [dist_self] at hh
    exact hc.dist_eq_zero_iff.mp (by omega)
  by_cases h₂ : μ = y
  · subst y
    refine ⟨μ, by simp [Median, Between], ?_⟩
    intro u hu
    have hh := hu.2.1
    unfold Between at hh
    rw [dist_self] at hh
    exact hc.dist_eq_zero_iff.mp (by omega)
  by_cases h₃ : x = y
  · subst y
    refine ⟨x, by simp [Median, Between], ?_⟩
    intro u hu
    have hh := hu.2.2
    unfold Between at hh
    rw [dist_self] at hh
    exact hc.dist_eq_zero_iff.mp (by omega)
  exact hm h₁ h₂ h₃

omit [Fintype V] in
private theorem adj_dist_bound (hc : G.Connected) {a b : V} (hab : G.Adj a b) (z : V) :
    G.dist z a ≤ G.dist z b + 1 := by
  calc
    _ ≤ G.dist z b + G.dist b a := hc.dist_triangle
    _ = _ := by rw [dist_eq_one_iff_adj.mpr hab.symm]

omit [Fintype V] in
private theorem orient (hc : G.Connected) (hm : Medico G μ) {a b : V} (hab : G.Adj a b) :
    a ⋖ b ∨ b ⋖ a := by
  have h₁ := adj_dist_bound hc hab μ
  have h₂ := adj_dist_bound hc hab.symm μ
  have hne : d a ≠ d b :=
    fun he => MedicoPartialCube.same_rank_nonadj_of_medico hc hm he hab
  by_cases hd : d a + 1 = d b
  · exact Or.inl ⟨hab, hd⟩
  · exact Or.inr ⟨hab.symm, by omega⟩

omit [Fintype V] in
private theorem two_step (hc : G.Connected) (hm : Medico G μ)
    {a b c : V} (hab : G.Adj a c) (hbc : G.Adj c b) (hd : d a = d b) (hne : a ≠ b) :
    G.dist a b = 2 := by
  have hp := hc.pos_dist_of_ne hne
  have ht := hc.dist_triangle (u := a) (v := c) (w := b)
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc] at ht
  have hn : ¬ G.Adj a b := fun h => by
    rcases orient hc hm h with h | h
    · have := h.2; omega
    · have := h.2; omega
  have hh : G.dist a b ≠ 1 := by simpa [dist_eq_one_iff_adj] using hn
  omega

omit [Fintype V] in
private theorem lower_square (hc : G.Connected) (hm : Medico G μ)
    {a b y : V} (ha : a ⋖ y) (hb : b ⋖ y) (hne : a ≠ b) :
    ∃! x, x ⋖ a ∧ x ⋖ b := by
  have hd : d a = d b := by have := ha.2; have := hb.2; omega
  have hab := two_step hc hm ha.1 hb.1.symm hd hne
  obtain ⟨x, hx, hu⟩ := metric_median hc hm a b
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hx
    unfold Between at h₁ h₂ h₃
    rw [dist_comm (u := a)] at h₃
    exact ⟨⟨dist_eq_one_iff_adj.mp (by omega), by omega⟩,
      ⟨dist_eq_one_iff_adj.mp (by omega), by omega⟩⟩
  · intro z hz
    apply hu
    have h₁ := hz.1.2
    have h₂ := hz.2.2
    have hza := dist_eq_one_iff_adj.mpr hz.1.1
    have hzb := dist_eq_one_iff_adj.mpr hz.2.1
    have haz := dist_eq_one_iff_adj.mpr hz.1.1.symm
    exact ⟨by unfold Between; omega, by unfold Between; omega, by unfold Between; omega⟩

omit [Fintype V] in
private theorem upper_unique (hc : G.Connected) (hm : Medico G μ)
    {a b y z : V} (ha : a ⋖ y) (hb : b ⋖ y) (haz : a ⋖ z) (hbz : b ⋖ z) (hne : a ≠ b) :
    y = z := by
  have hd : d a = d b := by have := ha.2; have := hb.2; omega
  by_contra h
  have hyz := two_step hc hm ha.1.symm haz.1 (by have := ha.2; have := haz.2; omega) h
  obtain ⟨m, _, hu⟩ := metric_median hc hm y z
  have aux (x : V) (hx : x ⋖ y) (hx' : x ⋖ z) : Median G μ y z x := by
    have h₁ := hx.2
    have h₂ := hx'.2
    have hxy := dist_eq_one_iff_adj.mpr hx.1
    have hyx := dist_eq_one_iff_adj.mpr hx.1.symm
    have hxz := dist_eq_one_iff_adj.mpr hx'.1
    exact ⟨by unfold Between; omega, by unfold Between; omega, by unfold Between; omega⟩
  exact hne ((hu a (aux a ha haz)).trans (hu b (aux b hb hbz)).symm)

omit [Fintype V] in
private theorem lower_exists (hc : G.Connected) {a : V} (ha : 0 < d a) :
    ∃ b, b ⋖ a := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist a μ
  have hnonempty : ¬ w.Nil := fun h => by
    rw [h.eq, dist_self] at ha
    omega
  have hAdj := w.adj_snd hnonempty
  have hTail := w.length_tail_add_one hnonempty
  have hUpper := G.dist_le w.tail
  have hLower := adj_dist_bound hc hAdj μ
  rw [dist_comm (u := a)] at hw
  rw [dist_comm (v := μ)] at hUpper
  exact ⟨w.snd, hAdj.symm, by omega⟩

private theorem degree_split (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) (x : V) : (L x).card + (U x).card = r := by
  have hdis : Disjoint (L x) (U x) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hy'
    have h₁ := (mem_lower.mp hy).2
    have h₂ := (mem_upper.mp hy').2
    omega
  have heq : L x ∪ U x = G.neighborFinset x := by
    ext y
    simp only [mem_union, mem_lower, mem_upper, mem_neighborFinset]
    constructor
    · rintro (h | h)
      · exact h.1.symm
      · exact h.1
    · intro h
      exact (orient hc hm h).symm
  rw [← Finset.card_union_of_disjoint hdis, heq, card_neighborFinset_eq_degree, hr x]

private theorem balance : ∑ v : V, (L v).card = ∑ v : V, (U v).card := by
  simp only [lower, upper, Finset.card_filter]
  exact Finset.sum_comm

private def wedges (N : V → Finset V) : Finset (Σ _ : V, V × V) :=
  univ.sigma fun v => (N v).offDiag

private theorem wedge_balance (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) : (wedges L).card = (wedges U).card := by
  have hCard (s : Finset V) : s.offDiag.card + s.card = s.card * s.card := by
    rw [offDiag_card, Nat.sub_add_cancel (by nlinarith)]
  have hs (v : V) : (L v).offDiag.card + (L v).card + r * (U v).card =
      (U v).offDiag.card + (U v).card + r * (L v).card := by
    rw [hCard, hCard, ← degree_split hc hm hr v]
    ring
  have h := Finset.sum_congr rfl (fun v (_ : v ∈ (univ : Finset V)) => hs v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hb := balance (G := G) (μ := μ)
  unfold wedges
  rw [Finset.card_sigma, Finset.card_sigma]
  rw [hb] at h
  omega

private theorem upper_square (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r)
    {a b x : V} (ha : x ⋖ a) (hb : x ⋖ b) (hne : a ≠ b) :
    ∃ y, a ⋖ y ∧ b ⋖ y := by
  have hd (p : Σ _ : V, V × V) (hp : p ∈ wedges L) :
      ∃ x, x ⋖ p.2.1 ∧ x ⋖ p.2.2 := by
    obtain ⟨h₁, h₂, h₃⟩ := (mem_offDiag.mp (mem_sigma.mp hp).2)
    exact (lower_square hc hm (mem_lower.mp h₁) (mem_lower.mp h₂) h₃).exists
  let f (p : Σ _ : V, V × V) : Σ _ : V, V × V :=
    if hp : p ∈ wedges L then ⟨(hd p hp).choose, p.2⟩ else ⟨μ, p.2⟩
  have hmap : Set.MapsTo f (wedges L) (wedges U) := by
    intro p hp
    change p ∈ wedges L at hp
    change f p ∈ wedges U
    rw [show f p = ⟨(hd p hp).choose, p.2⟩ by simp [f, hp]]
    simp only [wedges, mem_sigma, mem_univ, true_and, mem_offDiag, mem_upper]
    exact ⟨(hd p hp).choose_spec.1, (hd p hp).choose_spec.2,
      (mem_offDiag.mp (mem_sigma.mp hp).2).2.2⟩
  have hinj : Set.InjOn f (wedges L) := by
    intro ⟨v, a, b⟩ hp ⟨w, c, e⟩ hq he
    change (⟨v, a, b⟩ : Σ _ : V, V × V) ∈ wedges L at hp
    change (⟨w, c, e⟩ : Σ _ : V, V × V) ∈ wedges L at hq
    have hab := congrArg (fun p : Σ _ : V, V × V => p.2) he
    simp only [f, dite_eq_left hp, dite_eq_left hq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨h₁, h₂, h₃⟩ := mem_offDiag.mp (mem_sigma.mp hp).2
    obtain ⟨h₄, h₅, _⟩ := mem_offDiag.mp (mem_sigma.mp hq).2
    have hvw := upper_unique hc hm (mem_lower.mp h₁) (mem_lower.mp h₂)
      (mem_lower.mp h₄) (mem_lower.mp h₅) h₃
    change v = w at hvw
    subst w
    rfl
  have surj := Finset.surjOn_of_injOn_of_card_le f hmap hinj (wedge_balance hc hm hr).ge
  have hmem : (⟨x, a, b⟩ : Σ _ : V, V × V) ∈ wedges U := by
    simp [wedges, ha, hb, hne]
  obtain ⟨⟨y, c, e⟩, hy, he⟩ := surj hmem
  change (⟨y, c, e⟩ : Σ _ : V, V × V) ∈ wedges L at hy
  have hab := congrArg (fun p : Σ _ : V, V × V => p.2) he
  simp only [f, dite_eq_left hy, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  obtain ⟨h₁, h₂, _⟩ := mem_offDiag.mp (mem_sigma.mp hy).2
  exact ⟨y, mem_lower.mp h₁, mem_lower.mp h₂⟩

private theorem no_single_lower (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {a : V} (ha : 2 ≤ d a) :
    2 ≤ (L a).card := by
  by_contra! hbad
  have hpos (v : V) (hv : 0 < d v) : 0 < (L v).card := by
    obtain ⟨p, hp⟩ := lower_exists hc hv
    exact card_pos.mpr ⟨p, mem_lower.mpr hp⟩
  let bad := (univ : Finset V).filter fun x => 2 ≤ d x ∧ (L x).card = 1
  have hmem : a ∈ bad := by
    simp only [bad, mem_filter, mem_univ, true_and]
    exact ⟨ha, by have := hpos a (by omega); omega⟩
  obtain ⟨v, hv, hvmax⟩ := exists_max_image bad d ⟨a, hmem⟩
  obtain ⟨hv₂, hvone⟩ : 2 ≤ d v ∧ (L v).card = 1 := by simpa [bad] using hv
  obtain ⟨p, hp⟩ := card_eq_one.mp hvone
  have hpv : p ⋖ v := mem_lower.mp (hp.symm ▸ mem_singleton_self p)
  have hvlower := hpv.2
  have hone (y : V) (hy : y ∈ U v) : ∃ q, q ∈ (U p).erase v ∧ q ⋖ y := by
    have hvy := mem_upper.mp hy
    have hyd := hvy.2
    have hypos := hpos y (by omega)
    have hynotone : (L y).card ≠ 1 := by
      intro h
      have hbad' : y ∈ bad := by simp [bad, h, show 2 ≤ d y by omega]
      have := hvmax y hbad'
      omega
    have hlt : ({v} : Finset V).card < (L y).card := by
      rw [card_singleton]
      omega
    obtain ⟨q, hq, hqne⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hne : q ≠ v := by simpa using hqne
    have hqy := mem_lower.mp hq
    obtain ⟨u, ⟨huv, huq⟩, _⟩ := lower_square hc hm hvy hqy hne.symm
    have hup : u = p := by simpa [hp] using (mem_lower.mpr huv)
    subst u
    exact ⟨q, mem_erase.mpr ⟨hne, mem_upper.mpr huq⟩, hqy⟩
  let f (y : V) : V := if hy : y ∈ U v then (hone y hy).choose else μ
  have hmap : Set.MapsTo f (U v) ((U p).erase v) := by
    intro y hy
    change y ∈ U v at hy
    change f y ∈ (U p).erase v
    simpa only [f, dite_eq_left hy] using (hone y hy).choose_spec.1
  have hinj : Set.InjOn f (U v) := by
    intro y hy z hz he
    change y ∈ U v at hy
    change z ∈ U v at hz
    have hq := (hone y hy).choose_spec
    have hq' := (hone z hz).choose_spec
    simp only [f, dite_eq_left hy, dite_eq_left hz] at he
    rw [← he] at hq'
    exact upper_unique hc hm (mem_upper.mp hy) hq.2 (mem_upper.mp hz) hq'.2
      (mem_erase.mp hq.1).1.symm
  have hcnt := Finset.card_le_card_of_injOn f hmap hinj
  rw [card_erase_of_mem (mem_upper.mpr hpv)] at hcnt
  have h₁ := degree_split hc hm hr p
  have h₂ := degree_split hc hm hr v
  have h₃ := hpos p (by omega)
  have h₄ := card_pos.mpr ⟨v, mem_upper.mpr hpv⟩
  omega

private theorem lower_root : L μ = ∅ := by
  ext x
  simp [Up]

private theorem lower_rank_one {a : V} (ha : d a = 1) (hc : G.Connected) :
    L a = {μ} := by
  ext v
  simp only [mem_lower, mem_singleton, Up, ha]
  exact ⟨fun h => (hc.dist_eq_zero_iff.mp (by have := h.2; omega)).symm,
    fun e => by subst v; exact ⟨dist_eq_one_iff_adj.mp ha, by simp⟩⟩

private theorem upper_root : U μ = G.neighborFinset μ := by
  ext x
  simp only [mem_upper, mem_neighborFinset, Up, dist_self, zero_add]
  exact ⟨And.left, fun h => ⟨h, (dist_eq_one_iff_adj.mpr h).symm⟩⟩

private theorem rank_two_lower (hc : G.Connected) (hm : Medico G μ)
    (hr : G.IsRegularOfDegree r) {v : V} (hv : d v = 2) :
    (L v).card = 2 := by
  have hl := no_single_lower hc hm hr hv.ge
  by_contra! hbad
  obtain ⟨a, ha⟩ := lower_exists hc (show 0 < d v by omega)
  have hd : d a = 1 := by have := ha.2; omega
  have hμa : μ ⋖ a := ⟨dist_eq_one_iff_adj.mp hd, by simpa using hd.symm⟩
  let others := (U μ).erase a
  have hex (q : V) (hq : q ∈ others) : ∃ y, a ⋖ y ∧ q ⋖ y := by
    obtain ⟨hq', hq''⟩ := mem_erase.mp hq
    exact upper_square hc hm hr hμa (mem_upper.mp hq'') hq'.symm
  let f (q : V) : V := if hq : q ∈ others then (hex q hq).choose else μ
  have hmap : Set.MapsTo f others (U a) := by
    intro q hq
    change q ∈ others at hq
    change f q ∈ U a
    simpa [f, hq] using (hex q hq).choose_spec.1
  have hsurj : Set.SurjOn f others (U a) := by
    intro y hy
    have hay := mem_upper.mp hy
    have hy₂ : d y = 2 := by have := hay.2; omega
    have hlt : ({a} : Finset V).card < (L y).card := by
      rw [card_singleton]; exact lt_of_lt_of_le (by decide) (no_single_lower hc hm hr hy₂.ge)
    obtain ⟨q, hqy, hqne⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hqy' := mem_lower.mp hqy
    have hq₁ : d q = 1 := by have := hqy'.2; omega
    have hne : q ≠ a := by simpa using hqne
    have hqmem : q ∈ others := by
      simp [others, hne, Up, hq₁, dist_eq_one_iff_adj.mp hq₁]
    refine ⟨q, hqmem, ?_⟩
    rw [show f q = (hex q hqmem).choose by simp [f, hqmem]]
    exact upper_unique hc hm (hex q hqmem).choose_spec.1 (hex q hqmem).choose_spec.2
      hay hqy' (by simpa [eq_comm] using hqne)
  have hdom : others.card = r - 1 := by
    dsimp [others]
    rw [card_erase_of_mem (mem_upper.mpr hμa), upper_root, card_neighborFinset_eq_degree, hr μ]
  have hcod : (U a).card = r - 1 := by
    have hh := degree_split hc hm hr a
    rw [lower_rank_one hd hc, card_singleton] at hh
    omega
  have hinj := Finset.injOn_of_surjOn_of_card_le f hmap hsurj (by rw [hdom, hcod])
  have hlt : ({a} : Finset V).card < (L v).card := by rw [card_singleton]; omega
  obtain ⟨b, hb, hba⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hlt' : ({a, b} : Finset V).card < (L v).card := lt_of_le_of_lt card_le_two (by omega)
  obtain ⟨c, hc', hcne⟩ := exists_mem_notMem_of_card_lt_card hlt'
  have hk (q : V) (hq : q ∈ L v) (hne : q ≠ a) : q ∈ others ∧ f q = v := by
    have hqv := mem_lower.mp hq
    have hq₁ : d q = 1 := by have := hqv.2; omega
    have hqmem : q ∈ others := by
      simp [others, hne, Up, hq₁, dist_eq_one_iff_adj.mp hq₁]
    refine ⟨hqmem, ?_⟩
    rw [show f q = (hex q hqmem).choose by simp [f, hqmem]]
    exact upper_unique hc hm (hex q hqmem).choose_spec.1 (hex q hqmem).choose_spec.2
      ha hqv hne.symm
  obtain ⟨hbm, hbval⟩ := hk b hb (by simpa using hba)
  have hcn : c ≠ a ∧ c ≠ b := by simpa using hcne
  obtain ⟨hcm, hcval⟩ := hk c hc' hcn.1
  exact hcn.2 (hinj hcm hbm (hcval.trans hbval.symm))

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
theorem yan_xie_huang_xu_problem_5_1 {V : Type*} [Finite V] (G : SimpleGraph V)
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
