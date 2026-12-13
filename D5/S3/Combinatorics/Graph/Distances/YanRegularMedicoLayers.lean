/- GID: D5/S3/Combinatorics/Graph/Distances/YanRegularMedicoLayers
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/YanRegularMedicoLayers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Convexity/yanxiehuangxu2026median]
   utility: none
   digest: Regularity balances rooted wedges and forces two predecessors at rank two. -/

module

import D5.S3.Combinatorics.Graph.Distances.MedicoPartialCube
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted layer counts for Problem 5.1

The lower-square map pairs the upper and lower wedges. For regular graphs,
equal wedge counts give upward square completion. Comparing successor counts
rules out a sole predecessor above rank one and a third predecessor at rank two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube

open SimpleGraph Finset
open MedicoConvexSubgraph (Between Median Medico)

noncomputable section
open scoped Classical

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

end
end D5.S3.Combinatorics.Graph.Distances.YanRegularMedicoHypercube
