/- GID: D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Prod]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.claim; result=D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.result; claim=D5/S3/Combinatorics/Graph/CartesianProduct/TepehLimitedDominationRefutation.claim
   digest: Two connected copies of a clique joined by a bridge to a path refute Tepeh Problem 14. -/

import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Prod

/-!
# Tepeh's Cartesian product question for 1-limited domination

A copy of the 11-vertex clique and a copy of the 10-vertex path joined by a
single edge have 1-limited domination number 15. Their graph has a Cartesian
square with a 1-limited dominating set of size 313, below 15 times 21.
<https://arxiv.org/html/2606.22428v2#Thmtheorem14>
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.CartesianProduct.TepehLimitedDominationRefutation

/-- A dominating set with at most one outside neighbor at each selected vertex. -/
noncomputable def IsOneLimitedDominating {V : Type*} [Fintype V]
    (G : SimpleGraph V) (D : Finset V) : Prop := by
  classical
  exact G.IsDominating (D : Set V) ∧ ∀ u ∈ D, ((G.neighborFinset u) \ D).card ≤ 1

/-- The minimum cardinality among 1-limited dominating sets. -/
noncomputable def gamma {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, IsOneLimitedDominating G D ∧ D.card = n}

/-- The universal positive answer to Tepeh's Problem 14. -/
def claim : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
      gamma (G □ H) = min (gamma G * Fintype.card W) (gamma H * Fintype.card V)

private theorem oneLimited_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) :
    IsOneLimitedDominating G D ↔
      (∀ u ∉ D, ∃ v ∈ D, G.Adj u v) ∧
      ∀ u ∈ D, ∀ v ∉ D, ∀ w ∉ D, G.Adj u v → G.Adj u w → v = w := by
  classical
  unfold IsOneLimitedDominating
  constructor
  · rintro ⟨hdom, hlimit⟩
    refine ⟨fun u hu => (hdom u).resolve_left hu, ?_⟩
    intro u hu v hv w hw huv huw
    exact (Finset.card_le_one.mp (hlimit u hu)) v
      (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hv⟩) w
      (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hw⟩)
  · rintro ⟨hdom, hlimit⟩
    constructor
    · intro u
      by_cases hu : u ∈ D
      · exact Or.inl hu
      · exact Or.inr (hdom u hu)
    · intro u hu
      apply Finset.card_le_one.mpr
      intro v hv w hw
      obtain ⟨hvadj, hvout⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨hwadj, hwout⟩ := Finset.mem_sdiff.mp hw
      exact hlimit u hu v hvout w hwout
        ((G.mem_neighborFinset u v).mp hvadj) ((G.mem_neighborFinset u w).mp hwadj)

private theorem gamma_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Finset V} (hD : IsOneLimitedDominating G D) : gamma G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

private theorem gamma_attained {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset V, IsOneLimitedDominating G D ∧ D.card = gamma G := by
  have h : IsOneLimitedDominating G (Finset.univ : Finset V) :=
    (oneLimited_iff G Finset.univ).mpr
      ⟨fun u hu => (hu (Finset.mem_univ u)).elim,
       fun _ _ v hv => (hv (Finset.mem_univ v)).elim⟩
  have hne : {n : ℕ | ∃ D : Finset V, IsOneLimitedDominating G D ∧ D.card = n}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, h, rfl⟩
  exact Nat.sInf_mem hne

private abbrev Vertex := Fin 21

private def clique : Finset Vertex := Finset.univ.filter fun x => x.val < 11
private def path : Finset Vertex := Finset.univ.filter fun x => 11 ≤ x.val

-- The labels of r and p₁ are 0 and 11 respectively.
private abbrev factorAdj (x y : Vertex) : Prop :=
  (x ∈ clique ∧ y ∈ clique ∧ x ≠ y) ∨
  (x ∈ path ∧ y ∈ path ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∨
  (x = 0 ∧ y = 11) ∨ (x = 11 ∧ y = 0)

private def factor : SimpleGraph Vertex where
  Adj := factorAdj
  symm := ⟨by
    intro x y h
    rcases h with ⟨hx, hy, hne⟩ | ⟨hx, hy, hstep⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, hx, hne.symm⟩
    · exact Or.inr (Or.inl ⟨hy, hx, hstep.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hx⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))⟩
  loopless := ⟨by
    intro x
    fin_cases x <;> decide⟩

private instance : DecidableRel factor.Adj := fun x y =>
  inferInstanceAs (Decidable (factorAdj x y))

private theorem factor_connected : factor.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable factor).mpr
  refine ⟨0, ?_⟩
  intro x
  have reachable (n : ℕ) : ∀ (hn : n < 21), factor.Reachable 0 ⟨n, hn⟩ := by
    induction n with
    | zero => intro hn; exact SimpleGraph.Reachable.rfl
    | succ n ih =>
      intro hn
      by_cases hclique : n + 1 < 11
      · have hne : (0 : Vertex) ≠ ⟨n + 1, hn⟩ := by
          intro he
          have he' := congrArg Fin.val he
          change 0 = n + 1 at he'
          omega
        exact (show factor.Adj 0 ⟨n + 1, hn⟩ from
          Or.inl ⟨by decide, by simp [clique, hclique], hne⟩).reachable
      · by_cases hbridge : n + 1 = 11
        · have he : (⟨n + 1, hn⟩ : Vertex) = 11 := Fin.ext hbridge
          exact (show factor.Adj 0 ⟨n + 1, hn⟩ from
            Or.inr (Or.inr (Or.inl ⟨rfl, he⟩))).reachable
        · have hpath : 11 ≤ n := by omega
          have hprev : n < 21 := by omega
          have hedge : factor.Adj ⟨n, hprev⟩ ⟨n + 1, hn⟩ :=
            Or.inr (Or.inl ⟨by simp [path, hpath],
              by simp [path, show 11 ≤ n + 1 by omega], Or.inl rfl⟩)
          exact (ih hprev).trans hedge.reachable
  exact reachable x.val x.isLt

private theorem clique_union_path : clique ∪ path = Finset.univ := by
  ext x
  simp only [clique, path, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  omega

private theorem clique_disjoint_path : Disjoint clique path := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hc : x.val < 11 := (Finset.mem_filter.mp hx).2
  have hp : 11 ≤ x.val := (Finset.mem_filter.mp hy).2
  omega

private theorem clique_omitted_le_one {D : Finset Vertex}
    (hD : IsOneLimitedDominating factor D) : (clique \ D).card ≤ 1 := by
  obtain ⟨hdom, hlimit⟩ := (oneLimited_iff factor D).mp hD
  have retained : ∃ c ∈ D, c ∈ clique := by
    by_contra hnone
    have hno (c : Vertex) (hc : c ∈ clique) : c ∉ D :=
      fun h => hnone ⟨c, h, hc⟩
    obtain ⟨c, hc, ha⟩ := hdom 1 (hno 1 (by decide))
    have hc' : c ∈ clique := by
      rcases ha with h | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h.2.1
      · exact ((show (1 : Vertex) ∉ path by decide) h.1).elim
      · exact ((show (1 : Vertex) ≠ 0 by decide) h).elim
      · exact ((show (1 : Vertex) ≠ 11 by decide) h).elim
    exact hno c hc' hc
  obtain ⟨c, hcD, hcC⟩ := retained
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haC, haD⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbC, hbD⟩ := Finset.mem_sdiff.mp hb
  exact hlimit c hcD a haD b hbD
    (Or.inl ⟨hcC, haC, fun h => haD (h ▸ hcD)⟩)
    (Or.inl ⟨hcC, hbC, fun h => hbD (h ▸ hcD)⟩)

private theorem path_omitted_le_retained_add_one {D : Finset Vertex}
    (hD : IsOneLimitedDominating factor D) :
    (path \ D).card ≤ (D ∩ path).card + 1 := by
  classical
  obtain ⟨hdom, hlimit⟩ := (oneLimited_iff factor D).mp hD
  let omitted := path \ D
  let retained := D ∩ path
  have neighbor (x : (omitted.erase 11 : Finset Vertex)) :
      ∃ y ∈ retained, factor.Adj x.val y := by
    obtain ⟨hx11, hx⟩ := Finset.mem_erase.mp x.property
    obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y, hyD, ha⟩ := hdom x.val hxD
    have hyP : y ∈ path := by
      rcases ha with h | h | ⟨h, _⟩ | ⟨h, _⟩
      · exact ((Finset.disjoint_left.mp clique_disjoint_path h.1 hxP)).elim
      · exact h.2.1
      · exact ((show (0 : Vertex) ∉ path by decide) (h ▸ hxP)).elim
      · exact (hx11 h).elim
    exact ⟨y, Finset.mem_inter.mpr ⟨hyD, hyP⟩, ha⟩
  let chooseNeighbor (x : (omitted.erase 11 : Finset Vertex)) : retained :=
    ⟨Classical.choose (neighbor x), (Classical.choose_spec (neighbor x)).1⟩
  have hcount : (omitted.erase 11).card ≤ retained.card := by
    apply Finset.card_le_card_of_injective (f := chooseNeighbor)
    intro x z heq
    have hxout := (Finset.mem_sdiff.mp (Finset.mem_erase.mp x.property).2).2
    have hzout := (Finset.mem_sdiff.mp (Finset.mem_erase.mp z.property).2).2
    have hxadj : factor.Adj x.val (chooseNeighbor x).val :=
      (Classical.choose_spec (neighbor x)).2
    have hzadj : factor.Adj z.val (chooseNeighbor x).val := by
      rw [heq]
      exact (Classical.choose_spec (neighbor z)).2
    apply Subtype.ext
    exact hlimit _ (Finset.mem_inter.mp (chooseNeighbor x).property).1
      _ hxout _ hzout hxadj.symm hzadj.symm
  change omitted.card ≤ retained.card + 1
  by_cases h : (11 : Vertex) ∈ omitted
  · rw [← Finset.card_erase_add_one h]
    exact Nat.add_le_add_right hcount 1
  · rw [Finset.erase_eq_of_notMem h] at hcount
    omega

private theorem factor_lower {D : Finset Vertex} (hD : IsOneLimitedDominating factor D) :
    15 ≤ D.card := by
  have hc := clique_omitted_le_one hD
  have hp := path_omitted_le_retained_add_one hD
  have hcCard : clique.card = 11 := by decide
  have hpCard : path.card = 10 := by decide
  rw [Finset.card_sdiff, hcCard] at hc
  rw [Finset.card_sdiff, hpCard] at hp
  have hcc := Finset.card_le_card (Finset.inter_subset_right : D ∩ clique ⊆ clique)
  have hpc := Finset.card_le_card (Finset.inter_subset_right : D ∩ path ⊆ path)
  rw [hcCard] at hcc
  rw [hpCard] at hpc
  have hdis : Disjoint (D ∩ clique) (D ∩ path) :=
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp clique_disjoint_path
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have hsplit : D ∩ clique ∪ D ∩ path = D := by
    rw [← Finset.inter_union_distrib_left, clique_union_path, Finset.inter_univ]
  have hcard : (D ∩ clique).card + (D ∩ path).card = D.card := by
    rw [← Finset.card_union_of_disjoint hdis, hsplit]
  omega

private def neighborsIn (x : Vertex) (S : Finset Vertex) : Finset Vertex :=
  S.filter (factor.Adj x)

private def factorOmissions : Finset Vertex := {0, 11, 14, 15, 18, 19}
private def factorD : Finset Vertex := Finset.univ \ factorOmissions

private theorem factorD_dom (x : Vertex) :
    x ∉ factorD → ∃ y ∈ factorD, factor.Adj x y := by
  fin_cases x <;> decide

private theorem factorD_neighbor_card (x : Vertex) :
    x ∈ factorD → (neighborsIn x factorOmissions).card ≤ 1 := by
  fin_cases x <;> decide

private theorem factorD_feasible : IsOneLimitedDominating factor factorD := by
  apply (oneLimited_iff factor factorD).mpr
  refine ⟨factorD_dom, ?_⟩
  intro x hx y hy z hz hxy hxz
  have hyO : y ∈ factorOmissions := by simpa [factorD] using hy
  have hzO : z ∈ factorOmissions := by simpa [factorD] using hz
  exact (Finset.card_le_one.mp (factorD_neighbor_card x hx)) y
    (Finset.mem_filter.mpr ⟨hyO, hxy⟩) z (Finset.mem_filter.mpr ⟨hzO, hxz⟩)

private theorem gamma_factor : gamma factor = 15 := by
  obtain ⟨D, hD, hcard⟩ := gamma_attained factor
  have hlower := factor_lower hD
  rw [hcard] at hlower
  have hupper := gamma_le factorD_feasible
  rw [show factorD.card = 15 by decide] at hupper
  exact le_antisymm hupper hlower

private def stripe : Finset Vertex := {13, 16, 17, 20}
private theorem stripe_disjoint_clique : Disjoint stripe clique := by decide

private def firstRectangle : Finset (Vertex × Vertex) := stripe.product Finset.univ
private def secondRectangle : Finset (Vertex × Vertex) := clique.product stripe
private def productD : Finset (Vertex × Vertex) :=
  Finset.univ \ (firstRectangle ∪ secondRectangle)

private theorem mem_productD (x y : Vertex) :
    (x, y) ∈ productD ↔ ¬ (x ∈ stripe ∨ (x ∈ clique ∧ y ∈ stripe)) := by
  simp only [productD, firstRectangle, secondRectangle, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, Finset.product_eq_sprod, Finset.mem_product, and_true, true_and]

private theorem stripe_escape (x : Vertex) :
    x ∈ stripe → ∃ z : Vertex, z ∉ stripe ∧ z ∉ clique ∧ factor.Adj x z := by
  fin_cases x <;> decide

private theorem clique_avoids_stripe (x : Vertex) :
    x ∈ clique → ∀ z : Vertex, z ∈ stripe → ¬ factor.Adj x z := by
  fin_cases x <;> decide

private theorem stripe_neighbor_card (x : Vertex) :
    x ∉ stripe → (neighborsIn x stripe).card ≤ 1 := by
  fin_cases x <;> decide

private theorem stripe_clique_neighbor_card (x : Vertex) :
    x ∉ clique → x ∉ stripe → (neighborsIn x (stripe ∪ clique)).card ≤ 1 := by
  fin_cases x <;> decide

private theorem productD_dominates :
    ∀ p ∉ productD, ∃ q ∈ productD, (factor □ factor).Adj p q := by
  rintro ⟨x, y⟩ hp
  have hout : x ∈ stripe ∨ (x ∈ clique ∧ y ∈ stripe) :=
    Classical.not_not.mp (fun h => hp ((mem_productD x y).mpr h))
  rcases hout with hx | ⟨hxC, hy⟩
  · obtain ⟨z, hzS, hzC, hxz⟩ := stripe_escape x hx
    exact ⟨(z, y), (mem_productD z y).mpr (fun h => h.elim hzS (fun h' => hzC h'.1)),
      SimpleGraph.boxProd_adj_left.mpr hxz⟩
  · have hxS : x ∉ stripe := Finset.disjoint_left.mp stripe_disjoint_clique.symm hxC
    obtain ⟨z, hzS, _, hyz⟩ := stripe_escape y hy
    exact ⟨(x, z), (mem_productD x z).mpr (fun h => h.elim hxS (fun h' => hzS h'.2)),
      SimpleGraph.boxProd_adj_right.mpr hyz⟩

private theorem productD_feasible : IsOneLimitedDominating (factor □ factor) productD := by
  apply (oneLimited_iff (factor □ factor) productD).mpr
  refine ⟨productD_dominates, ?_⟩
  rintro ⟨x, y⟩ hxy u hu v hv hau hav
  have inside := (mem_productD x y).mp hxy
  have hxS : x ∉ stripe := fun hx => inside (Or.inl hx)
  have outside (q : Vertex × Vertex) (hq : q ∉ productD) :
      q.1 ∈ stripe ∨ (q.1 ∈ clique ∧ q.2 ∈ stripe) :=
    Classical.not_not.mp (fun h => hq ((mem_productD q.1 q.2).mpr h))
  by_cases hxC : x ∈ clique
  · have hyS : y ∉ stripe := fun h => inside (Or.inr ⟨hxC, h⟩)
    have column (q : Vertex × Vertex) (hq : q ∉ productD)
        (ha : (factor □ factor).Adj (x, y) q) :
        q.1 = x ∧ q.2 ∈ neighborsIn y stripe := by
      rcases SimpleGraph.boxProd_adj.mp ha with ⟨ha, he⟩ | ⟨ha, he⟩
      · rcases outside q hq with hqS | ⟨_, hqS⟩
        · exact (clique_avoids_stripe x hxC q.1 hqS ha).elim
        · have hy : y = q.2 := he
          exact (hyS (hy.symm ▸ hqS)).elim
      · have hx : x = q.1 := he
        have hqS : q.2 ∈ stripe := (outside q hq).elim
          (fun h => (hxS (hx.symm ▸ h)).elim) And.right
        exact ⟨hx.symm, Finset.mem_filter.mpr ⟨hqS, ha⟩⟩
    have hcu := column u hu hau
    have hcv := column v hv hav
    exact Prod.ext (hcu.1.trans hcv.1.symm)
      ((Finset.card_le_one.mp (stripe_neighbor_card y hyS)) _ hcu.2 _ hcv.2)
  · let rowOmissions := if y ∈ stripe then stripe ∪ clique else stripe
    have hcard : (neighborsIn x rowOmissions).card ≤ 1 := by
      by_cases hyS : y ∈ stripe
      · simpa [rowOmissions, hyS] using stripe_clique_neighbor_card x hxC hxS
      · simpa [rowOmissions, hyS] using stripe_neighbor_card x hxS
    have mem_row (z : Vertex) :
        z ∈ rowOmissions ↔ z ∈ stripe ∨ (z ∈ clique ∧ y ∈ stripe) := by
      by_cases hyS : y ∈ stripe <;> simp [rowOmissions, hyS]
    have row (q : Vertex × Vertex) (hq : q ∉ productD)
        (ha : (factor □ factor).Adj (x, y) q) :
        q.2 = y ∧ q.1 ∈ neighborsIn x rowOmissions := by
      rcases SimpleGraph.boxProd_adj.mp ha with ⟨ha, he⟩ | ⟨_, he⟩
      · have he' : q.2 = y := he.symm
        have hrow := outside q hq
        rw [he'] at hrow
        exact ⟨he', Finset.mem_filter.mpr ⟨(mem_row q.1).mpr hrow, ha⟩⟩
      · have hx : x = q.1 := he
        rcases outside q hq with hqS | ⟨hqC, _⟩
        · exact (hxS (hx.symm ▸ hqS)).elim
        · exact (hxC (hx.symm ▸ hqC)).elim
    have hru := row u hu hau
    have hrv := row v hv hav
    exact Prod.ext ((Finset.card_le_one.mp hcard) _ hru.2 _ hrv.2)
      (hru.1.trans hrv.1.symm)

private theorem productD_card : productD.card = 313 := by
  have hdis : Disjoint firstRectangle secondRectangle := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp stripe_disjoint_clique
      (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1
  have hfirst : firstRectangle.card = 84 := by
    rw [firstRectangle, Finset.product_eq_sprod, Finset.card_product]
    decide
  have hsecond : secondRectangle.card = 44 := by
    rw [secondRectangle, Finset.product_eq_sprod, Finset.card_product]
    decide
  rw [productD, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hdis, hfirst, hsecond, Finset.card_univ, Fintype.card_prod]
  have horder : Fintype.card Vertex = 21 := by decide
  rw [horder]

/-- The 313-vertex product witness makes the proposed equality false. -/
theorem result : ¬ claim := by
  intro hclaim
  have hformula := hclaim Vertex Vertex factor factor factor_connected factor_connected
  have horder : Fintype.card Vertex = 21 := by decide
  rw [gamma_factor, horder, min_self] at hformula
  have hupper := gamma_le productD_feasible
  rw [productD_card, hformula] at hupper
  omega

end D5.S3.Combinatorics.Graph.CartesianProduct.TepehLimitedDominationRefutation
