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
import Mathlib.Data.Fintype.Sum

/-!
# Tepeh's Cartesian product question for 1-limited domination

A clique of order `c ≥ 11` and a ten-vertex path joined by a single edge
have 1-limited domination number `c + 4`. The Cartesian square has a 1-limited
dominating set of size `c^2 + 12 * c + 60`, giving a deficit of at least
`2 * (c - 10)` from the proposed value.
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

private abbrev Vertex (u : ℕ) := Fin (u + 11) ⊕ Fin 10

variable {u : ℕ}

private def clique : Finset (Vertex u) := Finset.univ.disjSum ∅
private def path : Finset (Vertex u) := (∅ : Finset (Fin (u + 11))).disjSum Finset.univ

private def pathAdj (i j : Fin 10) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private instance (i j : Fin 10) : Decidable (pathAdj i j) :=
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

-- The bridge joins the zero vertices of the two summands.
private def factorAdj : Vertex u → Vertex u → Prop
  | .inl a, .inl b => a ≠ b
  | .inr i, .inr j => pathAdj i j
  | .inl a, .inr i => a = 0 ∧ i = 0
  | .inr i, .inl a => a = 0 ∧ i = 0

private def factor (u : ℕ) : SimpleGraph (Vertex u) where
  Adj := factorAdj
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl a => exact fun h => h rfl
    | inr i => change ¬ pathAdj i i; simp [pathAdj]⟩

private instance : DecidableRel (factor u).Adj := fun x y => by
  cases x <;> cases y
  · exact inferInstanceAs (Decidable (_ ≠ _))
  · exact inferInstanceAs (Decidable (_ = 0 ∧ _ = 0))
  · exact inferInstanceAs (Decidable (_ = 0 ∧ _ = 0))
  · exact inferInstanceAs (Decidable (pathAdj _ _))

private theorem factor_connected (u : ℕ) : (factor u).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (factor u)).mpr
  refine ⟨.inl 0, ?_⟩
  intro x
  cases x with
  | inl a =>
    by_cases ha : a = 0
    · subst a
      exact SimpleGraph.Reachable.rfl
    · exact (show (factor u).Adj (.inl 0) (.inl a) from Ne.symm ha).reachable
  | inr i =>
    have bridge : (factor u).Adj (.inl 0) (.inr 0) := ⟨rfl, rfl⟩
    have reachable (n : ℕ) : ∀ (hn : n < 10),
        (factor u).Reachable (.inr 0) (.inr ⟨n, hn⟩) := by
      induction n with
      | zero => intro hn; exact SimpleGraph.Reachable.rfl
      | succ n ih =>
        intro hn
        have hprev : n < 10 := by omega
        have hedge : (factor u).Adj (.inr ⟨n, hprev⟩) (.inr ⟨n + 1, hn⟩) :=
          Or.inl rfl
        exact (ih hprev).trans hedge.reachable
    exact bridge.reachable.trans (reachable i.val i.isLt)

private theorem clique_union_path : clique (u := u) ∪ path = Finset.univ := by
  ext (a | i) <;> simp [clique, path]

private theorem clique_disjoint_path : Disjoint (clique (u := u)) path := by
  simpa [clique, path] using
    Finset.disjoint_map_inl_map_inr (Finset.univ : Finset (Fin (u + 11)))
      (Finset.univ : Finset (Fin 10))

private theorem clique_one_ne_zero : (1 : Fin (u + 11)) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  change 1 = 0 at hval
  omega

private theorem clique_omitted_le_one {D : Finset (Vertex u)}
    (hD : IsOneLimitedDominating (factor u) D) : (clique \ D).card ≤ 1 := by
  obtain ⟨hdom, hlimit⟩ := (oneLimited_iff (factor u) D).mp hD
  have retained : ∃ a : Fin (u + 11), Sum.inl a ∈ D := by
    by_contra hnone
    obtain ⟨y, hyD, ha⟩ := hdom (.inl 1) (fun h => hnone ⟨1, h⟩)
    cases y with
    | inl b => exact hnone ⟨b, hyD⟩
    | inr i => exact clique_one_ne_zero ha.1
  obtain ⟨a, haD⟩ := retained
  apply Finset.card_le_one.mpr
  rintro (b | i) hb (c | j) hc
  · have hbD := (Finset.mem_sdiff.mp hb).2
    have hcD := (Finset.mem_sdiff.mp hc).2
    apply hlimit (.inl a) haD (.inl b) hbD (.inl c) hcD
    · exact fun he => hbD (he ▸ haD)
    · exact fun he => hcD (he ▸ haD)
  · simpa [clique] using (Finset.mem_sdiff.mp hc).1
  · simpa [clique] using (Finset.mem_sdiff.mp hb).1
  · simpa [clique] using (Finset.mem_sdiff.mp hb).1

private theorem path_omitted_le_retained_add_one {D : Finset (Vertex u)}
    (hD : IsOneLimitedDominating (factor u) D) :
    (path \ D).card ≤ (D ∩ path).card + 1 := by
  classical
  obtain ⟨hdom, hlimit⟩ := (oneLimited_iff (factor u) D).mp hD
  let omitted := path \ D
  let retained := D ∩ path
  have neighbor (x : (omitted.erase (Sum.inr 0))) :
      ∃ y ∈ retained, (factor u).Adj x.val y := by
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp x.property
    obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y, hyD, ha⟩ := hdom x.val hxD
    have hyP : y ∈ path := by
      rcases x with ⟨a | i, hx⟩
      · simp [path] at hxP
      · cases y with
        | inl a =>
          have hi : i = 0 := ha.2
          exact (hx0 (congrArg Sum.inr hi)).elim
        | inr j => simp [path]
    exact ⟨y, Finset.mem_inter.mpr ⟨hyD, hyP⟩, ha⟩
  let chooseNeighbor (x : (omitted.erase (Sum.inr 0))) : retained :=
    ⟨Classical.choose (neighbor x), (Classical.choose_spec (neighbor x)).1⟩
  have hcount : (omitted.erase (Sum.inr 0)).card ≤ retained.card := by
    apply Finset.card_le_card_of_injective (f := chooseNeighbor)
    intro x z heq
    have hxout := (Finset.mem_sdiff.mp (Finset.mem_erase.mp x.property).2).2
    have hzout := (Finset.mem_sdiff.mp (Finset.mem_erase.mp z.property).2).2
    have hxadj : (factor u).Adj x.val (chooseNeighbor x).val :=
      (Classical.choose_spec (neighbor x)).2
    have hzadj : (factor u).Adj z.val (chooseNeighbor x).val := by
      rw [heq]
      exact (Classical.choose_spec (neighbor z)).2
    apply Subtype.ext
    exact hlimit _ (Finset.mem_inter.mp (chooseNeighbor x).property).1
      _ hxout _ hzout hxadj.symm hzadj.symm
  change omitted.card ≤ retained.card + 1
  by_cases h : Sum.inr 0 ∈ omitted
  · rw [← Finset.card_erase_add_one h]
    exact Nat.add_le_add_right hcount 1
  · rw [Finset.erase_eq_of_notMem h] at hcount
    omega

private theorem factor_lower {D : Finset (Vertex u)}
    (hD : IsOneLimitedDominating (factor u) D) : u + 11 + 4 ≤ D.card := by
  have hc := clique_omitted_le_one hD
  have hp := path_omitted_le_retained_add_one hD
  have hcCard : (clique (u := u)).card = u + 11 := by simp [clique]
  have hpCard : (path (u := u)).card = 10 := by simp [path]
  rw [Finset.card_sdiff, hcCard] at hc
  rw [Finset.card_sdiff, hpCard] at hp
  have hdis : Disjoint (D ∩ clique) (D ∩ path) :=
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp clique_disjoint_path
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have hsplit : D ∩ clique ∪ D ∩ path = D := by
    rw [← Finset.inter_union_distrib_left, clique_union_path, Finset.inter_univ]
  have hcard : (D ∩ clique).card + (D ∩ path).card = D.card := by
    rw [← Finset.card_union_of_disjoint hdis, hsplit]
  omega

private def pathOmissions : Finset (Fin 10) := {0, 3, 4, 7, 8}
private def factorOmissions : Finset (Vertex u) := ({0} : Finset (Fin (u + 11))).disjSum pathOmissions
private def factorD : Finset (Vertex u) := Finset.univ \ factorOmissions

private theorem factorD_dom (x : Vertex u) :
    x ∉ factorD → ∃ y ∈ factorD, (factor u).Adj x y := by
  intro hx
  cases x with
  | inl a =>
    have ha : a = 0 := by simpa [factorD, factorOmissions] using hx
    subst a
    exact ⟨.inl 1, by simp [factorD, factorOmissions],
      Ne.symm clique_one_ne_zero⟩
  | inr i =>
    have hi : i ∈ pathOmissions := by simpa [factorD, factorOmissions] using hx
    have pathDom : ∀ i ∈ pathOmissions, ∃ j ∉ pathOmissions, pathAdj i j := by decide
    obtain ⟨j, hj, ha⟩ := pathDom i hi
    exact ⟨.inr j, by simpa [factorD, factorOmissions] using hj, ha⟩

private theorem factorD_feasible : IsOneLimitedDominating (factor u) factorD := by
  apply (oneLimited_iff (factor u) factorD).mpr
  refine ⟨factorD_dom, ?_⟩
  have pathLimit : ∀ i ∉ pathOmissions, ∀ j ∈ pathOmissions, ∀ k ∈ pathOmissions,
      pathAdj i j → pathAdj i k → j = k := by decide
  have outside (x : Vertex u) (hx : x ∈ factorD) (y : Vertex u)
      (hy : y ∉ factorD) (ha : (factor u).Adj x y) :
      match x, y with
      | .inl _, .inl b => b = 0
      | .inr _, .inr j => j ∈ pathOmissions
      | _, _ => False := by
    cases x <;> cases y
    · simpa [factorD, factorOmissions] using hy
    · simp [factorD, factorOmissions, ha.1] at hx
    · have hzero : (0 : Fin 10) ∈ pathOmissions := by decide
      simp [factorD, factorOmissions, ha.2, hzero] at hx
    · simpa [factorD, factorOmissions] using hy
  rintro (a | i) hx (b | j) hy (c | k) hz hxy hxz
  · exact congrArg Sum.inl ((outside _ hx _ hy hxy).trans (outside _ hx _ hz hxz).symm)
  · exact (outside _ hx _ hz hxz).elim
  · exact (outside _ hx _ hy hxy).elim
  · exact (outside _ hx _ hy hxy).elim
  · exact (outside _ hx _ hy hxy).elim
  · exact (outside _ hx _ hy hxy).elim
  · exact (outside _ hx _ hz hxz).elim
  · have hi : i ∉ pathOmissions := by simpa [factorD, factorOmissions] using hx
    exact congrArg Sum.inr (pathLimit i hi j (outside _ hx _ hy hxy) k
      (outside _ hx _ hz hxz) hxy hxz)

private theorem gamma_factor : gamma (factor u) = u + 11 + 4 := by
  obtain ⟨D, hD, hcard⟩ := gamma_attained (factor u)
  have hlower := factor_lower hD
  rw [hcard] at hlower
  have hupper := gamma_le (factorD_feasible (u := u))
  have hcardD : (factorD (u := u)).card = u + 11 + 4 := by
    rw [factorD, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have ho : (factorOmissions (u := u)).card = 6 := by
      simp [factorOmissions, show pathOmissions.card = 5 by decide]
    simp [ho]
  rw [hcardD] at hupper
  exact le_antisymm hupper hlower

private def pathStripe : Finset (Fin 10) := {2, 5, 6, 9}
private def stripe : Finset (Vertex u) := (∅ : Finset (Fin (u + 11))).disjSum pathStripe

private theorem stripe_disjoint_clique : Disjoint (stripe (u := u)) clique := by
  simpa [clique, stripe] using
    (Finset.disjoint_map_inl_map_inr (Finset.univ : Finset (Fin (u + 11))) pathStripe).symm

private def neighborsIn (x : Vertex u) (S : Finset (Vertex u)) : Finset (Vertex u) :=
  S.filter ((factor u).Adj x)

private def firstRectangle : Finset (Vertex u × Vertex u) := stripe.product Finset.univ
private def secondRectangle : Finset (Vertex u × Vertex u) := clique.product stripe
private def productD : Finset (Vertex u × Vertex u) :=
  Finset.univ \ (firstRectangle ∪ secondRectangle)

private theorem mem_productD (x y : Vertex u) :
    (x, y) ∈ productD ↔ ¬ (x ∈ stripe ∨ (x ∈ clique ∧ y ∈ stripe)) := by
  simp only [productD, firstRectangle, secondRectangle, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_union, Finset.product_eq_sprod, Finset.mem_product, and_true, true_and]

private theorem stripe_escape (x : Vertex u) :
    x ∈ stripe → ∃ z : Vertex u, z ∉ stripe ∧ z ∉ clique ∧ (factor u).Adj x z := by
  intro hx
  cases x with
  | inl a => simp [stripe] at hx
  | inr i =>
    have escape : ∀ i ∈ pathStripe, ∃ j ∉ pathStripe, pathAdj i j := by decide
    obtain ⟨j, hj, ha⟩ := escape i (by simpa [stripe] using hx)
    exact ⟨.inr j, by simpa [stripe] using hj, by simp [clique], ha⟩

private theorem clique_avoids_stripe (x : Vertex u) :
    x ∈ clique → ∀ z : Vertex u, z ∈ stripe → ¬ (factor u).Adj x z := by
  rintro hx (a | i) hz ha
  · simp [stripe] at hz
  · cases x with
    | inl b =>
      have hi : i = 0 := ha.2
      have hzero : (0 : Fin 10) ∉ pathStripe := by decide
      exact hzero (hi ▸ (by simpa [stripe] using hz))
    | inr j => simp [clique] at hx

private theorem stripe_clique_neighbor_card (x : Vertex u) :
    x ∉ clique → x ∉ stripe → (neighborsIn x (stripe ∪ clique)).card ≤ 1 := by
  intro hxC hxS
  cases x with
  | inl a => exact (hxC (by simp [clique])).elim
  | inr i =>
    let bridgeNeighbors : Finset (Fin (u + 11)) := if i = 0 then {0} else ∅
    have hsplit : neighborsIn (.inr i) (stripe ∪ clique) =
        bridgeNeighbors.disjSum (pathStripe.filter (pathAdj i)) := by
      ext (a | j)
      · change (Sum.inl a ∈ (stripe ∪ clique).filter ((factor u).Adj (.inr i))) ↔ _
        simp only [Finset.mem_filter, Finset.mem_union, stripe, clique, Finset.inl_mem_disjSum,
          Finset.notMem_empty, Finset.mem_univ, false_or, true_and]
        change a = 0 ∧ i = 0 ↔ a ∈ bridgeNeighbors
        by_cases hi : i = 0 <;> simp [bridgeNeighbors, hi]
      · change (Sum.inr j ∈ (stripe ∪ clique).filter ((factor u).Adj (.inr i))) ↔ _
        simp only [Finset.mem_filter, Finset.mem_union, stripe, clique, Finset.inr_mem_disjSum,
          Finset.notMem_empty, or_false]
        rfl
    have hbridge : bridgeNeighbors.card = if i = 0 then 1 else 0 := by
      by_cases hi : i = 0 <;> simp [bridgeNeighbors, hi]
    have pathLimit : ∀ i ∉ pathStripe,
        (if i = 0 then 1 else 0) + (pathStripe.filter (pathAdj i)).card ≤ 1 := by decide
    rw [hsplit, Finset.card_disjSum, hbridge]
    exact pathLimit i (by simpa [stripe] using hxS)

private theorem stripe_neighbor_card (x : Vertex u) :
    x ∉ stripe → (neighborsIn x stripe).card ≤ 1 := by
  intro hxS
  by_cases hxC : x ∈ clique
  · have hnone : neighborsIn x stripe = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ hz => clique_avoids_stripe x hxC _ hz
    simp [hnone]
  · have hsub : neighborsIn x stripe ⊆ neighborsIn x (stripe ∪ clique) :=
      Finset.filter_subset_filter ((factor u).Adj x) Finset.subset_union_left
    exact (Finset.card_le_card hsub).trans (stripe_clique_neighbor_card x hxC hxS)

private theorem productD_dominates :
    ∀ p ∉ productD (u := u), ∃ q ∈ productD, (factor u □ factor u).Adj p q := by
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

private theorem productD_feasible : IsOneLimitedDominating (factor u □ factor u) productD := by
  apply (oneLimited_iff (factor u □ factor u) productD).mpr
  refine ⟨productD_dominates, ?_⟩
  rintro ⟨x, y⟩ hxy p hp q hq hap haq
  have inside := (mem_productD x y).mp hxy
  have hxS : x ∉ stripe := fun hx => inside (Or.inl hx)
  have outside (q : Vertex u × Vertex u) (hq : q ∉ productD) :
      q.1 ∈ stripe ∨ (q.1 ∈ clique ∧ q.2 ∈ stripe) :=
    Classical.not_not.mp (fun h => hq ((mem_productD q.1 q.2).mpr h))
  by_cases hxC : x ∈ clique
  · have hyS : y ∉ stripe := fun h => inside (Or.inr ⟨hxC, h⟩)
    have column (q : Vertex u × Vertex u) (hq : q ∉ productD)
        (ha : (factor u □ factor u).Adj (x, y) q) :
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
    have hcu := column p hp hap
    have hcv := column q hq haq
    exact Prod.ext (hcu.1.trans hcv.1.symm)
      ((Finset.card_le_one.mp (stripe_neighbor_card y hyS)) _ hcu.2 _ hcv.2)
  · let rowOmissions : Finset (Vertex u) := if y ∈ stripe then stripe ∪ clique else stripe
    have hcard : (neighborsIn x rowOmissions).card ≤ 1 := by
      by_cases hyS : y ∈ stripe
      · simpa [rowOmissions, hyS] using stripe_clique_neighbor_card x hxC hxS
      · simpa [rowOmissions, hyS] using stripe_neighbor_card x hxS
    have mem_row (z : Vertex u) :
        z ∈ rowOmissions ↔ z ∈ stripe ∨ (z ∈ clique ∧ y ∈ stripe) := by
      by_cases hyS : y ∈ stripe <;> simp [rowOmissions, hyS]
    have row (q : Vertex u × Vertex u) (hq : q ∉ productD)
        (ha : (factor u □ factor u).Adj (x, y) q) :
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
    have hru := row p hp hap
    have hrv := row q hq haq
    exact Prod.ext ((Finset.card_le_one.mp hcard) _ hru.2 _ hrv.2)
      (hru.1.trans hrv.1.symm)

private theorem vertex_card (u : ℕ) : Fintype.card (Vertex u) = u + 11 + 10 := by
  simp [Vertex]

private theorem productD_card : (productD (u := u)).card = (u + 11)^2 + 12 * (u + 11) + 60 := by
  have hdis : Disjoint (firstRectangle (u := u)) secondRectangle := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp stripe_disjoint_clique
      (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1
  have hstripe : (stripe (u := u)).card = 4 := by
    simp [stripe, show pathStripe.card = 4 by decide]
  have hclique : (clique (u := u)).card = u + 11 := by simp [clique]
  rw [productD, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hdis, firstRectangle, secondRectangle]
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
    Fintype.card_prod, vertex_card, hstripe, hclique]
  apply Nat.sub_eq_of_eq_add
  ring

private theorem product_deficit (u : ℕ) :
    gamma (factor u □ factor u) + 2 * (u + 11 - 10) ≤
      gamma (factor u) * Fintype.card (Vertex u) := by
  calc
    _ ≤ (productD (u := u)).card + 2 * (u + 11 - 10) :=
      Nat.add_le_add_right (gamma_le (productD_feasible (u := u))) _
    _ = gamma (factor u) * Fintype.card (Vertex u) := by
      rw [productD_card, gamma_factor, vertex_card, show u + 11 - 10 = u + 1 by omega]
      ring

/-- The 11-vertex clique instance gives a deficit of at least two. -/
theorem result : ¬ claim := by
  intro hclaim
  have hformula := hclaim (Vertex 0) (Vertex 0) (factor 0) (factor 0)
    (factor_connected 0) (factor_connected 0)
  rw [min_self] at hformula
  have hdeficit := product_deficit 0
  rw [hformula] at hdeficit
  exact (Nat.not_lt_of_ge hdeficit) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1))

end D5.S3.Combinatorics.Graph.CartesianProduct.TepehLimitedDominationRefutation
