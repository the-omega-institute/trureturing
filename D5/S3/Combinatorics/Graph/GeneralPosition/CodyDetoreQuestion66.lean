/- GID: D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Two colors with clique components characterize Cody–Detore (3,2)-perfection. -/

import D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion67Refutation
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto

/-! Cody–Detore Question 6.6, including the empty induced subgraph conventions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66

open CodyDetoreQuestion67Refutation (Geodesic MetricClique Proper HasColoring CliqueSize)

universe u
variable {V : Type u} (G : SimpleGraph V)

open scoped Classical in
/-- The perfection equality on one graph. The optional zero palette is permitted
only on an empty vertex type. -/
def PerfectionEquality (allowZero : Bool) : Prop :=
  ∃ ω χ : ℕ, IsGreatest (CliqueSize G 3 2) ω ∧
    IsLeast {c | HasColoring G 3 2 c ∨ (allowZero = true ∧ IsEmpty V ∧ c = 0)} χ ∧
    χ = (ω + 1) / 2

/-- The vertex set admits a two-coloring in which each monochromatic
connected component is a clique. A color may be unused. -/
def ClusterBicolorable : Prop :=
  ∃ f : V → Fin 2, ∀ i : Fin 2,
    ∀ C : (G.induce {v | f v = i}).ConnectedComponent,
      (G.induce {v | f v = i}).IsClique C.supp

/-- Three-element sets contained in a shortest path of length at most two. -/
private def GeoTriple (t : Finset V) : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b,
    Geodesic p 2 ∧ ∀ x ∈ t, x ∈ p.support

open scoped Classical in
private def InducedP3 (t : Finset V) : Prop :=
  ∃ a b c : V, t = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c

open scoped Classical in
private lemma triple_card {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

private theorem geodesic_iff_inducedP3 (t : Finset V) (ht : t.card = 3) :
    GeoTriple G t ↔ InducedP3 G t := by
  classical
  constructor
  · rintro ⟨a, c, p, ⟨hd, hlen⟩, hsub⟩
    have hp := p.isPath_of_length_eq_dist hd
    have hsubset : t ⊆ p.support.toFinset := fun x hx => List.mem_toFinset.mpr (hsub x hx)
    have hcard : 3 ≤ p.length + 1 := by
      rw [← ht, ← SimpleGraph.Walk.length_support]
      exact (Finset.card_le_card hsubset).trans (List.toFinset_card_le _)
    have htlen : p.length = 2 := by omega
    cases p with
    | nil => simp at htlen
    | cons hab q =>
      cases q with
      | nil => simp at htlen
      | cons hbc r =>
        cases r with
        | cons h r => simp at htlen
        | nil =>
          have ht' : t = _ := Finset.eq_of_subset_of_card_le hsubset (by
            rw [ht]
            exact List.toFinset_card_le _)
          refine ⟨_, _, _, by simpa using ht', hab, hbc, ?_, ?_⟩
          · have h₀ := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.nodup_cons, List.mem_cons] at h₀
            exact fun h => h₀.1 (Or.inr (Or.inl h))
          · intro h
            have h1 := G.dist_eq_one_iff_adj.mpr h
            omega
  · rintro ⟨a, b, c, rfl, hab, hbc, hac, hnac⟩
    let p : G.Walk a c := .cons hab (.cons hbc .nil)
    have hdist : G.edist a c = 2 :=
      G.edist_eq_two_iff.mpr ⟨hac, hnac, b, G.mem_commonNeighbors.mpr ⟨hab, hbc.symm⟩⟩
    have hnat : G.dist a c = 2 := by
      have h := p.reachable.coe_dist_eq_edist
      rw [hdist] at h
      exact ENat.natCast_inj.mp h
    refine ⟨a, c, p, ⟨hnat.symm, le_rfl⟩, ?_⟩
    intro x hx
    simpa [p] using hx

/-- Definition 1.1 uses arbitrary sets, with extended cardinality before the clique bound. -/
private def SetMetricClique (s : Set V) : Prop :=
  ∀ t : Set V, t ⊆ s → t.encard = 3 →
    ∃ (a b : V) (p : G.Walk a b), Geodesic p 2 ∧ ∀ x ∈ t, x ∈ p.support

private theorem setMetricClique_iff_finsets (s : Set V) :
    SetMetricClique G s ↔
      ∀ t : Finset V, (↑t : Set V) ⊆ s → t.card = 3 → GeoTriple G t := by
  classical
  constructor
  · intro h t hsub hcard
    exact h ↑t hsub (by rw [Set.encard_coe_eq_coe_finsetCard, hcard]; rfl)
  · intro h t hsub hcard
    have ht := Set.finite_of_encard_eq_coe (k := 3) hcard
    have hc : ht.toFinset.card = 3 := by
      apply ENat.natCast_inj.mp
      rw [← Set.encard_coe_eq_coe_finsetCard, ht.coe_toFinset, hcard]
      rfl
    obtain ⟨a, b, p, hp, hw⟩ := h _ (ht.coe_toFinset.symm ▸ hsub) hc
    refine ⟨a, b, p, hp, fun x hx => hw x ?_⟩
    rw [← Finset.mem_coe, ht.coe_toFinset]
    exact hx

private theorem metricClique_iff_set (s : Finset V) :
    MetricClique G 3 2 s ↔ SetMetricClique G (↑s : Set V) := by
  rw [setMetricClique_iff_finsets]
  exact ⟨fun h t hs ht => h t (Finset.coe_subset.mp hs) ht,
    fun h t hs ht => h t (Finset.coe_subset.mpr hs) ht⟩

open scoped Classical in
private lemma proper_iff_no_mono_triple {k : ℕ} (f : V → Fin k) :
    Proper G 3 2 f ↔
      ∀ t : Finset V, t.card = 3 → GeoTriple G t → ∀ i, ¬ ∀ x ∈ t, f x = i := by
  constructor
  · intro hp t ht ⟨a, b, p, hp', hsub⟩ i hm
    have hle := Finset.card_le_card (show t ⊆ p.support.toFinset.filter (fun x => f x = i) from
      fun x hx => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hsub x hx), hm x hx⟩)
    rw [ht] at hle
    exact (Nat.not_lt_of_ge hle) (hp a b p hp' i)
  · intro hp a b p hp' i
    by_contra! h
    obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq h
    exact hp t hcard ⟨a, b, p, hp',
      fun x hx => List.mem_toFinset.mp (Finset.mem_filter.mp (hsub hx)).1⟩ i
      (fun x hx => (Finset.mem_filter.mp (hsub hx)).2)

/-- A proper 3,2-coloring gives a reflexive adjacency relation transitive in each color. -/
private def FiberTransitive {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ a b c, f a = f b → f b = f c → G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c

open scoped Classical in
private theorem proper_iff_fiberTransitive {k : ℕ} (f : V → Fin k) :
    Proper G 3 2 f ↔ FiberTransitive G f := by
  rw [proper_iff_no_mono_triple]
  constructor
  · intro hp a b c hf hf' hab hbc
    by_contra! h
    have ht := triple_card hab.ne h.1 hbc.ne
    have hg := (geodesic_iff_inducedP3 G _ ht).mpr ⟨a, b, c, rfl, hab, hbc, h.1, h.2⟩
    apply hp _ ht hg (f b)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hf
    · rfl
    · exact hf'.symm
  · intro hp t ht hg i hm
    obtain ⟨a, b, c, rfl, hab, hbc, hac, hnac⟩ := (geodesic_iff_inducedP3 G t ht).mp hg
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hc := hm c (by simp)
    exact (hp a b c (ha.trans hb.symm) (hb.trans hc.symm) hab hbc).elim hac hnac

/-- Reachability here is in the graph induced by a single color fiber. -/
private def ClusterColoring (f : V → Fin 2) : Prop :=
  ∀ i : Fin 2, ∀ a b : {v | f v = i},
    (G.induce {v | f v = i}).Reachable a b → a ≠ b → (G.induce {v | f v = i}).Adj a b

private theorem clusterColoring_iff_components (f : V → Fin 2) :
    ClusterColoring G f ↔ ∀ i : Fin 2,
      ∀ C : (G.induce {v | f v = i}).ConnectedComponent,
        (G.induce {v | f v = i}).IsClique C.supp := by
  constructor
  · intro h i C a ha b hb hne
    have ha' := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha
    have hb' := (SimpleGraph.ConnectedComponent.mem_supp_iff C b).mp hb
    exact h i a b (SimpleGraph.ConnectedComponent.exact (ha'.trans hb'.symm)) hne
  · intro h i a b hr hne
    let H := G.induce {v | f v = i}
    exact h i (H.connectedComponentMk a) (x := a) (y := b) rfl
      (SimpleGraph.ConnectedComponent.sound hr.symm) hne

open scoped Classical in
private theorem clusterColoring_iff_proper (f : V → Fin 2) :
    ClusterColoring G f ↔ Proper G 3 2 f := by
  rw [proper_iff_fiberTransitive]
  constructor
  · intro h a b c hab hbc eab ebc
    by_cases hac : a = c
    · exact Or.inl hac
    · let a' : {v | f v = f b} := ⟨a, hab⟩
      let b' : {v | f v = f b} := ⟨b, rfl⟩
      let c' : {v | f v = f b} := ⟨c, hbc.symm⟩
      have eab' : (G.induce {v | f v = f b}).Adj a' b' := eab
      have ebc' : (G.induce {v | f v = f b}).Adj b' c' := ebc
      exact Or.inr (h (f b) a' c' (eab'.reachable.trans ebc'.reachable)
        (fun he => hac (congrArg Subtype.val he)))
  · intro h i a b hr hne
    let H := G.induce {v | f v = i}
    have step {a b c : {v | f v = i}} (hab : H.Adj a b) (hbc : b = c ∨ H.Adj b c) :
        a = c ∨ H.Adj a c := by
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact (h a b c (a.property.trans b.property.symm)
          (b.property.trans c.property.symm) hab hbc).imp Subtype.ext id
    let R (x y : {v | f v = i}) : Prop := x = y ∨ H.Adj x y
    have : Std.Refl R := ⟨fun _ => Or.inl rfl⟩
    have : IsTrans _ R := ⟨fun _ _ _ hxy hyz => by
      rcases hxy with rfl | hxy
      · exact hyz
      · exact step hxy hyz⟩
    have hab : R a b := Relation.reflTransGen_le_of_le
      (fun _ _ hadj => Or.inr hadj : H.Adj ≤ R) a b
      ((H.reachable_iff_reflTransGen a b).mp hr)
    exact hab.resolve_left hne

private def TwoEdges (p q r : Prop) : Prop :=
  (p ∧ q ∧ ¬ r) ∨ (p ∧ ¬ q ∧ r) ∨ (¬ p ∧ q ∧ r)

open scoped Classical in
private lemma twoEdges_of_geodesic {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : GeoTriple G {a, b, c}) : TwoEdges (G.Adj a b) (G.Adj a c) (G.Adj b c) := by
  obtain ⟨x, y, z, ht, hxy, hyz, hxz, hnxz⟩ :=
    (geodesic_iff_inducedP3 G _ (triple_card hab hac hbc)).mp h
  have hm : ∀ w, w ∈ ({a, b, c} : Finset V) ↔ w ∈ ({x, y, z} : Finset V) :=
    fun w => ht ▸ Iff.rfl
  have hx := (hm x).mpr (by simp)
  have hy := (hm y).mpr (by simp)
  have hz := (hm z).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    grind [TwoEdges, SimpleGraph.Adj.symm]

private lemma impossible_five {s : Set V} (hs : SetMetricClique G s) :
    ¬ ∃ f : Fin 5 → V, (∀ i, f i ∈ s) ∧ Function.Injective f := by
  classical
  rintro ⟨f, hfs, hf⟩
  have trip {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      TwoEdges (G.Adj (f i) (f j)) (G.Adj (f i) (f k)) (G.Adj (f j) (f k)) := by
    refine twoEdges_of_geodesic G (hf.ne hij) (hf.ne hik) (hf.ne hjk)
      ((setMetricClique_iff_finsets G s).mp hs _ ?_
        (triple_card (hf.ne hij) (hf.ne hik) (hf.ne hjk)))
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hfs _
  -- A nonedge forces every third vertex to be adjacent to both its endpoints.
  have forced {i j k : Fin 5} (hn : ¬ G.Adj (f i) (f j)) (hij : i ≠ j)
      (hik : i ≠ k) (hjk : j ≠ k) : G.Adj (f i) (f k) :=
    ((trip hij hik hjk).resolve_left (fun h => hn h.1)
      |>.resolve_left (fun h => hn h.1)).2.1
  have contradiction {i j k l m : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (him : i ≠ m) (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
      (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (hn : ¬ G.Adj (f i) (f j)) : False := by
    have eik := forced hn hij hik hjk
    have eil := forced hn hij hil hjl
    have eim := forced hn hij him hjm
    have tkl := trip hik hil hkl
    have tkm := trip hik him hkm
    have tlm := trip hil him hlm
    have t := trip hkl hkm hlm
    unfold TwoEdges at tkl tkm tlm t
    tauto
  rcases trip (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) with
    ⟨_, _, hn⟩ | ⟨_, hn, _⟩ | ⟨hn, _, _⟩
  · exact contradiction (i := 1) (j := 2) (k := 0) (l := 3) (m := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hn
  · exact contradiction (i := 0) (j := 2) (k := 1) (l := 3) (m := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hn
  · exact contradiction (i := 0) (j := 1) (k := 2) (l := 3) (m := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hn

private theorem clique_encard_le_four {s : Set V} (hs : SetMetricClique G s) : s.encard ≤ 4 := by
  apply (ENat.lt_natCast_add_one_iff (n := 4)).mp
  apply lt_of_not_ge
  intro h
  apply impossible_five G hs ((Set.le_encard_iff_exists_fin_injective s 5).mp ?_)
  change ((4 + 1 : ℕ) : ℕ∞) ≤ s.encard
  rwa [Nat.cast_add, Nat.cast_one]

/-- The sibling's finite cardinalities capture all set-valued cliques at (3,2). -/
private theorem cliqueSize_iff_set {n : ℕ} :
    n ∈ CliqueSize G 3 2 ↔ ∃ s : Set V, SetMetricClique G s ∧ s.encard = (n : ℕ∞) := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨↑s, (metricClique_iff_set G s).mp hs, Set.encard_coe_eq_coe_finsetCard s⟩
  · rintro ⟨s, hs, hn⟩
    have hsfinite := Set.finite_of_encard_le_coe (k := 4) (clique_encard_le_four G hs)
    refine ⟨hsfinite.toFinset, (metricClique_iff_set G _).mpr ?_, ?_⟩
    · rwa [hsfinite.coe_toFinset]
    · apply ENat.natCast_inj.mp
      rw [← Set.encard_coe_eq_coe_finsetCard, hsfinite.coe_toFinset, hn]

private lemma cliqueSize_le_four {n : ℕ} (h : n ∈ CliqueSize G 3 2) : n ≤ 4 := by
  obtain ⟨s, hs, hn⟩ := (cliqueSize_iff_set G).mp h
  have hcap := clique_encard_le_four G hs
  rw [hn] at hcap
  exact ENat.natCast_le_natCast.mp hcap

private lemma emptyClique : MetricClique G 3 2 ∅ := by
  intro t hs ht
  have h := Finset.card_le_card hs
  simp [ht] at h

private lemma greatestCliqueSize : ∃ n, IsGreatest (CliqueSize G 3 2) n := by
  classical
  let P (n : ℕ) := n ∈ CliqueSize G 3 2
  refine ⟨Nat.findGreatest P 4, Nat.findGreatest_spec (P := P) (m := 0) (by decide) ?_, ?_⟩
  · exact ⟨∅, emptyClique G, rfl⟩
  · intro n hn
    exact Nat.le_findGreatest (cliqueSize_le_four G hn) hn

private lemma greatestCliqueSize_pos {n : ℕ} (hn : IsGreatest (CliqueSize G 3 2) n)
    (hne : Nonempty V) : 0 < n := by
  obtain ⟨v⟩ := hne
  have hs : MetricClique G 3 2 {v} := by
    intro t hsub ht
    have h := Finset.card_le_card hsub
    simp [ht] at h
  exact hn.2 (show 1 ∈ CliqueSize G 3 2 from ⟨{v}, hs, by simp⟩)

private lemma triple_iff_cliqueSize_ge_three {n : ℕ}
    (hn : IsGreatest (CliqueSize G 3 2) n) :
    (∃ t : Finset V, t.card = 3 ∧ GeoTriple G t) ↔ 3 ≤ n := by
  classical
  constructor
  · rintro ⟨t, ht, hg⟩
    have hc : MetricClique G 3 2 t := by
      intro q hs hq
      have heq := Finset.eq_of_subset_of_card_le hs (by omega)
      rw [heq]
      exact hg
    exact hn.2 (show 3 ∈ CliqueSize G 3 2 from ⟨t, hc, ht⟩)
  · intro h
    obtain ⟨s, hs, hsn⟩ := hn.1
    obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ s.card by omega)
    exact ⟨t, hcard, hs t ht hcard⟩

open scoped Classical in
private lemma oneColor_iff :
    HasColoring G 3 2 1 ↔ ¬ ∃ t : Finset V, t.card = 3 ∧ GeoTriple G t := by
  constructor
  · rintro ⟨_, f, hf⟩ ⟨t, ht, hg⟩
    exact (proper_iff_no_mono_triple G f).mp hf t ht hg 0 (fun _ _ => Subsingleton.elim _ _)
  · intro h
    refine ⟨by decide, fun _ => 0, (proper_iff_no_mono_triple G _).mpr ?_⟩
    exact fun t ht hg => (h ⟨t, ht, hg⟩).elim

open scoped Classical in
private lemma widenColoring {k l : ℕ} (h : k ≤ l) :
    HasColoring G 3 2 k → HasColoring G 3 2 l := by
  rintro ⟨hk, f, hf⟩
  refine ⟨hk.trans_le h, fun x => Fin.castLE h (f x), ?_⟩
  rw [proper_iff_fiberTransitive] at hf ⊢
  intro a b c hab hbc eab ebc
  exact hf a b c (Fin.castLE_injective h hab) (Fin.castLE_injective h hbc) eab ebc

open scoped Classical in
private lemma equality_iff_twoColors (allowZero : Bool) (hne : Nonempty V) :
    PerfectionEquality G allowZero ↔ HasColoring G 3 2 2 := by
  have colors (c : ℕ) :
      HasColoring G 3 2 c ∨ (allowZero = true ∧ IsEmpty V ∧ c = 0) ↔
        HasColoring G 3 2 c :=
    ⟨fun h => h.elim id (fun hzero => (hzero.2.1.false hne.some).elim), Or.inl⟩
  constructor
  · rintro ⟨n, c, hn, hc, rfl⟩
    have hcap := cliqueSize_le_four G hn.1
    exact widenColoring G (by omega) ((colors _).mp hc.1)
  · intro htwo
    obtain ⟨n, hn⟩ := greatestCliqueSize G
    have hcap := cliqueSize_le_four G hn.1
    have hpos := greatestCliqueSize_pos G hn hne
    refine ⟨n, (n + 1) / 2, hn, ?_, rfl⟩
    by_cases h : ∃ t : Finset V, t.card = 3 ∧ GeoTriple G t
    · have hn3 := (triple_iff_cliqueSize_ge_three G hn).mp h
      rw [show (n + 1) / 2 = 2 by omega]
      refine ⟨Or.inl htwo, ?_⟩
      intro j hj
      have hj' := (colors _).mp hj
      by_contra! hlt
      have hpositive := hj'.1
      have hj1 : j = 1 := by omega
      exact (oneColor_iff G).mp (hj1 ▸ hj') h
    · have hn2 : n ≤ 2 := by
        have hnot := mt (triple_iff_cliqueSize_ge_three G hn).mpr h
        omega
      rw [show (n + 1) / 2 = 1 by omega]
      exact ⟨Or.inl ((oneColor_iff G).mpr h), fun _ hj => ((colors _).mp hj).1⟩

open scoped Classical in
private lemma proper_induce {k : ℕ} {f : V → Fin k} (hf : Proper G 3 2 f) (s : Set V) :
    @Proper s (Classical.decEq s) (G.induce s) 3 2 k (fun x : s => f x) := by
  rw [proper_iff_fiberTransitive] at hf ⊢
  intro a b c ha hb hab hbc
  exact (hf a b c ha hb hab hbc).imp Subtype.ext id

private lemma equality_empty (allowZero : Bool) [IsEmpty V] :
    PerfectionEquality G allowZero ↔ allowZero = true := by
  have cliqueZero : IsGreatest (CliqueSize G 3 2) 0 := by
    refine ⟨⟨∅, emptyClique G, rfl⟩, ?_⟩
    rintro n ⟨s, _, rfl⟩
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x => isEmptyElim x)
    simp [hs]
  constructor
  · rintro ⟨n, c, hn, hc, hceq⟩
    have hn0 : n = 0 := le_antisymm (cliqueZero.2 hn.1) (hn.2 cliqueZero.1)
    subst n
    subst c
    exact hc.1.elim (fun hp => (Nat.lt_irrefl 0 hp.1).elim) And.left
  · intro h
    exact ⟨0, 0, cliqueZero, ⟨Or.inr ⟨h, inferInstance, rfl⟩, fun _ _ => Nat.zero_le _⟩, rfl⟩

private lemma nonempty_perfection_iff :
    (∀ s : Set V, s.Nonempty → PerfectionEquality (G.induce s) false) ↔
      ClusterBicolorable G := by
  constructor
  · intro h
    by_cases hV : Nonempty V
    · have hs : (Set.univ : Set V).Nonempty := ⟨hV.some, Set.mem_univ _⟩
      obtain ⟨_, f, hf⟩ := (equality_iff_twoColors _ false
        (Set.nonempty_coe_sort.mpr hs)).mp (h Set.univ hs)
      let g : V → Fin 2 := fun x => f ⟨x, Set.mem_univ x⟩
      refine ⟨g, (clusterColoring_iff_components G g).mp
        ((clusterColoring_iff_proper G g).mpr ?_)⟩
      rw [proper_iff_fiberTransitive] at hf ⊢
      intro a b c ha hb hab hbc
      exact (hf ⟨a, trivial⟩ ⟨b, trivial⟩ ⟨c, trivial⟩ ha hb hab hbc).imp
        (congrArg Subtype.val) id
    · let _ : IsEmpty V := not_nonempty_iff.mp hV
      exact ⟨fun x => isEmptyElim x, fun _ _ a => isEmptyElim a.val⟩
  · rintro ⟨f, hf⟩ s hs
    have hp := (clusterColoring_iff_proper G f).mp ((clusterColoring_iff_components G f).mpr hf)
    exact (equality_iff_twoColors _ false (Set.nonempty_coe_sort.mpr hs)).mpr
      ⟨by decide, _, proper_induce G hp s⟩

/-- A graph is (3,2)-perfect exactly when it has a two-coloring with clique
components in each color. This holds for the nonempty induced-subgraph reading
and for the zero-palette convention on the empty graph. If every induced
subgraph is included and palettes must be positive, the empty subgraph
precludes perfection. -/
theorem result :
    ((∀ s : Set V, s.Nonempty → PerfectionEquality (G.induce s) false) ↔ ClusterBicolorable G) ∧
    ((∀ s : Set V, PerfectionEquality (G.induce s) true) ↔ ClusterBicolorable G) ∧
    ¬ (∀ s : Set V, PerfectionEquality (G.induce s) false) := by
  refine ⟨nonempty_perfection_iff G, ?_, ?_⟩
  · rw [← nonempty_perfection_iff G]
    constructor
    · intro h s hs
      have hne := Set.nonempty_coe_sort.mpr hs
      exact (equality_iff_twoColors _ false hne).mpr
        ((equality_iff_twoColors _ true hne).mp (h s))
    · intro h s
      by_cases hs : s.Nonempty
      · have hne := Set.nonempty_coe_sort.mpr hs
        exact (equality_iff_twoColors _ true hne).mpr
          ((equality_iff_twoColors _ false hne).mp (h s hs))
      · let _ : IsEmpty s := ⟨fun x => hs ⟨x, x.property⟩⟩
        exact (equality_empty _ true).mpr rfl
  · intro h
    let _ : IsEmpty (↑(∅ : Set V)) := ⟨fun x => x.property⟩
    exact Bool.false_ne_true ((equality_empty _ false).mp (h ∅))

end D5.S3.Combinatorics.Graph.GeneralPosition.CodyDetoreQuestion66
