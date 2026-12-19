/- GID: D5/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/LevitMandrescuRollerCoaster
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lit/levitmandrescu2017rollercoaster, lit/cutlerpebody2017maximalclique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: Every ordering of the upper tail is realized by a finite 1-well-covered graph. -/

import D5.S3.Combinatorics.Graph.WellCoveredPowerCliqueProduct
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cutler and Pebody's compatibility graphs and the 1-well-covered Roller-Coaster property. -/

set_option autoImplicit false

open scoped BigOperators Classical

namespace D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster

open Finset SimpleGraph

private abbrev PartSets (q n : ℕ) :=
  {S : Finset (Fin q) // S ∈ (univ : Finset (Fin q)).powersetCard n}

private abbrev Vertex (q k m : ℕ) :=
  Σ a : Fin q, {K : PartSets q k // a ∉ K.val} → Fin m

/-- Cutler and Pebody's compatibility graph. Each vertex stores the entries indexed
by the k-subsets omitting its part. An edge requires agreement on the overlap. -/
private def compatibility (q k m : ℕ) : SimpleGraph (Vertex q k m) where
  Adj x y := x.1 ≠ y.1 ∧ ∀ (K : PartSets q k) (hx : x.1 ∉ K.val) (hy : y.1 ∉ K.val),
    x.2 ⟨K, hx⟩ = y.2 ⟨K, hy⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun K hy hx => (h.2 K hx hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev TableDomain {q : ℕ} (k : ℕ) (S : Finset (Fin q)) :=
  {K : PartSets q k // ¬ S ⊆ K.val}

private def tableVertex {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) (a : S) : Vertex q k m :=
  ⟨a.val, fun K => f ⟨K.val, fun h => K.property (h a.property)⟩⟩

private noncomputable def tableClique {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) : Finset (Vertex q k m) :=
  S.attach.image (tableVertex f)

private theorem tableClique_mem {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) (x : Vertex q k m) :
    x ∈ tableClique f ↔ ∃ a : S, tableVertex f a = x := by
  simp [tableClique]

private theorem tableClique_parts {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) : (tableClique f).image Sigma.fst = S := by
  ext a
  simp only [mem_image, tableClique_mem]
  constructor
  · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
    exact b.property
  · intro ha
    exact ⟨tableVertex f ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

private theorem tableClique_card {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) : (tableClique f).card = S.card := by
  unfold tableClique
  rw [card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Sigma.fst h)), card_attach]

private theorem tableClique_isClique {q k m : ℕ} {S : Finset (Fin q)}
    (f : TableDomain k S → Fin m) : (compatibility q k m).IsClique (tableClique f) := by
  intro x hx y hy hne
  obtain ⟨a, rfl⟩ := (tableClique_mem f x).mp hx
  obtain ⟨b, rfl⟩ := (tableClique_mem f y).mp hy
  exact ⟨fun h => hne (congrArg (tableVertex f) (Subtype.ext h)), fun _ _ _ => rfl⟩

private theorem clique_parts_injective {q k m : ℕ} {C : Finset (Vertex q k m)}
    (hC : (compatibility q k m).IsClique C) :
    Set.InjOn Sigma.fst (C : Set (Vertex q k m)) := by
  intro x hx y hy he
  by_contra hne
  exact (hC hx hy hne).1 he

/-- Glue all entries specified by a clique, with an arbitrary value at the remaining inputs. -/
private theorem glue {q k m : ℕ} (default : Fin m) (C : Finset (Vertex q k m))
    (hC : (compatibility q k m).IsClique C) :
    ∃ f : PartSets q k → Fin m, ∀ x ∈ C, ∀ K (hx : x.1 ∉ K.val), f K = x.2 ⟨K, hx⟩ := by
  let f (K : PartSets q k) : Fin m :=
    if h : ∃ x ∈ C, x.1 ∉ K.val then h.choose.2 ⟨K, h.choose_spec.2⟩ else default
  refine ⟨f, fun x hx K hK => ?_⟩
  simp only [f, dite_eq_left (show ∃ y ∈ C, y.1 ∉ K.val from ⟨x, hx, hK⟩)]
  generalize_proofs h
  by_cases he : h.choose = x
  · cases he
    rfl
  · exact (hC h.choose_spec.1 hx he).2 K h.choose_spec.2 hK

private theorem tableClique_contains {q k m : ℕ} {S : Finset (Fin q)}
    {C : Finset (Vertex q k m)} {f : PartSets q k → Fin m}
    (hS : C.image Sigma.fst ⊆ S)
    (hf : ∀ x ∈ C, ∀ K (hx : x.1 ∉ K.val), f K = x.2 ⟨K, hx⟩) :
    C ⊆ tableClique (fun K : TableDomain k S => f K.val) := by
  intro x hx
  apply (tableClique_mem _ x).mpr
  obtain ⟨a, v⟩ := x
  refine ⟨⟨a, hS (mem_image_of_mem _ hx)⟩, ?_⟩
  change (Sigma.mk a _ : Vertex q k m) = Sigma.mk a v
  congr 1
  funext K
  exact hf ⟨a, v⟩ hx K.val K.property

private theorem compatibility_extension {q k m : ℕ} (hm : 0 < m)
    {C : Finset (Vertex q k m)} (hC : (compatibility q k m).IsClique C) :
    ∃ D : Finset (Vertex q k m), C ⊆ D ∧ (compatibility q k m).IsNClique q D := by
  obtain ⟨f, hf⟩ := glue ⟨0, hm⟩ C hC
  let table (K : TableDomain k (univ : Finset (Fin q))) := f K.val
  exact ⟨tableClique table, tableClique_contains (subset_univ _) hf,
    tableClique_isClique table, by simp [tableClique_card]⟩

private noncomputable def cliqueTables (q k m n : ℕ) (hm : 0 < m) :
    (Σ S : PartSets q n, TableDomain k S.val → Fin m) ≃
      {C : Finset (Vertex q k m) // (compatibility q k m).IsNClique n C} :=
  Equiv.ofBijective
    (fun ⟨S, f⟩ => ⟨tableClique f, tableClique_isClique f,
      (tableClique_card f).trans (mem_powersetCard.mp S.property).2⟩) (by
    constructor
    · rintro ⟨S, f⟩ ⟨T, g⟩ h
      have hC : tableClique f = tableClique g := congrArg Subtype.val h
      have hST : S = T := Subtype.ext (by
        rw [← tableClique_parts f, ← tableClique_parts g, hC])
      subst T
      congr 1
      funext K
      obtain ⟨a, ha, haK⟩ := Finset.not_subset.mp K.property
      let x := tableVertex f ⟨a, ha⟩
      have hx : x ∈ tableClique f := (tableClique_mem f x).mpr ⟨_, rfl⟩
      rw [hC] at hx
      obtain ⟨b, hb⟩ := (tableClique_mem g x).mp hx
      have hab : b = (⟨a, ha⟩ : S.val) := Subtype.ext (congrArg Sigma.fst hb)
      subst b
      have he : (tableVertex g ⟨a, ha⟩).2 = (tableVertex f ⟨a, ha⟩).2 := by
        simpa [tableVertex, x, Sigma.mk.inj_iff] using hb
      exact (congrFun he ⟨K.val, haK⟩).symm
    · rintro ⟨C, hC⟩
      obtain ⟨f, hf⟩ := glue ⟨0, hm⟩ C hC.isClique
      have hcard : (C.image Sigma.fst).card = n :=
        (card_image_of_injOn (clique_parts_injective hC.isClique)).trans hC.card_eq
      let S : PartSets q n := ⟨C.image Sigma.fst, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩
      let table (K : TableDomain k S.val) := f K.val
      refine ⟨⟨S, table⟩, Subtype.ext ?_⟩
      apply Eq.symm
      exact eq_of_subset_of_card_le (tableClique_contains (S := S.val) Subset.rfl hf)
        (by rw [tableClique_card, hC.card_eq]; exact hcard.le))

private theorem tableDomain_card {q k : ℕ} (S : Finset (Fin q)) :
    Fintype.card (TableDomain k S) =
      q.choose k - if S.card ≤ k then (q - S.card).choose (k - S.card) else 0 := by
  let all := (univ : Finset (Fin q)).powersetCard k
  let omitted := all.filter (S ⊆ ·)
  let visible := all.filter (fun K => ¬ S ⊆ K)
  have hcard : Fintype.card (TableDomain k S) = visible.card := by
    rw [← Fintype.card_coe visible]
    apply Fintype.card_congr
    exact {
      toFun := fun K => ⟨K.val.val, mem_filter.mpr ⟨K.val.property, K.property⟩⟩
      invFun := fun K => ⟨⟨K.val, (mem_filter.mp K.property).1⟩, (mem_filter.mp K.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hall : all.card = q.choose k := by simp [all, card_powersetCard]
  have hsum : omitted.card + visible.card = all.card :=
    card_filter_add_card_filter_not (s := all) (p := (S ⊆ ·))
  have homitted : omitted.card =
      if S.card ≤ k then (q - S.card).choose (k - S.card) else 0 := by
    split_ifs with h
    · simpa [omitted, all] using card_filter_powersetCard_subset S univ k (subset_univ _) h
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro K hK
      exact h ((card_le_card (mem_filter.mp hK).2).trans_eq
        (mem_powersetCard.mp (mem_filter.mp hK).1).2)
  omega

private theorem card_partSets (q n : ℕ) : Fintype.card (PartSets q n) = q.choose n := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

/-- The exact number of cliques in a Cutler–Pebody compatibility graph. -/
private theorem compatibility_count {q k m : ℕ} (hm : 0 < m) (n : ℕ) :
    Nat.card {C : Finset (Vertex q k m) // (compatibility q k m).IsNClique n C} =
      q.choose n * m ^ (q.choose k - if n ≤ k then (q - n).choose (k - n) else 0) := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (cliqueTables q k m n hm), Fintype.card_sigma]
  have hcard (S : PartSets q n) : S.val.card = n := (mem_powersetCard.mp S.property).2
  simp only [Fintype.card_fun, Fintype.card_fin, tableDomain_card, hcard,
    sum_const, card_univ, nsmul_eq_mul, card_partSets, Nat.cast_id]


section GraphOperations

variable {ι : Type} {V : ι → Type}

/-- The complement of the join of a family of graphs is the disjoint union
of their complements. Here the argument supplies those complements. -/
private def disjointUnion (C : ∀ i, SimpleGraph (V i)) : SimpleGraph (Sigma V) where
  Adj x y := ∃ h : x.1 = y.1, (C y.1).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, ha⟩
    cases h
    exact ⟨rfl, ha.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ ⟨h, ha⟩
    exact (show (C i).Adj x x from ha).ne rfl⟩

private theorem component_clique (C : ∀ i, SimpleGraph (V i)) (i : ι)
    (S : Finset (V i)) :
    (disjointUnion C).IsClique (S.map (Function.Embedding.sigmaMk i)) ↔ (C i).IsClique S := by
  constructor
  · intro h x hx y hy hne
    obtain ⟨_, ha⟩ := h (mem_map_of_mem _ hx) (mem_map_of_mem _ hy)
      ((Function.Embedding.sigmaMk i).injective.ne hne)
    exact ha
  · intro h x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact ⟨rfl, h ha hb (fun e => hne (congrArg _ e))⟩

private theorem clique_in_component (C : ∀ i, SimpleGraph (V i))
    {S : Finset (Sigma V)} (hS : (disjointUnion C).IsClique S) (hn : S.Nonempty) :
    ∃ (i : ι) (T : Finset (V i)), T.map (Function.Embedding.sigmaMk i) = S ∧ (C i).IsClique T := by
  obtain ⟨x, hx⟩ := hn
  have hpart : ∀ y ∈ S, y.1 = x.1 := by
    intro y hy
    by_cases h : y = x
    · exact congrArg Sigma.fst h
    · exact (hS hy hx h).choose
  let e := Function.Embedding.sigmaMk (β := V) x.1
  let T := S.preimage e e.injective.injOn
  have hmap : T.map e = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact mem_preimage.mp hz
    · intro hy
      obtain ⟨j, z⟩ := y
      have h : j = x.1 := hpart ⟨j, z⟩ hy
      subst j
      exact mem_map.mpr ⟨z, mem_preimage.mpr hy, rfl⟩
  refine ⟨x.1, T, hmap, (component_clique C _ _).mp ?_⟩
  rwa [hmap]

private noncomputable def disjointCliques (C : ∀ i, SimpleGraph (V i)) {n : ℕ} (hn : 0 < n) :
    (Σ i, {S : Finset (V i) // (C i).IsNClique n S}) ≃
      {S : Finset (Sigma V) // (disjointUnion C).IsNClique n S} :=
  Equiv.ofBijective (fun ⟨i, S⟩ => ⟨S.val.map (Function.Embedding.sigmaMk i),
    (component_clique C i S.val).mpr S.property.isClique,
    (card_map _).trans S.property.card_eq⟩) (by
    constructor
    · rintro ⟨i, S⟩ ⟨j, T⟩ h
      have he : S.val.map (Function.Embedding.sigmaMk i) =
          T.val.map (Function.Embedding.sigmaMk j) := congrArg Subtype.val h
      obtain ⟨x, hx⟩ := card_pos.mp (S.property.card_eq.symm ▸ hn)
      have hx' : (⟨i, x⟩ : Sigma V) ∈ T.val.map (Function.Embedding.sigmaMk j) := by
        rw [← he]
        exact mem_map_of_mem _ hx
      obtain ⟨y, _, hy⟩ := mem_map.mp hx'
      have hij : j = i := congrArg Sigma.fst hy
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (map_injective _ he))
    · rintro ⟨S, hS⟩
      have hnonempty : S.Nonempty := card_pos.mp (hS.card_eq.symm ▸ hn)
      obtain ⟨i, T, hT, hclique⟩ := clique_in_component C hS.isClique hnonempty
      have he : T.card = n := by rw [← hS.card_eq, ← hT, card_map]
      exact ⟨⟨i, T, hclique, he⟩, Subtype.ext hT⟩)

private theorem disjoint_extension (C : ∀ i, SimpleGraph (V i)) {q : ℕ}
    (hi : Nonempty ι)
    (hC : ∀ i (S : Finset (V i)), (C i).IsClique S →
      ∃ T, S ⊆ T ∧ (C i).IsNClique q T)
    {S : Finset (Sigma V)} (hS : (disjointUnion C).IsClique S) :
    ∃ T, S ⊆ T ∧ (disjointUnion C).IsNClique q T := by
  have hin : ∃ (i : ι) (U : Finset (V i)), U.map (Function.Embedding.sigmaMk i) = S ∧
      (C i).IsClique U := by
    by_cases hn : S.Nonempty
    · exact clique_in_component C hS hn
    · obtain ⟨i⟩ := hi
      exact ⟨i, ∅, by simp [not_nonempty_iff_eq_empty.mp hn], by simp⟩
  obtain ⟨i, U, rfl, hU⟩ := hin
  obtain ⟨T, hUT, hT⟩ := hC i U hU
  refine ⟨T.map (Function.Embedding.sigmaMk i), map_subset_map.mpr hUT,
    (component_clique C i T).mpr hT.isClique, ?_⟩
  simpa using hT.card_eq

variable {A W : Type}

private theorem clique_image {C : SimpleGraph A} (p : W → A) {S : Finset W}
    (hS : (C.comap p).IsClique S) :
    C.IsClique (S.image p) ∧ (S.image p).card = S.card := by
  have hinj : Set.InjOn p (S : Set W) := by
    intro x hx y hy h
    by_contra hne
    exact (show C.Adj (p x) (p y) from hS hx hy hne).ne h
  refine ⟨?_, card_image_of_injOn hinj⟩
  intro a ha b hb hne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact hS hx hy (fun h => hne (congrArg p h))

private theorem comap_extension {C : SimpleGraph A} (p : W → A)
    (hp : Function.Surjective p) {q : ℕ}
    (hC : ∀ S : Finset A, C.IsClique S → ∃ T, S ⊆ T ∧ C.IsNClique q T)
    {S : Finset W} (hS : (C.comap p).IsClique S) :
    ∃ T, S ⊆ T ∧ (C.comap p).IsNClique q T := by
  obtain ⟨himage, _⟩ := clique_image p hS
  obtain ⟨U, hSU, hU⟩ := hC _ himage
  have hchoose (x : U) : ∃ y : W, p y = x.val ∧ (x.val ∈ S.image p → y ∈ S) := by
    by_cases h : x.val ∈ S.image p
    · obtain ⟨y, hy, he⟩ := mem_image.mp h
      exact ⟨y, he, fun _ => hy⟩
    · obtain ⟨y, hy⟩ := hp x.val
      exact ⟨y, hy, fun hh => (h hh).elim⟩
  choose f hf hmem using hchoose
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((hf x).symm.trans ((congrArg p h).trans (hf y)))
  refine ⟨U.attach.image f, ?_, ?_, by rw [card_image_of_injective _ hinj, card_attach, hU.card_eq]⟩
  · intro y hy
    let x : U := ⟨p y, hSU (mem_image_of_mem p hy)⟩
    have hfy : f x = y := by
      by_contra hne
      have ha : C.Adj (p (f x)) (p y) := hS (hmem x (mem_image_of_mem p hy)) hy hne
      exact ha.ne (hf x)
    exact mem_image.mpr ⟨x, mem_attach _ _, hfy⟩
  · intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    change C.Adj (p (f a)) (p (f b))
    rw [hf a, hf b]
    exact hU.isClique a.property b.property (fun h => hne (congrArg f (Subtype.ext h)))

private noncomputable def labelledClique (C : Finset A) (f : C → Fin 2) : Finset (A × Fin 2) :=
  C.attach.image (fun x => (x.val, f x))

private theorem labelledClique_image (C : Finset A) (f : C → Fin 2) :
    (labelledClique C f).image Prod.fst = C := by
  ext a
  simp [labelledClique, Finset.image_image]

private noncomputable def doubleCliques (C : SimpleGraph A) (n : ℕ) :
    (Σ S : {S : Finset A // C.IsNClique n S}, S.val → Fin 2) ≃
      {S : Finset (A × Fin 2) // (C.comap Prod.fst).IsNClique n S} :=
  Equiv.ofBijective (fun ⟨S, f⟩ => ⟨labelledClique S.val f, by
    intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    exact S.property.isClique a.property b.property
      (fun h => hne (congrArg (fun x : S.val => (x.val, f x)) (Subtype.ext h))), by
    unfold labelledClique
    rw [card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)),
      card_attach, S.property.card_eq]⟩) (by
    constructor
    · rintro ⟨S, f⟩ ⟨T, g⟩ h
      have hs : labelledClique S.val f = labelledClique T.val g := congrArg Subtype.val h
      have hST : S = T := Subtype.ext (by rw [← labelledClique_image S.val f,
        ← labelledClique_image T.val g, hs])
      subst T
      congr 1
      funext x
      have hx : (x.val, f x) ∈ labelledClique S.val g := by
        rw [← hs]
        exact mem_image.mpr ⟨x, mem_attach _ _, rfl⟩
      obtain ⟨y, _, hy⟩ := mem_image.mp hx
      have hxy : y = x := Subtype.ext (congrArg Prod.fst hy)
      subst y
      exact (congrArg Prod.snd hy).symm
    · rintro ⟨S, hS⟩
      obtain ⟨hc, hcard⟩ := clique_image Prod.fst hS.isClique
      let T : {T : Finset A // C.IsNClique n T} := ⟨S.image Prod.fst, hc, hcard.trans hS.card_eq⟩
      have hw (x : T.val) : ∃ y : Fin 2, (x.val, y) ∈ S := by
        obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp x.property
        change a = x.val at he
        exact ⟨b, he ▸ hab⟩
      choose f hf using hw
      refine ⟨⟨T, f⟩, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        obtain ⟨y, _, rfl⟩ := mem_image.mp hx
        exact hf y
      · change S.card ≤ (labelledClique T.val f).card
        rw [labelledClique, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h)),
          card_attach]
        exact hcard.ge)

private theorem double_card (C : SimpleGraph A) [Fintype A] (n : ℕ) :
    Nat.card {S : Finset (A × Fin 2) // (C.comap Prod.fst).IsNClique n S} =
      2 ^ n * Nat.card {S : Finset A // C.IsNClique n S} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr (doubleCliques C n), Fintype.card_sigma]
  have hc (S : {S : Finset A // C.IsNClique n S}) : S.val.card = n := S.property.card_eq
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc, sum_const,
    card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

end GraphOperations


private abbrev Tail (q : ℕ) := Set.Icc ((2 * q + 2) / 3) q

private noncomputable def target {q : ℕ} (σ : Equiv.Perm (Tail q)) (i : ℕ) : ℕ :=
  if h : i ∈ Tail q then 4 * q ^ 2 + ((σ.symm ⟨i, h⟩).val - (2 * q + 2) / 3) else 0

private def weight (q i : ℕ) : ℕ := 2 ^ i * q.choose i

private theorem weight_pos {q i : ℕ} (h : i ≤ q) : 0 < weight q i :=
  Nat.mul_pos (by positivity) (Nat.choose_pos h)

private theorem weight_bound {q i : ℕ} (h : i ≤ q) : weight q i ≤ 3 ^ q := by
  have hsum : (∑ j ∈ range (q + 1), weight q j) = 3 ^ q := by
    simpa [weight, mul_assoc] using (add_pow (2 : ℕ) 1 q).symm
  exact hsum ▸ single_le_sum (f := weight q) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))

private theorem target_bounds {q : ℕ} (σ : Equiv.Perm (Tail q)) (i : ℕ) :
    target σ i ≤ 4 * q ^ 2 + q ∧ (i ∈ Tail q → 4 * q ^ 2 ≤ target σ i) := by
  by_cases hi : i ∈ Tail q
  · have hu := (σ.symm ⟨i, hi⟩).property.2
    rw [target, dite_eq_left hi]
    omega
  · simp [target, hi]

private theorem target_increasing {q : ℕ} (σ : Equiv.Perm (Tail q)) (i j : Tail q)
    (h : i < j) : target σ (σ i).val + 1 ≤ target σ (σ j).val := by
  have hi := i.property.1
  have hj := j.property.1
  change i.val < j.val at h
  simp only [target, dite_eq_left (σ i).property, dite_eq_left (σ j).property, Subtype.coe_eta,
    Equiv.symm_apply_apply]
  omega

private noncomputable def scaledTarget {q : ℕ} (σ : Equiv.Perm (Tail q)) (i : ℕ) : ℚ :=
  (target σ i : ℚ) / weight q i

private theorem scaledTarget_step {q i : ℕ} (σ : Equiv.Perm (Tail q)) (hi : i < q) :
    scaledTarget σ i ≤ scaledTarget σ (i + 1) := by
  by_cases hit : i ∈ Tail q
  · have ht : i + 1 ∈ Tail q := ⟨hit.1.trans (Nat.le_succ _), by omega⟩
    have hnext := (target_bounds σ (i + 1)).2 ht
    have hcurr := (target_bounds σ i).1
    let d := 2 * (q - i)
    have hd : 0 < d := by dsimp [d]; omega
    have hd' : d + 1 ≤ i + 1 := by
      have hlow := hit.1
      dsimp [d]
      omega
    have hqd : q * d ≤ 4 * q ^ 2 := by
      calc
        q * d ≤ q * (2 * q) := Nat.mul_le_mul_left _ (by dsimp [d]; omega)
        _ ≤ 4 * q ^ 2 := by nlinarith
    have htarg : target σ i * d ≤ target σ (i + 1) * (i + 1) := by
      calc
        _ ≤ (target σ (i + 1) + q) * d := Nat.mul_le_mul_right _ (by omega)
        _ = target σ (i + 1) * d + q * d := Nat.add_mul _ _ _
        _ ≤ target σ (i + 1) * (d + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add_left (hqd.trans hnext) _
        _ ≤ _ := Nat.mul_le_mul_left _ hd'
    have hw : weight q (i + 1) * (i + 1) = weight q i * d := by
      simp only [weight, d, pow_succ]
      calc
        _ = 2 ^ i * 2 * (q.choose (i + 1) * (i + 1)) := by ring
        _ = _ := by rw [Nat.choose_succ_right_eq]; ring
    apply (div_le_div_iff₀ (by exact_mod_cast weight_pos hi.le)
      (by exact_mod_cast weight_pos hi)).mpr
    exact_mod_cast (Nat.le_of_mul_le_mul_right (by
      calc
        target σ i * weight q (i + 1) * d
            = target σ i * d * weight q (i + 1) := by ring
        _ ≤ target σ (i + 1) * (i + 1) * weight q (i + 1) :=
          Nat.mul_le_mul_right _ htarg
        _ = target σ (i + 1) * weight q i * d := by
          rw [mul_assoc, mul_comm (i + 1), hw, ← mul_assoc]) hd)
  · rw [scaledTarget, target, dite_eq_right hit, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem sum_steps {q : ℕ} (σ : Equiv.Perm (Tail q)) {i : ℕ} (hi : i ≤ q)
    (hq : 0 < q) :
    (∑ k : Fin q, if k.val < i then scaledTarget σ (k.val + 1) - scaledTarget σ k.val else 0) =
      scaledTarget σ i := by
  induction i with
  | zero =>
    have h0 : 0 ∉ Tail q := fun h => by have := h.1; omega
    simp [scaledTarget, target, h0]
  | succ i ih =>
    let j : Fin q := ⟨i, hi⟩
    have hsplit (k : Fin q) :
        (if k.val < i + 1 then scaledTarget σ (k.val + 1) - scaledTarget σ k.val else 0) =
          (if k.val < i then scaledTarget σ (k.val + 1) - scaledTarget σ k.val else 0) +
            if k = j then scaledTarget σ (i + 1) - scaledTarget σ i else 0 := by
      by_cases h : k = j
      · subst k
        simp [j]
      · have hv : k.val ≠ i := fun he => h (Fin.ext he)
        by_cases hl : k.val < i
        · simp [hl, show k.val < i + 1 by omega, h]
        · simp [hl, show ¬ k.val < i + 1 by omega, h]
    simp_rw [hsplit]
    rw [sum_add_distrib, ih (by omega), sum_ite_eq' _ _]
    simp

/-- A product of denominators and positive block sizes turns the nonnegative
rational weights into natural copy counts with one common scale. -/
private theorem allocate {ι : Type} [Fintype ι] (b : ι → ℚ) (T : ι → ℕ)
    (hb : ∀ k, 0 ≤ b k) (hT : ∀ k, 0 < T k) :
    ∃ (L : ℕ) (N : ι → ℕ), 0 < L ∧
      ∀ k, (N k : ℚ) * T k = (L : ℚ) * b k := by
  let d (k : ι) := (b k).den * T k
  let L := ∏ k, d k
  let N (k : ι) := (b k).num.toNat * ∏ j ∈ (univ : Finset ι).erase k, d j
  refine ⟨L, N, prod_pos (fun k _ => Nat.mul_pos (b k).den_pos (hT k)), ?_⟩
  intro k
  have hL : L = (∏ j ∈ (univ : Finset ι).erase k, d j) * ((b k).den * T k) :=
    (prod_erase_mul _ d (mem_univ k)).symm
  have hnum : 0 ≤ (b k).num := Rat.num_nonneg.mpr (hb k)
  have hden : ((b k).den : ℚ) ≠ 0 := by exact_mod_cast (b k).den_ne_zero
  rw [hL]
  unfold N
  push_cast
  have hn : ((b k).num.toNat : ℚ) = ((b k).num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  have hr : ((b k).num : ℚ) = (b k).den * b k := by
    have he := (div_eq_iff hden).mp (Rat.num_div_den (b k))
    nlinarith only [he]
  rw [hn, hr]
  ring

private theorem compatibility_bounds {q k m i : ℕ} (hm : 0 < m) (hk : k ≤ q) :
    let T := m ^ q.choose k
    let count := Nat.card {S : Finset (Vertex q k m) // (compatibility q k m).IsNClique i S}
    (if k < i then q.choose i else 0 : ℚ) ≤ (count : ℚ) / T ∧
      (count : ℚ) / T ≤ (if k < i then q.choose i else 0 : ℚ) + (q.choose i : ℚ) / m := by
  dsimp only
  rw [compatibility_count hm]
  have hT : (0 : ℚ) < (m : ℚ) ^ q.choose k := by positivity
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  by_cases hi : k < i
  · simp only [hi, ite_true, ite_eq_right (Nat.not_le_of_lt hi), Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
    rw [mul_div_cancel_right₀ _ hT.ne']
    exact ⟨le_rfl, le_add_of_nonneg_right (div_nonneg (by positivity) hm'.le)⟩
  · have hik : i ≤ k := by omega
    simp only [hi, ite_false, ite_eq_left hik, zero_add, Nat.cast_mul, Nat.cast_pow]
    refine ⟨div_nonneg (by positivity) hT.le, ?_⟩
    have hpos : 0 < (q - i).choose (k - i) := Nat.choose_pos (by omega)
    have hdiff : q.choose k - (q - i).choose (k - i) + 1 ≤ q.choose k :=
      Nat.succ_le_of_lt (Nat.sub_lt (Nat.choose_pos hk) hpos)
    apply (div_le_div_iff₀ hT hm').mpr
    calc
      _ = (q.choose i : ℚ) * (m : ℚ) ^ (q.choose k - (q - i).choose (k - i) + 1) := by
        rw [pow_succ, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) hdiff) (by positivity)


private theorem wellCovered_compl {A : Type} [Fintype A] (C : SimpleGraph A) (q : ℕ)
    (extend : ∀ S : Finset A, C.IsClique S → ∃ T, S ⊆ T ∧ C.IsNClique q T) :
    WellCoveredPowerCliqueProduct.WellCovered Cᶜ ∧ Cᶜ.indepNum = q := by
  have hmax (S : Finset A) (hS : WellCoveredPowerCliqueProduct.IsMaximalIndep Cᶜ S) :
      S.card = q := by
    have hc : C.IsClique S := by
      intro x hx y hy hne
      by_contra hn
      exact hS.1 x hx y hy hne ⟨hne, hn⟩
    obtain ⟨T, hST, hT⟩ := extend S hc
    have hTS : T ⊆ S := by
      intro v hv
      by_contra h
      obtain ⟨u, hu, ha⟩ := hS.2 v h
      exact ha.2 (hT.isClique hv (hST hu) ha.1)
    rw [Subset.antisymm hST hTS]
    exact hT.card_eq
  refine ⟨fun S T hS hT => (hmax S hS).trans (hmax T hT).symm, ?_⟩
  obtain ⟨S, hS⟩ := Cᶜ.exists_isNIndepSet_indepNum
  obtain ⟨T, hST, hT⟩ := extend S ((isIndepSet_compl (G := C)).mp hS.isIndepSet)
  have hle := card_le_card hST
  rw [hS.card_eq, hT.card_eq] at hle
  exact hle.antisymm (hT.card_eq ▸ ((isIndepSet_compl (G := C)).mpr hT.isClique).card_le_indepNum)

private theorem join_dilate_count {ι : Type} [Fintype ι] (N : ι → ℕ)
    {V : ι → Type} [∀ k, Fintype (V k)] (B : ∀ k, SimpleGraph (V k))
    {n : ℕ} (hn : 0 < n) :
    let C := disjointUnion (fun j : Σ k : ι, Fin (N k) => B j.1)
    Nat.card {S : Finset ((Σ j : Σ k : ι, Fin (N k), V j.1) × Fin 2) //
      (C.comap Prod.fst)ᶜ.IsNIndepSet n S} =
      2 ^ n * ∑ k, N k * Nat.card {S : Finset (V k) // (B k).IsNClique n S} := by
  let blocks (j : Σ k : ι, Fin (N k)) := B j.1
  let C := disjointUnion blocks
  change Nat.card {S : Finset (_ × Fin 2) // (C.comap Prod.fst)ᶜ.IsNIndepSet n S} = _
  have he : {S : Finset (_ × Fin 2) // (C.comap Prod.fst)ᶜ.IsNIndepSet n S} ≃
      {S : Finset (_ × Fin 2) // (C.comap Prod.fst).IsNClique n S} :=
    Equiv.subtypeEquivRight (fun _ => isNIndepSet_compl (C.comap Prod.fst))
  rw [Nat.card_congr he, double_card]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (disjointCliques blocks hn),
    Fintype.card_sigma, Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  change (∑ _ : Fin (N k), Fintype.card {S : Finset (V k) // (B k).IsNClique n S}) = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rfl

/-- Conjecture 3.1 of Levit and Mandrescu. The graph and all its one-vertex
deletions are well-covered with the same independence number. -/
theorem result (q : ℕ) (hq : 0 < q)
    (σ : Equiv.Perm (Set.Icc ((2 * q + 2) / 3) q)) :
    ∃ (A : Type) (_ : Fintype A) (G : SimpleGraph A),
      2 ≤ Fintype.card A ∧ G.indepNum = q ∧ WellCoveredPowerCliqueProduct.WellCovered G ∧
      (∀ v, (G.induce {w | w ≠ v}).indepNum = q ∧
        WellCoveredPowerCliqueProduct.WellCovered (G.induce {w | w ≠ v})) ∧
      (∀ v, ∃ w, G.Adj v w) ∧
      ∀ i j, i < j → Nat.card {S : Finset A // G.IsNIndepSet (σ i).val S} <
        Nat.card {S : Finset A // G.IsNIndepSet (σ j).val S} := by
  let m := 1 + 4 * 3 ^ q * (4 * q ^ 2 + q)
  have hm : 0 < m := by dsimp [m]; omega
  let T (k : Fin q) := m ^ q.choose k.val
  let b (k : Fin q) := scaledTarget σ (k.val + 1) - scaledTarget σ k.val
  have hb (k : Fin q) : 0 ≤ b k := sub_nonneg.mpr (scaledTarget_step σ k.isLt)
  obtain ⟨L, N, hL, hN⟩ := allocate b T hb (fun _ => pow_pos hm _)
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hqTail : q ∈ Tail q := ⟨by omega, le_rfl⟩
  have htq := (target_bounds σ q).2 hqTail
  have hcq : 0 < target σ q := lt_of_lt_of_le (by positivity) htq
  have hsum (i : ℕ) (hi : i ≤ q) :
      (∑ k : Fin q, if k.val < i then b k else 0) = scaledTarget σ i :=
    sum_steps σ hi hq
  have hsumq : (∑ k, b k) = scaledTarget σ q := by
    simpa only [Fin.is_lt, ite_true] using hsum q le_rfl
  have hpos : 0 < ∑ k, b k := by
    rw [hsumq, scaledTarget]
    exact div_pos (by exact_mod_cast hcq) (by exact_mod_cast weight_pos (le_refl q))
  have hcopies : Nonempty (Σ k : Fin q, Fin (N k)) := by
    by_contra h
    have hz (k : Fin q) : N k = 0 := by
      by_contra hn
      exact h ⟨⟨k, ⟨0, Nat.pos_of_ne_zero hn⟩⟩⟩
    have hb0 (k : Fin q) : b k = 0 := by
      have he := hN k
      rw [hz k, Nat.cast_zero, zero_mul, eq_comm] at he
      exact (mul_eq_zero.mp he).resolve_left hL'.ne'
    simp [hb0] at hpos
  let blocks (j : Σ k : Fin q, Fin (N k)) := compatibility q j.1.val m
  let C := disjointUnion blocks
  let A := (Σ j : Σ k : Fin q, Fin (N k), Vertex q j.1.val m)
  let G : SimpleGraph (A × Fin 2) := (C.comap Prod.fst)ᶜ
  have hCB (S : Finset A) (hS : C.IsClique S) : ∃ U, S ⊆ U ∧ C.IsNClique q U :=
    disjoint_extension blocks hcopies (fun _ _ h => compatibility_extension hm h) hS
  have hG := wellCovered_compl (C.comap (Prod.fst : A × Fin 2 → A)) q
    (fun _ h => comap_extension Prod.fst (fun a => ⟨(a, 0), rfl⟩) hCB h)
  have hA : Nonempty A := by
    obtain ⟨S, _, hS⟩ := hCB ∅ (by simp)
    obtain ⟨a, _⟩ := card_pos.mp (by rw [hS.card_eq]; exact hq)
    exact ⟨a⟩
  refine ⟨A × Fin 2, inferInstance, G, ?_, hG.2, hG.1, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    have hc : 0 < Fintype.card A := Fintype.card_pos_iff.mpr hA
    omega
  · intro v
    let p (w : {w : A × Fin 2 // w ≠ v}) := w.val.1
    have hp (a : A) : ∃ w, p w = a := by
      by_cases he : (a, (0 : Fin 2)) = v
      · exact ⟨⟨(a, 1), fun h => by simpa using congrArg Prod.snd (h.trans he.symm)⟩, rfl⟩
      · exact ⟨⟨(a, 0), he⟩, rfl⟩
    have he : G.induce {w | w ≠ v} = (C.comap p)ᶜ := by
      ext x y
      change (x.val ≠ y.val ∧ ¬ C.Adj x.val.1 y.val.1) ↔
        (x ≠ y ∧ ¬ C.Adj x.val.1 y.val.1)
      exact and_congr_left' (not_congr Subtype.ext_iff.symm)
    rw [he]
    have hw := wellCovered_compl (C.comap p) q (fun _ h => comap_extension p hp hCB h)
    exact ⟨hw.2, hw.1⟩
  · intro v
    refine ⟨(v.1, if v.2 = 0 then 1 else 0), ?_, ?_⟩
    · intro he
      have hv := congrArg Prod.snd he
      change v.2 = (if v.2 = 0 then 1 else 0) at hv
      by_cases h : v.2 = 0
      · rw [ite_eq_left h, h] at hv
        exact (by decide : (0 : Fin 2) ≠ 1) hv
      · exact h (hv.trans (ite_eq_right h))
    · exact fun h => (show C.Adj v.1 v.1 from h).ne rfl
  · let K (k : Fin q) (i : ℕ) :=
      Nat.card {S : Finset (Vertex q k.val m) // (compatibility q k.val m).IsNClique i S}
    let coeff (i : ℕ) := Nat.card {S : Finset (A × Fin 2) // G.IsNIndepSet i S}
    have hcount (i : ℕ) (hi : 0 < i) : coeff i = 2 ^ i * ∑ k, N k * K k i := by
      exact join_dilate_count N (fun k => compatibility q k.val m) hi
    let s (i : ℕ) : ℚ := (coeff i : ℚ) / L
    have hnorm (i : ℕ) (hi : 0 < i) :
        s i = (2 : ℚ) ^ i * ∑ k, b k * ((K k i : ℚ) / T k) := by
      dsimp only [s]
      rw [hcount i hi]
      push_cast
      rw [mul_div_assoc, div_eq_mul_inv, sum_mul]
      simp_rw [← div_eq_mul_inv]
      congr 1
      apply sum_congr rfl
      intro k _
      have ht : (0 : ℚ) < T k := by exact_mod_cast pow_pos hm (q.choose k.val)
      apply (div_eq_iff hL'.ne').mpr
      calc
        (N k : ℚ) * K k i = ((N k : ℚ) * K k i / T k) * T k := by
          rw [div_mul_cancel₀ _ ht.ne']
        _ = ((N k : ℚ) * T k) * ((K k i : ℚ) / T k) := by field_simp
        _ = _ := by rw [hN k]; ring
    have hmass : (∑ k, b k) ≤ (4 * q ^ 2 + q : ℕ) := by
      rw [hsumq, scaledTarget]
      apply div_le_of_le_mul₀ (by positivity) (Nat.cast_nonneg _)
      have ht : (target σ q : ℚ) ≤ (4 * q ^ 2 + q : ℕ) := by
        exact_mod_cast (target_bounds σ q).1
      have hw : (1 : ℚ) ≤ (weight q q : ℕ) := by
        exact_mod_cast (weight_pos (le_refl q))
      exact ht.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hw)
    have herror (i : Tail q) : (target σ i.val : ℚ) ≤ s i.val ∧
        s i.val < (target σ i.val : ℚ) + 1 / 4 := by
      have hi : 0 < i.val := by have := i.property.1; omega
      let cutoff (k : Fin q) : ℚ := if k.val < i.val then q.choose i.val else 0
      have hmain : (2 : ℚ) ^ i.val * (∑ k, b k * cutoff k) = target σ i.val := by
        have he (k : Fin q) :
            b k * cutoff k = (if k.val < i.val then b k else 0) * q.choose i.val := by
          by_cases h : k.val < i.val <;> simp [cutoff, h]
        simp_rw [he]
        rw [← sum_mul, hsum i.val i.property.2, scaledTarget]
        have hw : (0 : ℚ) < (weight q i.val : ℕ) := by exact_mod_cast weight_pos i.property.2
        calc
          _ = ((target σ i.val : ℚ) / weight q i.val) * (weight q i.val : ℚ) := by
            simp only [weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
          _ = _ := div_mul_cancel₀ _ hw.ne'
      have hterm (k : Fin q) :
          cutoff k ≤ (K k i.val : ℚ) / T k ∧
            (K k i.val : ℚ) / T k ≤ cutoff k + (q.choose i.val : ℚ) / m :=
        compatibility_bounds hm k.isLt.le
      rw [hnorm _ hi]
      refine ⟨?_, ?_⟩
      · rw [← hmain]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k).1 (hb k))) (by positivity)
      · calc
          _ ≤ (2 : ℚ) ^ i.val *
              ∑ k, b k * (cutoff k + (q.choose i.val : ℚ) / m) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k).2 (hb k))) (by positivity)
          _ = (target σ i.val : ℚ) + ((weight q i.val : ℕ) : ℚ) * (∑ k, b k) / m := by
            simp only [mul_add, sum_add_distrib]
            rw [← sum_mul, hmain]
            simp only [weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
          _ < _ := by
            apply add_lt_add_right
            have hweight : (weight q i.val : ℚ) ≤ (3 : ℚ) ^ q := by
              exact_mod_cast weight_bound i.property.2
            have hm' : (0 : ℚ) < m := by exact_mod_cast hm
            apply (div_lt_iff₀ hm').mpr
            calc
              (weight q i.val : ℚ) * (∑ k, b k) ≤ (3 : ℚ) ^ q * (4 * q ^ 2 + q : ℕ) :=
                mul_le_mul hweight hmass hpos.le (by positivity)
              _ < (1 / 4 : ℚ) * m := by
                dsimp [m]
                push_cast
                linarith
    intro i j hij
    have ht := target_increasing σ i j hij
    have ht' : (target σ (σ i).val : ℚ) + 1 ≤ target σ (σ j).val := by exact_mod_cast ht
    have hs : s (σ i).val < s (σ j).val :=
      ((herror (σ i)).2.trans_le (by linarith)).trans_le (herror (σ j)).1
    have hh : (coeff (σ i).val : ℚ) < coeff (σ j).val := (div_lt_div_iff_of_pos_right hL').mp hs
    simpa only [Nat.cast_lt] using hh

#print axioms result

end D5.S3.Combinatorics.Graph.Polynomials.LevitMandrescuRollerCoaster
