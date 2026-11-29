/- GID: D5/S3/Combinatorics/Graph/Forts/CompatibleCollections
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/CompatibleCollections
   mirror-E: none(waiver:generic-graph-counting)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique]
   utility: none
   digest: A universal exponential lower bound classifies polynomial growth of compatible fort collections. -/

/-
proof_shape: content for card_emptyOrForts_eq_prod, two_pow_card_le and result.
escape_witness (card_emptyOrForts_eq_prod): Restriction is a bijection on empty-or-fort sets,
  with inverse given by selecting vertices in their own component's chosen set.
escape_witness (two_pow_card_le): Subsets of the unreserved leaves inject into empty-or-fort
  sets by adjoining the reserved leaf at each support whose selected leaf count is odd.
escape_witness (result): A polynomial upper bound on the compatible count forces the seventh
  power of the empty-or-fort count below 2^n at all large orders, contradicting two_pow_card_le.
admission_basis: open-problem-resolution (issue #35657).
Direct frozen dependencies: ZeroForcingThreeFinite.finiteNeighbors and ZeroForcingThreeFinite.IsFort
  (module statement_id sha256:a7fe629eed58fabb6b939cb273119655c222535b6ea86445fafe78844162c652).
-/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.CompatibleCollections

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open Finset
open scoped BigOperators

noncomputable section

universe u w

variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable Classical.decEq

/-- The finite set of all nonempty forts. -/
def forts (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsFort G)

/-- The family of forts with the empty vertex set adjoined. -/
def emptyOrForts (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact insert ∅ (forts G)

/-- The nonempty collection condition on a subcollection of the forts. -/
def IsCompatible (C : Finset (Finset V)) : Prop := by
  classical
  exact C.Nonempty ∧
    ∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ x ∈ A ∩ B, ∃ F ∈ C, F ⊆ (A ∪ B).erase x

/-- The number of nonempty compatible subcollections of the forts. -/
def compatibleCount (G : SimpleGraph V) : ℕ := by
  classical
  exact ((forts G).powerset.filter IsCompatible).card

private theorem mem_forts (G : SimpleGraph V) (F : Finset V) :
    F ∈ forts G ↔ IsFort G F := by
  classical
  simp [forts]

private theorem mem_emptyOrForts (G : SimpleGraph V) (F : Finset V) :
    F ∈ emptyOrForts G ↔ ∀ v ∉ F, (finiteNeighbors G v ∩ F).card ≠ 1 := by
  classical
  simp only [emptyOrForts, mem_insert, mem_forts, IsFort]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases he : F = ∅
    · exact Or.inl he
    · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr he, h⟩

private theorem card_emptyOrForts (G : SimpleGraph V) :
    (emptyOrForts G).card = (forts G).card + 1 := by
  classical
  apply Finset.card_insert_of_notMem
  simp [mem_forts, IsFort]

private theorem mem_neighbors {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {v x : V} : x ∈ finiteNeighbors G v ↔ G.Adj v x := by
  simp [finiteNeighbors]

private theorem pow_le_emptyOrForts (G : SimpleGraph V) (T : Finset V)
    (f : Finset V → Finset V) (hf : Set.InjOn f ↑T.powerset)
    (hmem : ∀ S ⊆ T, f S ∈ emptyOrForts G) :
    2 ^ T.card ≤ (emptyOrForts G).card := by
  classical
  rw [← Finset.card_powerset, ← Finset.card_image_of_injOn hf]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr fun S hS =>
    hmem S (Finset.mem_powerset.mp hS))

private theorem independent_complement_bound (G : SimpleGraph V) (I : Finset V) (hi : G.IsIndepSet (I : Set V))
    (hdegree : ∀ v ∈ I, 2 ≤ (finiteNeighbors G v).card) :
    2 ^ I.card ≤ (emptyOrForts G).card := by
  apply pow_le_emptyOrForts G I (·ᶜ) (fun _ _ _ _ h => compl_injective h)
  intro S hS
  -- The predicate in the count uses the classical decision procedures.
  classical
  rw [mem_emptyOrForts]
  intro v hv
  have hvs : v ∈ S := by simpa using hv
  have hsub : finiteNeighbors G v ⊆ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    intro hxs
    have hadj := mem_neighbors.mp hx
    exact hi (hS hvs) (hS hxs) hadj.ne hadj
  rw [Finset.inter_eq_left.mpr hsub]
  have := hdegree v (hS hvs)
  omega

private theorem supersets_bound (G : SimpleGraph V)
    (D : Finset V)
    (hD : ∀ v ∉ D, ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ G.Adj v x ∧ G.Adj v y) :
    2 ^ Dᶜ.card ≤ (emptyOrForts G).card := by
  classical
  apply pow_le_emptyOrForts G Dᶜ (D ∪ ·)
  · intro S hS T hT heq
    have recover (A : Finset V) (hA : A ⊆ Dᶜ) : (D ∪ A) \ D = A := by
      ext x
      have hsep : x ∈ A → x ∉ D := fun h => Finset.mem_compl.mp (hA h)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    simpa only [recover S (Finset.mem_powerset.mp hS), recover T (Finset.mem_powerset.mp hT)]
      using congrArg (· \ D) heq
  · intro S _
    rw [mem_emptyOrForts]
    intro v hv
    obtain ⟨x, hx, y, hy, hne, hvx, hvy⟩ := hD v
      (fun h => hv (Finset.mem_union_left _ h))
    have hx' : x ∈ finiteNeighbors G v ∩ (D ∪ S) :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hvx, Finset.mem_union_left _ hx⟩
    have hy' : y ∈ finiteNeighbors G v ∩ (D ∪ S) :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr hvy, Finset.mem_union_left _ hy⟩
    intro hc
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    exact hne ((Finset.mem_singleton.mp (hz ▸ hx')).trans
      (Finset.mem_singleton.mp (hz ▸ hy')).symm)

private theorem maximum_independent_in (G : SimpleGraph V) (C : Finset V) :
    ∃ I : Finset V, I ⊆ C ∧ G.IsIndepSet (I : Set V) ∧
      (∀ J : Finset V, J ⊆ C → G.IsIndepSet (J : Set V) → J.card ≤ I.card) ∧
      ∀ v ∈ C, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  classical
  let e : (C : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let H := G.induce (C : Set V)
  obtain ⟨I, hI⟩ := H.maximumIndepSet_exists
  refine ⟨I.map e, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.property
  · intro x hx y hy hxy hAdj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hxy (congrArg e h)) hAdj
  · intro J hJC hJ
    let J' := J.preimage e e.injective.injOn
    have hJ' : H.IsIndepSet (J' : Set (C : Set V)) := by
      intro x hx y hy hxy hAdj
      exact hJ (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy)
        (fun h => hxy (e.injective h)) hAdj
    have hmap : J'.map e = J := by
      ext x
      constructor
      · rintro hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hu
      · intro hx
        exact Finset.mem_map.mpr ⟨⟨x, hJC hx⟩, Finset.mem_preimage.mpr hx, rfl⟩
    rw [← hmap, Finset.card_map, Finset.card_map]
    exact hI.maximum J' hJ'
  · intro v hv hvI
    let x : (C : Set V) := ⟨v, hv⟩
    by_contra! hn
    have hx : x ∉ I := fun h => hvI (Finset.mem_map.mpr ⟨x, h, rfl⟩)
    have hins : H.IsIndepSet ((insert x I : Finset _) : Set _) := by
      intro a ha b hb hab hAdj
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hab rfl
        · exact hn (e b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩) hAdj
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hn (e a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩) hAdj.symm
        · exact hI.isIndepSet ha hb hab hAdj
    have := hI.maximum _ hins
    rw [Finset.card_insert_of_notMem hx] at this
    omega

private theorem leaf_parity_bound (G : SimpleGraph V) (L : Finset V) (support : V → V)
    (hadj : ∀ u ∈ L, ∀ v, G.Adj u v ↔ support u = v) :
    2 ^ (L.card - (L.image support).card) ≤ (emptyOrForts G).card := by
  let supports := L.image support
  let reserve (v : V) : V :=
    if h : ∃ u ∈ L, support u = v then h.choose else v
  have hreserve (v : V) (hv : v ∈ supports) : reserve v ∈ L ∧ support (reserve v) = v := by
    have h := Finset.mem_image.mp hv
    simpa only [reserve, dite_eq_left h] using h.choose_spec
  let R := supports.image reserve
  have hRL : R ⊆ L := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact (hreserve v hv).1
  have hcardR : R.card = supports.card :=
    Finset.card_image_of_injOn fun v hv w hw heq => by
      calc
        v = support (reserve v) := (hreserve v hv).2.symm
        _ = support (reserve w) := congrArg support heq
        _ = w := (hreserve w hw).2
  let fiber (S : Finset V) (v : V) := S.filter fun u => support u = v
  let add (S : Finset V) := R.filter fun u => Odd (fiber S (support u)).card
  let extend (S : Finset V) := S ∪ add S
  rw [← hcardR, ← Finset.card_sdiff_of_subset hRL]
  apply pow_le_emptyOrForts G (L \ R) extend
  · intro S hS T hT heq
    have recover (A : Finset V) (hA : A ⊆ L \ R) : extend A \ R = A := by
      ext u
      have hsep : u ∈ A → u ∉ R := fun h => (Finset.mem_sdiff.mp (hA h)).2
      simp only [extend, add, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      tauto
    simpa only [recover S (Finset.mem_powerset.mp hS), recover T (Finset.mem_powerset.mp hT)]
      using congrArg (· \ R) heq
  · intro S hS
    have hSL : S ⊆ L := fun _ hu => (Finset.mem_sdiff.mp (hS hu)).1
    have hF : extend S ⊆ L := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hSL hu
      · exact hRL (Finset.mem_filter.mp hu).1
    rw [mem_emptyOrForts]
    intro v _
    have hn : finiteNeighbors G v ∩ extend S = fiber (extend S) v := by
      ext u
      simp only [Finset.mem_inter, mem_neighbors, fiber, Finset.mem_filter]
      constructor
      · rintro ⟨hvu, hu⟩
        exact ⟨hu, (hadj u (hF hu) v).mp hvu.symm⟩
      · rintro ⟨hu, heq⟩
        exact ⟨((hadj u (hF hu) v).mpr heq).symm, hu⟩
    rw [hn]
    by_cases hv : v ∈ supports
    · have hR : reserve v ∈ R := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hfiber : fiber (add S) v =
          if Odd (fiber S v).card then {reserve v} else ∅ := by
        ext u
        by_cases hodd : Odd (fiber S v).card
        · rw [ite_eq_left hodd]
          simp only [fiber, add, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hu, _⟩, huv⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            rw [(hreserve w hw).2] at huv
            rw [huv]
          · rintro rfl
            exact ⟨⟨hR, by simpa only [(hreserve v hv).2] using hodd⟩, (hreserve v hv).2⟩
        · rw [ite_eq_right hodd]
          simp only [fiber, add, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hu⟩, huv⟩
          exact hodd (huv ▸ hu)
      have hsplit : fiber (extend S) v = fiber S v ∪ fiber (add S) v := by
        simp only [fiber, extend, Finset.filter_union]
      have hdis : Disjoint (fiber S v) (fiber (add S) v) := by
        apply Finset.disjoint_left.mpr
        intro u hu hu'
        exact (Finset.mem_sdiff.mp (hS (Finset.mem_filter.mp hu).1)).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu').1).1
      rw [hsplit, Finset.card_union_of_disjoint hdis, hfiber]
      by_cases hodd : Odd (fiber S v).card
      · simp only [ite_eq_left hodd, Finset.card_singleton]
        rcases hodd with ⟨k, hk⟩
        omega
      · simp only [ite_eq_right hodd, Finset.card_empty, Nat.add_zero]
        intro he
        exact hodd (he.symm ▸ show Odd (1 : ℕ) from ⟨0, rfl⟩)
    · have he : fiber (extend S) v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨huF, huv⟩ := Finset.mem_filter.mp hu
        exact hv (Finset.mem_image.mpr ⟨u, hF huF, huv⟩)
      simp [he]

private theorem leaf_support_degree (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 < Fintype.card V) {v w : V} (hv : G.degree v = 1) (hvw : G.Adj v w) :
    2 ≤ G.degree w := by
  have hpos := (G.degree_pos_iff_exists_adj w).mpr ⟨v, hvw.symm⟩
  by_contra! h
  have hw : G.degree w = 1 := by omega
  obtain ⟨v', _, hv'⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  obtain ⟨w', _, hw'⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw
  have hstep {x y : V} (hxy : G.Adj x y) (hx : x = v ∨ x = w) : y = v ∨ y = w := by
    rcases hx with rfl | rfl
    · exact Or.inr ((hv' y hxy).trans (hv' w hvw).symm)
    · exact Or.inl ((hw' y hxy).trans (hw' v hvw.symm).symm)
  have hwalk {x y : V} (p : G.Walk x y) (hx : x = v ∨ x = w) : y = v ∨ y = w := by
    induction p with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hstep hadj hx)
  have huniv : (Finset.univ : Finset V) = {v, w} := by
    ext x
    obtain ⟨p⟩ := hG.preconnected v x
    simpa using hwalk p (Or.inl rfl)
  have hcard' : Fintype.card V ≤ 2 := by
    rw [← Finset.card_univ, huniv]
    exact (Finset.card_insert_le _ _).trans (by simp)
  omega

private theorem connected_bound (G : SimpleGraph V) (hG : G.Connected) :
    2 ^ Fintype.card V ≤ (emptyOrForts G).card ^ 7 := by
  let C : Finset V := Finset.univ.filter fun v => 2 ≤ G.degree v
  let L := Cᶜ
  by_cases hn : 2 < Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdegree (v : V) (hv : v ∈ L) : G.degree v = 1 := by
      have hpos := (G.degree_pos_iff_exists_adj v).mpr (hG.preconnected.exists_adj_of_nontrivial v)
      have hlt : ¬ 2 ≤ G.degree v := by simpa [L, C] using hv
      omega
    let support (v : V) : V :=
      if h : G.degree v = 1 then
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h).choose
      else v
    have hadj (u : V) (hu : u ∈ L) (v : V) : G.Adj u v ↔ support u = v := by
      let h := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hdegree u hu)
      simp only [support, dite_eq_left (hdegree u hu)]
      exact ⟨fun hv => (h.choose_spec.2 v hv).symm, fun hv => hv ▸ h.choose_spec.1⟩
    have hcore (u : V) (hu : u ∈ L) : support u ∈ C := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, leaf_support_degree G hG hn
        (hdegree u hu) ((hadj u hu _).mpr rfl)⟩
    obtain ⟨I, hIC, hi, hmax, hdom⟩ := maximum_independent_in G C
    obtain ⟨J, hJC, hj, _, hdom'⟩ := maximum_independent_in G (C \ I)
    have hJC' : J ⊆ C := hJC.trans Finset.sdiff_subset
    have hij : Disjoint I J := Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp (hJC hy)).2 hx
    let D := L ∪ (I ∪ J)
    have hA := independent_complement_bound G I hi (fun v hv => by
      have h := (Finset.mem_filter.mp (hIC hv)).2
      rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h)
    have hB := supersets_bound G D (fun v hv => by
      have hvL : v ∉ L := fun h => hv (Finset.mem_union_left _ h)
      have hvC : v ∈ C := by simpa [L] using hvL
      have hvI : v ∉ I := fun h => hv (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hvJ : v ∉ J := fun h => hv (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      obtain ⟨x, hx, hvx⟩ := hdom v hvC hvI
      obtain ⟨y, hy, hvy⟩ := hdom' v (Finset.mem_sdiff.mpr ⟨hvC, hvI⟩) hvJ
      exact ⟨x, Finset.mem_union_right _ (Finset.mem_union_left _ hx),
        y, Finset.mem_union_right _ (Finset.mem_union_right _ hy),
        fun he => Finset.disjoint_left.mp hij hx (he.symm ▸ hy), hvx, hvy⟩)
    have hL := leaf_parity_bound G L support hadj
    have hsupports : L.image support ⊆ C := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hcore u hu
    have hsc := Finset.card_le_card hsupports
    have hsL := Finset.card_image_le (s := L) (f := support)
    have hsplit := C.card_add_card_compl
    have hCD : Dᶜ = C \ (I ∪ J) := by
      ext x
      simp [D, L, Finset.mem_sdiff]
    have hiJC : I ∪ J ⊆ C := Finset.union_subset hIC hJC'
    have hDj := Finset.card_sdiff_of_subset hiJC
    rw [Finset.card_union_of_disjoint hij] at hDj
    have hja := hmax J hJC' hj
    have hn' : Fintype.card V ≤ 4 * I.card + 2 * Dᶜ.card +
        (L.card - (L.image support).card) := by
      rw [hCD, hDj]
      change C.card + L.card = Fintype.card V at hsplit
      omega
    calc
      2 ^ Fintype.card V ≤ 2 ^ (4 * I.card + 2 * Dᶜ.card +
          (L.card - (L.image support).card)) := Nat.pow_le_pow_right (by decide) hn'
      _ = (2 ^ I.card) ^ 4 * (2 ^ Dᶜ.card) ^ 2 *
          2 ^ (L.card - (L.image support).card) := by
        rw [pow_add, pow_add, Nat.mul_comm 4, Nat.mul_comm 2, pow_mul, pow_mul]
      _ ≤ (emptyOrForts G).card ^ 4 * (emptyOrForts G).card ^ 2 *
          (emptyOrForts G).card :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hB _)) hL
      _ = (emptyOrForts G).card ^ 7 := by ring
  · let := hG.nonempty
    have hU : (Finset.univ : Finset V) ∈ forts G := by
      rw [mem_forts]
      exact ⟨Finset.univ_nonempty, by simp⟩
    have hM : 2 ≤ (emptyOrForts G).card := by
      rw [card_emptyOrForts]
      have := Finset.card_pos.mpr ⟨_, hU⟩
      omega
    exact (Nat.pow_le_pow_right (by decide) (show Fintype.card V ≤ 7 by omega)).trans
      (Nat.pow_le_pow_left hM 7)

/-- Restriction to connected components gives the exact product, including the empty product. -/
theorem card_emptyOrForts_eq_prod (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    (emptyOrForts G).card = ∏ c : G.ConnectedComponent, (emptyOrForts c.toSimpleGraph).card := by
  let restrict (F : Finset V) (c : G.ConnectedComponent) : Finset c :=
    Finset.univ.filter fun v => (v : V) ∈ F
  have hmem (F : Finset V) (c : G.ConnectedComponent) (v : c) :
      v ∈ restrict F c ↔ (v : V) ∈ F := by simp [restrict]
  have hcard (F : Finset V) (c : G.ConnectedComponent) [DecidableEq c] (v : c) :
      (finiteNeighbors c.toSimpleGraph v ∩ restrict F c).card =
        (finiteNeighbors G (v : V) ∩ F).card := by
    let e : c ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let N := finiteNeighbors c.toSimpleGraph v ∩ restrict F c
    have heq : N.map e = finiteNeighbors G (v : V) ∩ F := by
      ext u
      constructor
      · intro hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨ha, hm⟩ := Finset.mem_inter.mp hw
        have ha' : c.toSimpleGraph.Adj v w := mem_neighbors.mp ha
        exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr ha', (hmem F c w).mp hm⟩
      · intro hu
        obtain ⟨ha, hm⟩ := Finset.mem_inter.mp hu
        have hadj := mem_neighbors.mp ha
        let w : c := ⟨u, (c.mem_supp_congr_adj hadj).mp v.property⟩
        exact Finset.mem_map.mpr ⟨w, Finset.mem_inter.mpr
          ⟨mem_neighbors.mpr hadj, (hmem F c w).mpr hm⟩, rfl⟩
    rw [← heq, Finset.card_map]
  have hiff (F : Finset V) :
      F ∈ emptyOrForts G ↔ ∀ c : G.ConnectedComponent,
        restrict F c ∈ emptyOrForts c.toSimpleGraph := by
    simp only [mem_emptyOrForts]
    constructor
    · intro h c v hv
      rw [@hcard F c (Classical.decEq c) v]
      exact h v (fun hm => hv ((hmem F c v).mpr hm))
    · intro h v hv
      let c := G.connectedComponentMk v
      let w : c := ⟨v, rfl⟩
      rw [← @hcard F c (Classical.decEq c) w]
      exact h c w (fun hm => hv ((hmem F c w).mp hm))
  let assemble (F : ∀ c : G.ConnectedComponent, Finset c) : Finset V :=
    Finset.univ.filter fun v =>
      (⟨v, rfl⟩ : G.connectedComponentMk v) ∈ F (G.connectedComponentMk v)
  have hrestrict (F : ∀ c : G.ConnectedComponent, Finset c) (c : G.ConnectedComponent) :
      restrict (assemble F) c = F c := by
    ext ⟨v, hv⟩
    change G.connectedComponentMk v = c at hv
    subst c
    simp [hmem, assemble]
  let e : (emptyOrForts G : Type u) ≃
      (∀ c : G.ConnectedComponent, (emptyOrForts c.toSimpleGraph : Type u)) :=
    { toFun := fun F c => ⟨restrict F c, (hiff F).mp F.property c⟩
      invFun := fun F => ⟨assemble (fun c => F c), (hiff _).mpr
        (fun c => (hrestrict (fun d => F d) c).symm ▸ (F c).property)⟩
      left_inv := by
        intro F
        apply Subtype.ext
        ext v
        simp [assemble, hmem]
      right_inv := by
        intro F
        funext c
        exact Subtype.ext (hrestrict (fun d => F d) c) }
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

/-- Every finite simple graph of order n has at least 2^n empty-or-fort sets in its seventh power. -/
theorem two_pow_card_le (G : SimpleGraph V) :
    2 ^ Fintype.card V ≤ (emptyOrForts G).card ^ 7 := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite c
  let e : V ≃ (Σ c : G.ConnectedComponent, c) :=
    { toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      invFun := fun v => v.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨c, v, hv⟩
        change G.connectedComponentMk v = c at hv
        subst c
        rfl }
  have hn : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c :=
    (Fintype.card_congr e).trans Fintype.card_sigma
  rw [hn, card_emptyOrForts_eq_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
  exact Finset.prod_le_prod fun c _ => connected_bound c.toSimpleGraph c.connected_toSimpleGraph

private theorem forts_card_le_compatibleCount (G : SimpleGraph V) :
    (forts G).card ≤ compatibleCount G := by
  unfold compatibleCount
  have hi : Set.InjOn (fun F : Finset V => ({F} : Finset (Finset V))) ↑(forts G) := by
    intro A _ B _ h
    simpa using h
  rw [← Finset.card_image_of_injOn hi]
  apply Finset.card_le_card
  intro C hC
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hC
  simp [Finset.mem_powerset, IsCompatible, hF]

private theorem compatibleCount_le (G : SimpleGraph V) (N : ℕ) (hN : Fintype.card V ≤ N) :
    compatibleCount G ≤ 2 ^ (2 ^ N - 1) - 1 := by
  have hF : (forts G).card + 1 ≤ 2 ^ N := by
    rw [← card_emptyOrForts]
    exact (Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset]
      exact Nat.pow_le_pow_right (by decide) hN)
  have hC : compatibleCount G + 1 ≤ 2 ^ (forts G).card := by
    let S := (forts G).powerset.filter IsCompatible
    have hE : ∅ ∉ S := by simp [S, IsCompatible]
    rw [show compatibleCount G = S.card from rfl, ← Finset.card_insert_of_notMem hE,
      ← Finset.card_powerset]
    apply Finset.card_le_card
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | h
    · simp
    · exact (Finset.mem_filter.mp h).1
  have hp : 2 ^ (forts G).card ≤ 2 ^ (2 ^ N - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem eventually_exponential_dominates (C d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (C * (n + 1) ^ d + 1) ^ 7 < 2 ^ n := by
  open Filter in
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) ^ (d * 7) / 2 ^ m) *
      (2 * ((C : ℝ) + 1) ^ 7)) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_const_div_const_pow_of_one_lt (d * 7) (show (1 : ℝ) < 2 by norm_num))
        |>.mul_const (2 * ((C : ℝ) + 1) ^ 7)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN (n + 1) (by omega)
  change (((n + 1 : ℕ) : ℝ) ^ (d * 7) / 2 ^ (n + 1)) *
    (2 * ((C : ℝ) + 1) ^ 7) < 1 at h
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hh : ((C : ℝ) + 1) ^ 7 * (((n + 1 : ℕ) : ℝ) ^ d) ^ 7 < 2 ^ n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos, one_mul, pow_succ (2 : ℝ) n, pow_mul] at h
    have h' : 2 * (((C : ℝ) + 1) ^ 7 * (((n + 1 : ℕ) : ℝ) ^ d) ^ 7) <
        2 * (2 : ℝ) ^ n := by
      convert h using 1 <;> ring
    linarith only [h']
  have hnat : (C + 1) ^ 7 * ((n + 1) ^ d) ^ 7 < 2 ^ n := by exact_mod_cast hh
  refine lt_of_le_of_lt ?_ hnat
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul, Nat.one_mul]
  have : 0 < (n + 1) ^ d := by positivity
  omega

/-- A uniform polynomial bound for the compatible-collection counts exists exactly when all
vertex orders in the family share a bound. -/
theorem result {ι : Type w} (W : ι → Type u) [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) :
    (∃ C d : ℕ, ∀ i, compatibleCount (G i) ≤ C * (Fintype.card (W i) + 1) ^ d) ↔
      ∃ N : ℕ, ∀ i, Fintype.card (W i) ≤ N := by
  constructor
  · rintro ⟨C, d, h⟩
    obtain ⟨N, hN⟩ := eventually_exponential_dominates C d
    refine ⟨N, fun i => ?_⟩
    by_contra! hi
    have hM : (emptyOrForts (G i)).card ≤ C * (Fintype.card (W i) + 1) ^ d + 1 := by
      rw [card_emptyOrForts]
      exact Nat.add_le_add_right ((forts_card_le_compatibleCount (G i)).trans (h i)) 1
    exact (not_lt_of_ge ((two_pow_card_le (G i)).trans (Nat.pow_le_pow_left hM 7)))
      (hN _ hi.le)
  · rintro ⟨N, hN⟩
    exact ⟨2 ^ (2 ^ N - 1) - 1, 0, fun i => by simpa using compatibleCount_le (G i) N (hN i)⟩

end

end D5.S3.Combinatorics.Graph.Forts.CompatibleCollections
