/- GID: D5/S3/Combinatorics/Graph/Forts/ApexConnections
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/ApexConnections
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Edges among apices with common private leaf pairs preserve minimal forts and the three fort parameters. -/

import D5.S3.Combinatorics.Graph.Forts.ApexTwoLeaves
import D5.S3.Combinatorics.Graph.Forts.DisjointCopies

/-! Edges between apices with private leaves preserve the minimal-fort hypergraph. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (zeroForcingNumber)
open MojallalQuestion61 (FeasibleWeight fractionalZeroForcing)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem minimalFort_avoids_privateLeaves {a p q : V}
    (hp : ∀ v, G.Adj v p ↔ v = a) (hq : ∀ v, G.Adj v q ↔ v = a)
    (hpq : p ≠ q) {F : Finset V} (hF : IsMinimalFort G F) : a ∉ F := by
  intro ha
  have hmem (l : V) (hl : ∀ v, G.Adj v l ↔ v = a) : l ∈ F := by
    by_contra hn
    obtain ⟨w, _, hlw, hwa⟩ :=
      ((isFort_iff G F).mp hF.1).2 l hn a ha ((hl a).mpr rfl).symm
    exact hwa ((hl w).mp hlw.symm)
  have hpair : IsFort G ({p, q} : Finset V) := by
    apply (isFort_iff G _).mpr
    refine ⟨⟨p, by simp⟩, ?_⟩
    intro v _ x hx hvx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hv := (hp v).mp hvx
      exact ⟨q, by simp, (hq v).mpr hv, hpq.symm⟩
    · have he := Finset.mem_singleton.mp hx
      subst x
      have hv := (hq v).mp hvx
      exact ⟨p, by simp, (hp v).mpr hv, hpq⟩
  have hsub : ({p, q} : Finset V) ⊆ F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hx
    · rw [he]
      exact hmem p hp
    · rw [Finset.mem_singleton.mp hx]
      exact hmem q hq
  have heq := hF.2 hsub hpair
  have han : a ∈ ({p, q} : Finset V) := by
    rw [heq]
    exact ha
  rcases Finset.mem_insert.mp han with he | he
  · exact G.ne_of_adj ((hp a).mpr rfl) he
  · exact G.ne_of_adj ((hq a).mpr rfl) (Finset.mem_singleton.mp he)

/-- Edges whose two endpoints belong to a set of apices with common private leaf pairs
can change arbitrarily without changing any inclusion-minimal fort. -/
theorem isMinimalFort_iff_of_privateLeaves (A : Set V)
    (hAdj : ∀ v x, x ∉ A → (G.Adj v x ↔ H.Adj v x))
    (hLeaves : ∀ a ∈ A, ∃ p q : V, p ≠ q ∧
      (∀ v, G.Adj v p ↔ v = a) ∧ (∀ v, G.Adj v q ↔ v = a) ∧
      (∀ v, H.Adj v p ↔ v = a) ∧ (∀ v, H.Adj v q ↔ v = a))
    (F : Finset V) : IsMinimalFort G F ↔ IsMinimalFort H F := by
  have hfort (T : Finset V) (hT : ∀ x ∈ T, x ∉ A) : IsFort G T ↔ IsFort H T := by
    rw [isFort_iff G, isFort_iff H]
    constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
    · intro v hv x hx hvx
      obtain ⟨y, hy, hvy, hyx⟩ := h v hv x hx ((hAdj v x (hT x hx)).mpr hvx)
      exact ⟨y, hy, (hAdj v y (hT y hy)).mp hvy, hyx⟩
    · intro v hv x hx hvx
      obtain ⟨y, hy, hvy, hyx⟩ := h v hv x hx ((hAdj v x (hT x hx)).mp hvx)
      exact ⟨y, hy, (hAdj v y (hT y hy)).mpr hvy, hyx⟩
  constructor
  · intro hF
    have havoid (x : V) (hx : x ∈ F) : x ∉ A := by
      intro ha
      obtain ⟨p, q, hpq, hp, hq, _, _⟩ := hLeaves x ha
      exact minimalFort_avoids_privateLeaves G hp hq hpq hF hx
    refine ⟨(hfort F havoid).mp hF.1, ?_⟩
    intro T hTF hT
    exact hF.2 hTF ((hfort T (fun x hx => havoid x (hTF hx))).mpr hT)
  · intro hF
    have havoid (x : V) (hx : x ∈ F) : x ∉ A := by
      intro ha
      obtain ⟨p, q, hpq, _, _, hp, hq⟩ := hLeaves x ha
      exact minimalFort_avoids_privateLeaves H hp hq hpq hF hx
    refine ⟨(hfort F havoid).mpr hF.1, ?_⟩
    intro T hTF hT
    exact hF.2 hTF ((hfort T (fun x hx => havoid x (hTF hx))).mp hT)

private theorem fortPackingNumber_le_of_contains
    (h : ∀ F, IsFort G F → ∃ T ⊆ F, IsFort H T) :
    fortPackingNumber G ≤ fortPackingNumber H := by
  classical
  apply fortPackingNumber_le G
  intro P hP
  have hsub (F : {F // F ∈ P}) := h F.val (hP.1 F.val F.property)
  let select (F : {F // F ∈ P}) : Finset V := (hsub F).choose
  have hs (F : {F // F ∈ P}) : select F ⊆ F.val ∧ IsFort H (select F) :=
    (hsub F).choose_spec
  have hd (F T : {F // F ∈ P}) (hne : F ≠ T) : Disjoint (select F) (select T) := by
    have hne' : F.val ≠ T.val := fun he => hne (Subtype.ext he)
    exact Finset.disjoint_left.mpr fun v hv hw =>
      Finset.disjoint_left.mp (hP.2 F.property T.property hne') ((hs F).1 hv) ((hs T).1 hw)
  have hinj : Function.Injective select := by
    intro F T he
    by_contra hne
    obtain ⟨v, hv⟩ := (hs F).2.1
    exact Finset.disjoint_left.mp (hd F T hne) hv (he ▸ hv)
  have hpack : IsFortPacking H (Finset.univ.image select) := by
    constructor
    · intro F hF
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hF
      exact (hs T).2
    · intro F hF T hT hne
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hT
      exact hd U W (fun he => hne (congrArg select he))
  simpa [Finset.card_image_of_injective _ hinj] using
    packing_card_le_fortPackingNumber H hpack

/-- All three parameters depend only on the minimal forts. -/
theorem parameters_eq_of_minimalForts
    (h : ∀ F, IsMinimalFort G F ↔ IsMinimalFort H F) :
    fortPackingNumber G = fortPackingNumber H ∧
      fractionalZeroForcing G = fractionalZeroForcing H ∧
      zeroForcingNumber G = zeroForcingNumber H := by
  classical
  have hGH (F : Finset V) (hF : IsFort G F) : ∃ T ⊆ F, IsFort H T := by
    obtain ⟨T, hTF, hT⟩ := exists_minimalFort_subset G hF
    exact ⟨T, hTF, ((h T).mp hT).1⟩
  have hHG (F : Finset V) (hF : IsFort H F) : ∃ T ⊆ F, IsFort G T := by
    obtain ⟨T, hTF, hT⟩ := exists_minimalFort_subset H hF
    exact ⟨T, hTF, ((h T).mpr hT).1⟩
  have hit (S : Finset V) : IsFortTransversal G S ↔ IsFortTransversal H S := by
    constructor
    · intro hS F hF
      obtain ⟨T, hTF, hT⟩ := hHG F hF
      obtain ⟨v, hv⟩ := hS hT
      exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        hTF (Finset.mem_inter.mp hv).2⟩⟩
    · intro hS F hF
      obtain ⟨T, hTF, hT⟩ := hGH F hF
      obtain ⟨v, hv⟩ := hS hT
      exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        hTF (Finset.mem_inter.mp hv).2⟩⟩
  have cover (w : V → ℝ) : FeasibleWeight G w ↔ FeasibleWeight H w := by
    constructor
    · intro hw
      refine ⟨hw.1, ?_⟩
      intro F hF
      obtain ⟨T, hTF, hT⟩ := hHG F hF
      exact (hw.2 T hT).trans (Finset.sum_le_sum_of_subset_of_nonneg hTF fun v _ _ => hw.1 v)
    · intro hw
      refine ⟨hw.1, ?_⟩
      intro F hF
      obtain ⟨T, hTF, hT⟩ := hGH F hF
      exact (hw.2 T hT).trans (Finset.sum_le_sum_of_subset_of_nonneg hTF fun v _ _ => hw.1 v)
  refine ⟨le_antisymm (fortPackingNumber_le_of_contains G H hGH)
    (fortPackingNumber_le_of_contains H G hHG), ?_, ?_⟩
  · apply le_antisymm
    · exact le_fractionalZeroForcingNumber H fun w hw =>
        fractionalZeroForcingNumber_le_cover_cost G ((cover w).mpr hw)
    · exact le_fractionalZeroForcingNumber G fun w hw =>
        fractionalZeroForcingNumber_le_cover_cost H ((cover w).mp hw)
  · apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := exists_minimum_transversal H
      rw [← hcard]
      exact zeroForcingNumber_le_transversal_card G ((hit S).mpr hS)
    · obtain ⟨S, hS, hcard⟩ := exists_minimum_transversal G
      rw [← hcard]
      exact zeroForcingNumber_le_transversal_card H ((hit S).mp hS)

end D5.S3.Combinatorics.Graph.Forts

namespace D5.S3.Combinatorics.Graph.Forts.ApexConnections

variable {ι V : Type*}

abbrev Vertex (ι V : Type*) := ι × ApexTwoLeaves.Vertex V

/-- Take disjoint apex gadgets and add the edges of C between their apices. -/
def graph (C : SimpleGraph ι) (G : SimpleGraph V) : SimpleGraph (Vertex ι V) where
  Adj x y := (DisjointCopies.graph ι (ApexTwoLeaves.graph G)).Adj x y ∨
    (x.2 = none ∧ y.2 = none ∧ C.Adj x.1 y.1)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
    (fun h => Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim
    (fun h => (DisjointCopies.graph ι (ApexTwoLeaves.graph G)).ne_of_adj h rfl)
    (fun h => C.ne_of_adj h.2.2 rfl)⟩

instance [DecidableEq ι] [DecidableEq V] (C : SimpleGraph ι) (G : SimpleGraph V)
    [DecidableRel C.Adj] [DecidableRel G.Adj] : DecidableRel (graph C G).Adj :=
  fun x y => inferInstanceAs (Decidable
    ((DisjointCopies.graph ι (ApexTwoLeaves.graph G)).Adj x y ∨
      (x.2 = none ∧ y.2 = none ∧ C.Adj x.1 y.1)))

theorem adj_iff (C : SimpleGraph ι) (G : SimpleGraph V) (x y : Vertex ι V) :
    (graph C G).Adj x y ↔
      ((ApexTwoLeaves.graph G).Adj x.2 y.2 ∧ x.1 = y.1) ∨
        (x.2 = none ∧ y.2 = none ∧ C.Adj x.1 y.1) := by
  exact or_congr (DisjointCopies.adj_iff _ x y) Iff.rfl

private theorem base_adj_leaf_iff (G : SimpleGraph V) (x : Vertex ι V) (i : ι)
    (b : Bool) :
    (DisjointCopies.graph ι (ApexTwoLeaves.graph G)).Adj x (i, ApexTwoLeaves.leaf b) ↔
      x = (i, none) := by
  rcases x with ⟨j, v⟩
  rw [DisjointCopies.adj_iff]
  rcases v with _ | (_ | _) <;>
    simp [ApexTwoLeaves.graph, ApexTwoLeaves.leaf, PStableJoin.universalJoin, SimpleGraph.sum]

private theorem adj_leaf_iff (C : SimpleGraph ι) (G : SimpleGraph V)
    (x : Vertex ι V) (i : ι) (b : Bool) :
    (graph C G).Adj x (i, ApexTwoLeaves.leaf b) ↔ x = (i, none) := by
  change ((DisjointCopies.graph ι (ApexTwoLeaves.graph G)).Adj x
    (i, ApexTwoLeaves.leaf b) ∨
      (x.2 = none ∧ ApexTwoLeaves.leaf b = none ∧ C.Adj x.1 i)) ↔ _
  rw [base_adj_leaf_iff]
  simp [ApexTwoLeaves.leaf]

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable (C : SimpleGraph ι) (G : SimpleGraph V) [DecidableRel C.Adj] [DecidableRel G.Adj]

/-- The entire minimal-fort family is independent of the connector graph C. -/
theorem isMinimalFort_iff_disjointCopies (F : Finset (Vertex ι V)) :
    IsMinimalFort (graph C G) F ↔
      IsMinimalFort (DisjointCopies.graph ι (ApexTwoLeaves.graph G)) F := by
  let A : Set (Vertex ι V) := {x | x.2 = none}
  refine isMinimalFort_iff_of_privateLeaves (graph C G)
    (DisjointCopies.graph ι (ApexTwoLeaves.graph G)) A ?_ ?_ F
  · intro v x hx
    change x.2 ≠ none at hx
    change ((DisjointCopies.graph ι (ApexTwoLeaves.graph G)).Adj v x ∨
      (v.2 = none ∧ x.2 = none ∧ C.Adj v.1 x.1)) ↔ _
    simp [hx]
  · rintro ⟨i, v⟩ hv
    change v = none at hv
    subst v
    exact ⟨(i, ApexTwoLeaves.leaf false), (i, ApexTwoLeaves.leaf true),
      by simp [ApexTwoLeaves.leaf], fun x => adj_leaf_iff C G x i false,
      fun x => adj_leaf_iff C G x i true, fun x => base_adj_leaf_iff G x i false,
      fun x => base_adj_leaf_iff G x i true⟩

end D5.S3.Combinatorics.Graph.Forts.ApexConnections
