/- GID: D5/S3/Topology/Separation/CameronVinodKumar
   generality: G
   mirror-B: D5/B/S3/Topology/Separation/CameronVinodKumar
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A second-countable T1 topology on the naturals realizes the binary Rado graph. -/

import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Topology.Separation.Basic

/-!
# The inseparability graph in Cameron–Vinod Kumar, Remark 10.9

The topology uses the entire vertex set of the binary Rado graph. Its
subbasis consists of two sides for each ordered nonedge and the complements
of singletons. The sides use an independent sequence already in the graph.

Source: Cameron and Vinod Kumar, *Graphs on topological spaces*,
arXiv:2610.14783v1, Definition 3.1(ii) and Remark 10.9.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Topology.Separation.CameronVinodKumar

open Set TopologicalSpace
open scoped BigOperators SimpleGraph

/-- Binary adjacency reads the bit indexed by the smaller vertex in the larger vertex. -/
def binaryRado : SimpleGraph ℕ where
  Adj x y := (x < y ∧ y.testBit x = true) ∨ (y < x ∧ x.testBit y = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (fun h => Nat.lt_irrefl x h.1) (fun h => Nat.lt_irrefl x h.1)⟩

private theorem adj_iff_bit {x y : ℕ} (h : x < y) :
    binaryRado.Adj x y ↔ y.testBit x = true := by
  change (_ ∧ _) ∨ (_ ∧ _) ↔ _
  simp [h, Nat.not_lt_of_ge h.le]

/-- Arbitrary finite disjoint bit demands admit a witness above any prescribed bound. -/
private theorem exists_testBit_pattern (ones zeros : Finset ℕ) (h : Disjoint ones zeros) (bound : ℕ) :
    ∃ n : ℕ, bound < n ∧
      (∀ i ∈ ones, n.testBit i = true) ∧ (∀ i ∈ zeros, n.testBit i = false) := by
  let k := max bound ((ones ∪ zeros).sup id) + 1
  let bits := insert k ones
  let n := ∑ i ∈ bits, (2 : ℕ) ^ i
  have bit_iff (i : ℕ) : n.testBit i = true ↔ i ∈ bits := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    exact Finset.toFinset_bitIndices_sum_two_pow bits ▸ Iff.rfl
  have hk : k < n := Finset.lt_geomSum_of_mem (by decide) (Finset.mem_insert_self _ _)
  refine ⟨n, lt_trans ?_ hk, fun i hi => (bit_iff i).mpr (Finset.mem_insert_of_mem hi), ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)
  · intro i hi
    have hi_bound : i ≤ (ones ∪ zeros).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_right ones hi)
    have hik : i ≠ k := ne_of_lt <|
      lt_of_le_of_lt (hi_bound.trans (le_max_right _ _)) (Nat.lt_succ_self _)
    apply Bool.eq_false_iff.mpr
    exact fun hb => (Finset.disjoint_left.mp h)
      ((Finset.mem_insert.mp ((bit_iff i).mp hb)).resolve_left hik) hi

/-- The Rado extension property asks for a fresh vertex for each finite disjoint pair. -/
private def HasFiniteExtension (G : SimpleGraph ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q →
    ∃ z : ℕ, z ∉ P ∪ Q ∧ (∀ a ∈ P, G.Adj a z) ∧ (∀ b ∈ Q, ¬ G.Adj b z)

private theorem binaryRado_finiteExtension : HasFiniteExtension binaryRado := by
  intro P Q hd
  obtain ⟨z, hz, hP, hQ⟩ := exists_testBit_pattern P Q hd ((P ∪ Q).sup id)
  have below {a : ℕ} (ha : a ∈ P ∪ Q) : a < z :=
    lt_of_le_of_lt (Finset.le_sup (f := id) ha) hz
  refine ⟨z, fun ha => (Nat.lt_irrefl z) (below ha), ?_, ?_⟩
  · intro a ha
    exact (adj_iff_bit (below (Finset.mem_union_left Q ha))).mpr (hP a ha)
  · intro b hb hab
    have ht := (adj_iff_bit (below (Finset.mem_union_right P hb))).mp hab
    rw [hQ b hb] at ht
    contradiction

private def exponent (n : ℕ) : ℕ := 2 * n + 1

private def tail (n : ℕ) : ℕ := 2 ^ exponent n

private theorem index_lt_tail (n : ℕ) : n < tail n := by
  have hn : n ≤ exponent n := by unfold exponent; omega
  exact lt_of_le_of_lt hn (Nat.lt_two_pow_self)

private theorem tail_injective : Function.Injective tail := by
  intro m n h
  have he := (Nat.pow_right_inj (a := 2) (by decide)).mp h
  unfold exponent at he
  omega

private theorem below_exponent {a n : ℕ} (h : a < exponent n) :
    a ≠ tail n ∧ ¬ binaryRado.Adj a (tail n) := by
  have hlt : a < tail n := h.trans Nat.lt_two_pow_self
  refine ⟨hlt.ne, ?_⟩
  rw [adj_iff_bit hlt, tail, Nat.testBit_two_pow_of_ne h.ne.symm]
  decide

private theorem tail_independent (m n : ℕ) : ¬ binaryRado.Adj (tail m) (tail n) := by
  have bit_false (i j : ℕ) : (tail i).testBit (tail j) = false := by
    have even_tail : tail j % 2 = 0 := by
      simp [tail, exponent, pow_succ]
    have distinct : exponent i ≠ tail j := by
      intro h
      rw [← h, exponent] at even_tail
      omega
    exact Nat.testBit_two_pow_of_ne distinct
  change ¬ ((_ ∧ _) ∨ (_ ∧ _))
  simp [bit_false]

private def Nonedge := {p : ℕ × ℕ // p.1 < p.2 ∧ ¬ binaryRado.Adj p.1 p.2}

private instance : Countable Nonedge :=
  inferInstanceAs (Countable {p : ℕ × ℕ // p.1 < p.2 ∧ ¬ binaryRado.Adj p.1 p.2})

private def coord (e : Nonedge) : ℕ := Nat.pair e.1.1 e.1.2

private theorem coord_injective : Function.Injective coord := by
  intro e f h
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  exact Subtype.ext (Prod.ext h₁ h₂)

private def side (e : Nonedge) (b : Bool) : Set ℕ :=
  {z | z = (if b then e.1.2 else e.1.1) ∨
    ∃ n : ℕ, z = tail n ∧ e.1.2 < exponent n ∧ n.testBit (coord e) = b}

private theorem cross_side {e : Nonedge} {u v : ℕ}
    (hu : u ∈ side e false) (hv : v ∈ side e true) :
    u ≠ v ∧ ¬ binaryRado.Adj u v := by
  change u = e.1.1 ∨ _ at hu
  change v = e.1.2 ∨ _ at hv
  rcases hu with rfl | ⟨m, rfl, hm, hmbit⟩
  · rcases hv with rfl | ⟨n, rfl, hn, _⟩
    · exact ⟨e.2.1.ne, e.2.2⟩
    · exact below_exponent (e.2.1.trans hn)
  · rcases hv with rfl | ⟨n, rfl, _, hnbit⟩
    · obtain ⟨hne, hna⟩ := below_exponent hm
      exact ⟨hne.symm, fun h => hna h.symm⟩
    · refine ⟨?_, tail_independent m n⟩
      intro h
      have hmn := tail_injective h
      rw [hmn, hnbit] at hmbit
      contradiction

private theorem sides_disjoint (e : Nonedge) : Disjoint (side e false) (side e true) :=
  Set.disjoint_left.mpr fun _ hu hv => (cross_side hu hv).1 rfl

private abbrev Generator := (Nonedge × Bool) ⊕ ℕ

private def generator : Generator → Set ℕ
  | .inl (e, b) => side e b
  | .inr z => ({z} : Set ℕ)ᶜ

/-- A topology on the same naturals used as vertices by the binary Rado graph. -/
@[instance_reducible] private def radoTopology : TopologicalSpace ℕ :=
  generateFrom (Set.range generator)

private theorem generator_open (i : Generator) : @IsOpen ℕ radoTopology (generator i) :=
  isOpen_generateFrom_of_mem ⟨i, rfl⟩

private def lowerBound : Generator → ℕ
  | .inl (e, _) => e.1.2
  | .inr z => z

private def bitDemand (b : Bool) : Generator → Finset ℕ
  | .inl (e, c) => if c = b then {coord e} else ∅
  | .inr _ => ∅

private theorem mem_bitDemands {I : Finset Generator} {b : Bool} {k : ℕ} :
    k ∈ I.biUnion (bitDemand b) ↔ ∃ e : Nonedge, Sum.inl (e, b) ∈ I ∧ k = coord e := by
  classical
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨e, c⟩ | z, hi, hk⟩
    · by_cases h : c = b
      · subst c
        exact ⟨e, hi, by simpa [bitDemand] using hk⟩
      · simp [bitDemand, h] at hk
    · simp [bitDemand] at hk
  · rintro ⟨e, hi, rfl⟩
    exact ⟨.inl (e, b), hi, by simp [bitDemand]⟩

/-- Every finite selection of generators containing one or the other endpoint of
an edge has a common point belonging to the existing independent sequence. -/
private theorem finite_generators_meet {x y : ℕ} (hxy : binaryRado.Adj x y)
    (I : Finset Generator) (hI : ∀ i ∈ I, x ∈ generator i ∨ y ∈ generator i) :
    ∃ n : ℕ, ∀ i ∈ I, tail n ∈ generator i := by
  classical
  let ones := I.biUnion (bitDemand true)
  let zeros := I.biUnion (bitDemand false)
  have compatible : Disjoint ones zeros := by
    apply Finset.disjoint_left.mpr
    intro k hk₁ hk₀
    obtain ⟨e, he, hec⟩ := mem_bitDemands.mp hk₁
    obtain ⟨f, hf, hfc⟩ := mem_bitDemands.mp hk₀
    have hef : e = f := coord_injective (hec.symm.trans hfc)
    subst f
    rcases hI (.inl (e, false)) hf with hx₀ | hy₀ <;>
      rcases hI (.inl (e, true)) he with hx₁ | hy₁
    · exact (cross_side hx₀ hx₁).1 rfl
    · exact (cross_side hx₀ hy₁).2 hxy
    · exact (cross_side hy₀ hx₁).2 hxy.symm
    · exact (cross_side hy₀ hy₁).1 rfl
  -- The same bound clears the tail cutoffs and every deleted singleton.
  obtain ⟨n, hn, hones, hzeros⟩ := exists_testBit_pattern ones zeros compatible (I.sup lowerBound)
  refine ⟨n, ?_⟩
  intro i hi
  have hbound : lowerBound i < n :=
    lt_of_le_of_lt (Finset.le_sup (f := lowerBound) hi) hn
  cases i with
  | inl p =>
    obtain ⟨e, b⟩ := p
    have he : e.1.2 < n := hbound
    have hexp : n ≤ exponent n := by unfold exponent; omega
    refine Or.inr ⟨n, rfl, he.trans_le hexp, ?_⟩
    cases b with
    | false => exact hzeros _ (mem_bitDemands.mpr ⟨e, hi, rfl⟩)
    | true => exact hones _ (mem_bitDemands.mpr ⟨e, hi, rfl⟩)
  | inr z =>
    have hz : z < n := hbound
    exact show tail n ∉ ({z} : Set ℕ) from
      fun h => (hz.trans (index_lt_tail n)).ne (Set.mem_singleton_iff.mp h).symm

private theorem edge_open_meet {x y : ℕ} (hxy : binaryRado.Adj x y)
    {U V : Set ℕ} (hU : @IsOpen ℕ radoTopology U) (hV : @IsOpen ℕ radoTopology V)
    (hx : x ∈ U) (hy : y ∈ V) : (U ∩ V).Nonempty := by
  classical
  let : TopologicalSpace ℕ := radoTopology
  have basis := isTopologicalBasis_of_subbasis (t := radoTopology)
    (s := Set.range generator) rfl
  obtain ⟨_, ⟨F, ⟨hF, hFg⟩, rfl⟩, hxF, hFU⟩ := basis.isOpen_iff.mp hU x hx
  obtain ⟨_, ⟨G, ⟨hG, hGg⟩, rfl⟩, hyG, hGV⟩ := basis.isOpen_iff.mp hV y hy
  have hsub : F ∪ G ⊆ generator '' Set.univ := by
    rw [Set.image_univ]
    exact Set.union_subset hFg hGg
  obtain ⟨J, _, hJ, himage⟩ := (hF.union hG).exists_subset_finite_image_eq hsub
  obtain ⟨n, hn⟩ := finite_generators_meet hxy hJ.toFinset (by
    intro i hi
    have hmem : generator i ∈ F ∪ G := by
      rw [← himage]
      exact ⟨i, hJ.mem_toFinset.mp hi, rfl⟩
    exact hmem.elim (fun h => Or.inl (Set.mem_sInter.mp hxF _ h))
      (fun h => Or.inr (Set.mem_sInter.mp hyG _ h)))
  have tail_mem {W : Set ℕ} (hW : W ∈ F ∪ G) : tail n ∈ W := by
    rw [← himage] at hW
    obtain ⟨i, hi, rfl⟩ := hW
    exact hn i (hJ.mem_toFinset.mpr hi)
  exact ⟨tail n, hFU (Set.mem_sInter.mpr fun _ h => tail_mem (Or.inl h)),
    hGV (Set.mem_sInter.mpr fun _ h => tail_mem (Or.inr h))⟩

private theorem ordered_nonedge_open_separation {x y : ℕ}
    (hlt : x < y) (hna : ¬ binaryRado.Adj x y) :
    ∃ U V : Set ℕ, @IsOpen ℕ radoTopology U ∧ @IsOpen ℕ radoTopology V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  let e : Nonedge := ⟨(x, y), hlt, hna⟩
  exact ⟨side e false, side e true, generator_open (.inl (e, false)),
    generator_open (.inl (e, true)), Or.inl rfl, Or.inl rfl, sides_disjoint e⟩

/-- On distinct vertices, binary adjacency is exactly intersection of every
pair of open neighborhoods in the constructed topology. -/
private theorem rado_adj_iff_open_neighborhoods_meet {x y : ℕ} (hxy : x ≠ y) :
    binaryRado.Adj x y ↔
      ∀ U V : Set ℕ, @IsOpen ℕ radoTopology U → @IsOpen ℕ radoTopology V →
        x ∈ U → y ∈ V → (U ∩ V).Nonempty := by
  classical
  refine ⟨fun h U V hU hV hx hy => edge_open_meet h hU hV hx hy, ?_⟩
  intro h
  by_contra hna
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := ordered_nonedge_open_separation hlt hna
    obtain ⟨z, hzU, hzV⟩ := h U V hU hV hx hy
    exact Set.disjoint_left.mp hd hzU hzV
  · obtain ⟨V, U, hV, hU, hy, hx, hd⟩ :=
      ordered_nonedge_open_separation hgt (fun ha => hna ha.symm)
    obtain ⟨z, hzU, hzV⟩ := h U V hU hV hx hy
    exact Set.disjoint_left.mp hd hzV hzU

/-- The equivalent formulation with arbitrary neighborhoods. -/
private theorem rado_adj_iff_neighborhoods_meet {x y : ℕ} (hxy : x ≠ y) :
    binaryRado.Adj x y ↔
      ∀ U ∈ @nhds ℕ radoTopology x, ∀ V ∈ @nhds ℕ radoTopology y,
        (U ∩ V).Nonempty := by
  let : TopologicalSpace ℕ := radoTopology
  rw [rado_adj_iff_open_neighborhoods_meet hxy]
  constructor
  · intro h U hx V hy
    obtain ⟨U', hU'sub, hU', hx'⟩ := mem_nhds_iff.mp hx
    obtain ⟨V', hV'sub, hV', hy'⟩ := mem_nhds_iff.mp hy
    exact (h U' V' hU' hV' hx' hy').mono (Set.inter_subset_inter hU'sub hV'sub)
  · intro h U V hU hV hx hy
    exact h U (hU.mem_nhds hx) V (hV.mem_nhds hy)

/-- The graph of Definition 3.1(ii) on the entire space. -/
def inseparabilityGraph {X : Type*} (t : TopologicalSpace X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∀ U ∈ @nhds X t x, ∀ V ∈ @nhds X t y, (U ∩ V).Nonempty
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, fun U hU V hV => ?_⟩
    simpa only [Set.inter_comm V U] using h.2 V hV U hU
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem inseparabilityGraph_radoTopology : inseparabilityGraph radoTopology = binaryRado := by
  ext x y
  change (x ≠ y ∧ _) ↔ _
  exact ⟨fun h => (rado_adj_iff_neighborhoods_meet h.1).mpr h.2,
    fun h => ⟨h.ne, (rado_adj_iff_neighborhoods_meet h.ne).mp h⟩⟩

/-- Remark 10.9 with equality on the entire carrier and the finite extension
property of the resulting graph. The topology is also T₁ and second countable. -/
theorem remark_10_9 :
    ∃ t : TopologicalSpace ℕ, @T1Space ℕ t ∧ @SecondCountableTopology ℕ t ∧
      inseparabilityGraph t = binaryRado ∧ Nonempty (inseparabilityGraph t ≃g binaryRado) ∧
      (∀ P Q : Finset ℕ, Disjoint P Q →
        ∃ z : ℕ, z ∉ P ∪ Q ∧
          (∀ a ∈ P, (inseparabilityGraph t).Adj a z) ∧
          (∀ b ∈ Q, ¬ (inseparabilityGraph t).Adj b z)) := by
  have ht₁ : @T1Space ℕ radoTopology := by
    let : TopologicalSpace ℕ := radoTopology
    exact ⟨fun z => isOpen_compl_iff.mp (generator_open (.inr z))⟩
  have ht₂ : @SecondCountableTopology ℕ radoTopology :=
    SecondCountableTopology.mk' (Set.countable_range generator)
  refine ⟨radoTopology, ht₁, ht₂, inseparabilityGraph_radoTopology, ?_, ?_⟩
  · rw [inseparabilityGraph_radoTopology]
    exact ⟨SimpleGraph.Iso.refl⟩
  · rw [inseparabilityGraph_radoTopology]
    exact binaryRado_finiteExtension

end D5.S3.Topology.Separation.CameronVinodKumar
