import D5.S3.Combinatorics.Graph.UniDomination.PackingValue
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators

/-! The split graph of Foucaud–Gerard–Laforest–Pham, arXiv:2611.21210v1,
§3.2 and Appendix B. The triples are indexed in an arbitrary order. -/

namespace Foucaud45946

open GraphDomination45946

variable {p : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- The first `(p % 3) * p` gadgets receive one extra vertex. -/
def gadgetSize (p : ℕ) (i : Fin (3 * p)) : ℕ :=
  p / 3 - 1 + if i.val < (p % 3) * p then 1 else 0

abbrev Gadget (p : ℕ) := Σ i : Fin (3 * p), Fin (gadgetSize p i)

abbrev Vertex (p : ℕ) (X : Type*) := X ⊕ Gadget p

private theorem gadgetSize_pos (hp : 8 ≤ p) (i : Fin (3 * p)) :
    0 < gadgetSize p i := by
  unfold gadgetSize
  omega

private theorem gadgetSize_le (hp : 8 ≤ p) (i : Fin (3 * p)) :
    gadgetSize p i ≤ p / 3 - (if p % 3 = 0 then 1 else 0) := by
  unfold gadgetSize
  by_cases hr : p % 3 = 0
  · simp [hr]
  · simp only [hr, ite_false, Nat.sub_zero]
    split
    · omega
    · omega

private theorem three_mul_gadget_bound_lt (hp : 8 ≤ p) :
    3 * (p / 3 - (if p % 3 = 0 then 1 else 0)) < p := by
  split <;> omega

/-- The input universe is a clique. Gadget vertices are independent and have
precisely their indexed triple as neighbors. -/
def sourceGraph (C : Fin (3 * p) → Finset X) : SimpleGraph (Vertex p X) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inl x, .inr g => x ∈ C g.1
    | .inr g, .inl x => x ∈ C g.1
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro v
    cases v with
    | inl x => exact fun h => h rfl
    | inr g => exact id

/-- A split graph admits a partition into a clique and an independent set. -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K I : Set V, G.IsClique K ∧ G.IsIndepSet I ∧
    Disjoint K I ∧ K ∪ I = Set.univ

omit [Fintype X] [DecidableEq X] in
theorem sourceGraph_isSplit (C : Fin (3 * p) → Finset X) :
    IsSplitGraph (sourceGraph C) := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    change x ≠ y
    exact fun h => hxy (congrArg Sum.inl h)
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ _
    exact id
  · exact Set.disjoint_left.mpr (by rintro _ ⟨x, rfl⟩ ⟨g, hg⟩; cases hg)
  · ext (x | g) <;> simp

omit [DecidableEq X] in
theorem sourceGraph_order (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) :
    Fintype.card (Vertex p X) = p ^ 2 := by
  have hbonus : p % 3 * p ≤ 3 * p :=
    Nat.mul_le_mul_right p (by omega)
  have hfilter :
      ((Finset.range (3 * p)).filter fun i => i < p % 3 * p) =
        Finset.range (p % 3 * p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsum : (∑ i : Fin (3 * p), if i.val < p % 3 * p then 1 else 0) =
      p % 3 * p := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ i ∈ Finset.range (3 * p), if i < p % 3 * p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [dite_eq_left (Finset.mem_range.mp hi)]
      _ = _ := by simp [hfilter]
  calc
    Fintype.card (Vertex p X) =
        3 * p + ∑ i : Fin (3 * p), gadgetSize p i := by
      simp [hX]
    _ = 3 * p + (3 * p * (p / 3 - 1) + p % 3 * p) := by
      simp [gadgetSize, Finset.sum_add_distrib, hsum]
    _ = p ^ 2 := by
      have hq : p / 3 - 1 + 1 = p / 3 := by omega
      calc
        _ = (3 * (p / 3 - 1 + 1) + p % 3) * p := by ring
        _ = p ^ 2 := by rw [hq, Nat.div_add_mod, pow_two]

/-- The indexed triples containing an element of the RX3C universe. -/
def incident {ι : Type*} [Fintype ι] (C : ι → Finset X) (x : X) : Finset ι :=
  Finset.univ.filter fun i => x ∈ C i

/-- An exact cover is a subfamily of pairwise disjoint triples covering the universe. -/
def IsExactCover {ι : Type*} (C : ι → Finset X) (T : Finset ι) : Prop :=
  (↑T : Set ι).PairwiseDisjoint C ∧ T.biUnion C = Finset.univ

def HasExactCover {ι : Type*} (C : ι → Finset X) : Prop :=
  ∃ T, IsExactCover C T

omit [DecidableEq X] in
private theorem closedNeighborhood_gadget (C : Fin (3 * p) → Finset X)
    (g : Gadget p) :
    closedNeighborhood (sourceGraph C) (.inr g) = (C g.1).disjSum {g} := by
  classical
  ext (x | h)
  · change Sum.inl x ∈ closedNeighborhood (sourceGraph C) (Sum.inr g) ↔ _
    simp [sourceGraph]
  · change Sum.inr h ∈ closedNeighborhood (sourceGraph C) (Sum.inr g) ↔ _
    simp [sourceGraph]

private theorem closedNeighborhood_element (C : Fin (3 * p) → Finset X)
    (x : X) :
    closedNeighborhood (sourceGraph C) (.inl x) =
      Finset.univ.disjSum ((incident C x).sigma fun i =>
        (Finset.univ : Finset (Fin (gadgetSize p i)))) := by
  classical
  ext (y | g)
  · simp only [mem_closedNeighborhood, Finset.inl_mem_disjSum, Finset.mem_univ, iff_true]
    by_cases hy : y = x
    · exact Or.inl (congrArg Sum.inl hy)
    · exact Or.inr (Ne.symm hy)
  · simp [sourceGraph, incident]

omit [DecidableEq X] in
private theorem weight_gadgets (C : Fin (3 * p) → Finset X)
    (htriple : ∀ i, (C i).card = 3) (U : Finset (Gadget p)) :
    packingWeight (sourceGraph C) ((∅ : Finset X).disjSum U) = U.card * 4 := by
  classical
  simp [packingWeight, closedNeighborhood_gadget, htriple]

private theorem element_neighborhood_lt (C : Fin (3 * p) → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p)
    (hocc : ∀ x, (incident C x).card = 3) (x : X) :
    (closedNeighborhood (sourceGraph C) (.inl x)).card < 4 * p := by
  rw [closedNeighborhood_element, Finset.card_disjSum, Finset.card_univ, hX,
    Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hsmall : (∑ i ∈ incident C x, gadgetSize p i) < p := by
    calc
      _ ≤ ∑ _i ∈ incident C x, (p / 3 - (if p % 3 = 0 then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => gadgetSize_le hp i
      _ = 3 * (p / 3 - (if p % 3 = 0 then 1 else 0)) := by simp [hocc]
      _ < p := three_mul_gadget_bound_lt hp
  omega

omit [DecidableEq X] in
private theorem neighborhoods_gadget_disjoint (C : Fin (3 * p) → Finset X)
    {g h : Gadget p} (hne : g ≠ h) :
    Disjoint (closedNeighborhood (sourceGraph C) (.inr g))
      (closedNeighborhood (sourceGraph C) (.inr h)) ↔ Disjoint (C g.1) (C h.1) := by
  simp only [closedNeighborhood_gadget, Finset.disjoint_left]
  constructor
  · intro hd x hx hy
    exact hd (a := Sum.inl x) (by simpa) (by simpa)
  · intro hd v hv hw
    cases v with
    | inl x => exact hd (by simpa using hv) (by simpa using hw)
    | inr u =>
      have hg : u = g := by simpa using hv
      have hh : u = h := by simpa using hw
      exact hne (hg.symm.trans hh)

private theorem singleton_of_element_mem (C : Fin (3 * p) → Finset X)
    (htriple : ∀ i, (C i).card = 3) {S : Finset (Vertex p X)}
    (hS : IsTwoPacking (sourceGraph C) S) {x : X} (hx : Sum.inl x ∈ S) :
    S = {Sum.inl x} := by
  classical
  apply Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hx)
  intro v hv
  apply Finset.mem_singleton.mpr
  by_contra hvx
  have disj := Finset.disjoint_left.mp (hS hx hv (Ne.symm hvx))
  cases v with
  | inl y =>
    exact disj (a := Sum.inl y)
      (mem_closedNeighborhood.mpr (Or.inr (fun he => hvx (congrArg Sum.inl he.symm))))
      (mem_closedNeighborhood.mpr (Or.inl rfl))
  | inr g =>
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (C g.1).card by simp [htriple])
    exact disj (a := Sum.inl y) (by simp [closedNeighborhood_element])
      (mem_closedNeighborhood.mpr (Or.inr hy))

private theorem four_mul_of_exactCover (C : Fin (3 * p) → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3) :
    HasExactCover C → 4 * p ≤ packingValue (sourceGraph C) := by
  classical
  rintro ⟨T, hdisj, hcover⟩
  let rep : Fin (3 * p) ↪ Gadget p :=
    ⟨fun i => ⟨i, ⟨0, gadgetSize_pos hp i⟩⟩, fun _ _ h => congrArg Sigma.fst h⟩
  have hcard : 3 * p = T.card * 3 := by
    simpa [hcover, hX, htriple] using Finset.card_biUnion hdisj
  have hpack : IsTwoPacking (sourceGraph C) ((∅ : Finset X).disjSum (T.map rep)) := by
    intro v hv w hw hne
    cases v with
    | inl x => simp at hv
    | inr g =>
      cases w with
      | inl x => simp at hw
      | inr g' =>
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (Finset.inr_mem_disjSum.mp hv)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.inr_mem_disjSum.mp hw)
        have hij : i ≠ j := fun he => hne (congrArg (Sum.inr ∘ rep) he)
        apply (neighborhoods_gadget_disjoint C (fun he => hne (congrArg Sum.inr he))).mpr
        exact hdisj hi hj hij
  have hle := packingWeight_le_value hpack
  rw [weight_gadgets C htriple, Finset.card_map] at hle
  omega

private theorem exactCover_of_four_mul (C : Fin (3 * p) → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3)
    (hocc : ∀ x, (incident C x).card = 3) :
    4 * p ≤ packingValue (sourceGraph C) → HasExactCover C := by
  classical
  intro hval
  obtain ⟨S, hS, hmax⟩ := exists_maximizing_packing (sourceGraph C)
  have hweight : 4 * p ≤ packingWeight (sourceGraph C) S := hmax ▸ hval
  have hleft : S.toLeft = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hs := singleton_of_element_mem C htriple hS (Finset.mem_toLeft.mp hx)
    rw [hs, packingWeight, Finset.sum_singleton] at hweight
    exact (element_neighborhood_lt C hp hX hocc x).not_ge hweight
  have hsource : S = (∅ : Finset X).disjSum S.toRight := by
    rw [← hleft, Finset.toLeft_disjSum_toRight]
  have hright : p ≤ S.toRight.card := by
    rw [hsource, weight_gadgets C htriple] at hweight
    omega
  have hdisj : (↑S.toRight : Set (Gadget p)).PairwiseDisjoint (fun g => C g.1) := by
    intro g hg g' hg' hne
    have hne' : (Sum.inr g : Vertex p X) ≠ .inr g' := fun he => hne (Sum.inr.inj he)
    exact (neighborhoods_gadget_disjoint C hne).mp
      (hS (Finset.mem_toRight.mp hg) (Finset.mem_toRight.mp hg') hne')
  have hunionCard : (S.toRight.biUnion fun g => C g.1).card = S.toRight.card * 3 := by
    simpa [htriple] using Finset.card_biUnion hdisj
  have hcover : (S.toRight.biUnion fun g => C g.1) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hunionCard, Finset.card_univ, hX]
    omega
  refine ⟨S.toRight.image Sigma.fst, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hj
    exact hdisj hg hg' (fun he => hij (congrArg Sigma.fst he))
  · rw [Finset.image_biUnion]
    exact hcover

theorem exactCover_iff_four_mul_le (C : Fin (3 * p) → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3)
    (hocc : ∀ x, (incident C x).card = 3) :
    HasExactCover C ↔ 4 * p ≤ packingValue (sourceGraph C) :=
  ⟨four_mul_of_exactCover C hp hX htriple, exactCover_of_four_mul C hp hX htriple hocc⟩

theorem exactCover_iff_threshold (C : Fin (3 * p) → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3)
    (hocc : ∀ x, (incident C x).card = 3) :
    HasExactCover C ↔
      4 * Real.sqrt (Fintype.card (Vertex p X) : ℝ) ≤
        (packingValue (sourceGraph C) : ℝ) := by
  rw [sourceGraph_order hp hX]
  push_cast
  rw [Real.sqrt_sq (Nat.cast_nonneg p)]
  exact (exactCover_iff_four_mul_le C hp hX htriple hocc).trans (by exact_mod_cast Iff.rfl)

omit [DecidableEq X] in
/-- The threshold in the integer API of the graph objective. -/
theorem sourceCutoff_eq_four_mul (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) :
    sourceCutoff (Fintype.card (Vertex p X)) = 4 * p := by
  rw [sourceCutoff, sourceGraph_order hp hX, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
  have hcast : (4 : ℝ) * (p : ℝ) = ((4 * p : ℕ) : ℝ) := by norm_cast
  rw [hcast, Nat.ceil_natCast]

/-- Count incidences by triples and by elements to recover the number of input triples. -/
theorem card_triples_eq_card_universe {ι : Type*} [Fintype ι] (C : ι → Finset X)
    (htriple : ∀ i, (C i).card = 3) (hocc : ∀ x, (incident C x).card = 3) :
    Fintype.card ι = Fintype.card X := by
  have hrow (A : Finset X) : (∑ x : X, if x ∈ A then 1 else 0) = A.card :=
    (Finset.card_eq_sum_ite (Finset.subset_univ A)).symm
  have hcount : Fintype.card ι * 3 = Fintype.card X * 3 := by
    calc
      Fintype.card ι * 3 = ∑ i, (C i).card := by simp [htriple]
      _ = ∑ i, ∑ x : X, if x ∈ C i then 1 else 0 := by simp [hrow]
      _ = ∑ x : X, ∑ i, if x ∈ C i then 1 else 0 := Finset.sum_comm
      _ = ∑ x : X, (incident C x).card := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_boole (R := ℕ) (fun i => x ∈ C i) Finset.univ
      _ = Fintype.card X * 3 := by simp [hocc]
  omega

private theorem hasExactCover_map {ι κ : Type*} (C : ι → Finset X) (e : κ ≃ ι) :
    HasExactCover (C ∘ e) → HasExactCover C := by
  rintro ⟨T, hdisj, hcover⟩
  refine ⟨T.map e.toEmbedding, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
    exact hdisj ha hb (fun he => hij (congrArg e.toEmbedding he))
  · rw [← hcover]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨e i, ⟨i, hi, rfl⟩, hx⟩

theorem hasExactCover_reindex {ι κ : Type*} (C : ι → Finset X) (e : κ ≃ ι) :
    HasExactCover (C ∘ e) ↔ HasExactCover C := by
  refine ⟨hasExactCover_map C e, ?_⟩
  intro h
  apply hasExactCover_map (C ∘ e) e.symm
  simpa [Function.comp_assoc] using h

/-- For the paper's RX3C assumptions, an indexing exists and every such indexing
gives the stated graph and decision equivalence. -/
theorem rx3c_reduction {ι : Type*} [Fintype ι] (C : ι → Finset X)
    (hp : 8 ≤ p) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3)
    (hocc : ∀ x, (incident C x).card = 3) :
    Nonempty (Fin (3 * p) ≃ ι) ∧
    ∀ e : Fin (3 * p) ≃ ι,
      IsSplitGraph (sourceGraph (C ∘ e)) ∧
      Fintype.card (Vertex p X) = p ^ 2 ∧
      (HasExactCover C ↔
        4 * Real.sqrt (Fintype.card (Vertex p X) : ℝ) ≤
          (packingValue (sourceGraph (C ∘ e)) : ℝ)) := by
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩, ?_⟩
  · rw [Fintype.card_fin, card_triples_eq_card_universe C htriple hocc, hX]
  · intro e
    refine ⟨sourceGraph_isSplit _, sourceGraph_order hp hX,
      (hasExactCover_reindex C e).symm.trans (exactCover_iff_threshold (C ∘ e) hp hX
        (fun i => htriple (e i)) ?_)⟩
    intro x
    have h := Finset.card_equiv (s := incident (C ∘ e) x) (t := incident C x) e
      (by intro i; simp [incident])
    exact h.trans (hocc x)

/-- Test each element for exactly one occurrence in the selected subfamily. -/
def checkCover {ι : Type*} (C : ι → Finset X) (T : Finset ι) : Bool :=
  decide (∀ x : X, (T.filter fun i => x ∈ C i).card = 1)

theorem checkCover_eq_true {ι : Type*} (C : ι → Finset X) (T : Finset ι) :
    checkCover C T = true ↔ IsExactCover C T := by
  simp only [checkCover, decide_eq_true_eq, Finset.card_eq_one_iff_existsUnique,
    Finset.mem_filter, IsExactCover]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨k, _, hk⟩ := h x
      exact hij ((hk i ⟨hi, hxi⟩).trans (hk j ⟨hj, hxj⟩).symm)
    · apply Finset.eq_univ_of_forall
      intro x
      obtain ⟨i, hi, _⟩ := h x
      exact Finset.mem_biUnion.mpr ⟨i, hi⟩
  · rintro ⟨hdisj, hcover⟩ x
    have hx : x ∈ T.biUnion C := by rw [hcover]; exact Finset.mem_univ x
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    refine ⟨i, ⟨hi, hxi⟩, ?_⟩
    rintro j ⟨hj, hxj⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hj hi hne) hxj hxi

/-- The exhaustive search used for the bounded initial RX3C instances. -/
def exhaustiveCheck {ι : Type*} [Fintype ι] (C : ι → Finset X) : Bool :=
  decide (0 < ((Finset.univ : Finset ι).powerset.filter fun T => checkCover C T = true).card)

theorem exhaustiveCheck_eq_true {ι : Type*} [Fintype ι] (C : ι → Finset X) :
    exhaustiveCheck C = true ↔ HasExactCover C := by
  simp [exhaustiveCheck, Finset.card_pos, Finset.Nonempty, checkCover_eq_true, HasExactCover]

theorem rx3c_small_instances {ι : Type*} [Fintype ι] (C : ι → Finset X)
    (hp : p ≤ 7) (hX : Fintype.card X = 3 * p) (htriple : ∀ i, (C i).card = 3)
    (hocc : ∀ x, (incident C x).card = 3) :
    (Finset.univ : Finset ι).powerset.card ≤ 2 ^ 21 ∧
      (exhaustiveCheck C = true ↔ HasExactCover C) := by
  refine ⟨?_, exhaustiveCheck_eq_true C⟩
  rw [Finset.card_powerset, Finset.card_univ, card_triples_eq_card_universe C htriple hocc, hX]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#check sourceGraph
#check sourceGraph_isSplit
#check sourceGraph_order
#check exactCover_iff_four_mul_le
#check exactCover_iff_threshold
#check sourceCutoff_eq_four_mul
#check card_triples_eq_card_universe
#check rx3c_reduction
#check rx3c_small_instances

#print axioms sourceGraph
#print axioms sourceGraph_isSplit
#print axioms sourceGraph_order
#print axioms four_mul_of_exactCover
#print axioms exactCover_of_four_mul
#print axioms exactCover_iff_four_mul_le
#print axioms exactCover_iff_threshold
#print axioms sourceCutoff_eq_four_mul
#print axioms card_triples_eq_card_universe
#print axioms rx3c_reduction
#print axioms rx3c_small_instances

end Foucaud45946
