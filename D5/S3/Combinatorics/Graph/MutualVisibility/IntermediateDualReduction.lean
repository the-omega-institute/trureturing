/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Normalized three-literal CNF reduces to intermediate-fault dual visibility. -/

module

public import D5.S0.Computability.BinaryMachine.UnaryWords
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The complement construction for intermediate-fault dual visibility. -/

@[expose] public section

set_option autoImplicit false

open Finset

namespace D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction

section ShortestPaths

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Common neighbors available as internal vertices of length-two paths. -/
def commonOutside (X : Finset V) (a b : V) : Finset V :=
  (G.neighborFinset a ∩ G.neighborFinset b) \ X

private theorem mem_commonOutside {X : Finset V} {a b w : V} :
    w ∈ commonOutside G X a b ↔ G.Adj a w ∧ G.Adj w b ∧ w ∉ X := by
  simp [commonOutside, G.adj_comm (u := b) (v := w), and_assoc]

private def CommonClear (X : Finset V) (k : ℕ) (a b : V) : Prop :=
  k + 1 ≤ (commonOutside G X a b).card

/-- There are at least `k + 1` original geodesics, pairwise disjoint internally
and with no internal vertex in the selection. -/
def ShortestClear (X : Finset V) (k : ℕ) (a b : V) : Prop :=
  ∃ p : Fin (k + 1) → G.Path a b,
    (∀ i, (p i).val.length = G.dist a b) ∧
    (∀ i z, z ∈ (p i).val.support → z ∈ X → z = a ∨ z = b) ∧
    (∀ i j, i ≠ j → ∀ z, z ∈ (p i).val.support → z ∈ (p j).val.support → z = a ∨ z = b)

private theorem shortest_clear_iff (X : Finset V) (k : ℕ)
    {a b : V} (hd : G.dist a b = 2) :
    ShortestClear G X k a b ↔ CommonClear G X k a b := by
  classical
  constructor
  · rintro ⟨p, hp, hX, hdis⟩
    let w (i : Fin (k + 1)) := (p i).val.getVert 1
    have hlength (i) : (p i).val.length = 2 := (hp i).trans hd
    have haw (i) : G.Adj a (w i) := by
      simpa [w] using (p i).val.adj_getVert_succ (i := 0) (by rw [hlength]; decide)
    have hwb (i) : G.Adj (w i) b := by
      have hend : (p i).val.getVert 2 = b := by
        rw [← hlength i, SimpleGraph.Walk.getVert_length]
      simpa [w, hend] using
        (p i).val.adj_getVert_succ (i := 1) (by rw [hlength]; decide)
    have hwa (i) : w i ≠ a := (haw i).ne.symm
    have hwb' (i) : w i ≠ b := (hwb i).ne
    have hmem (i) : w i ∈ (p i).val.support := (p i).val.getVert_mem_support 1
    have hY (i) : w i ∈ commonOutside G X a b := by
      apply (mem_commonOutside G).mpr ⟨haw i, hwb i, ?_⟩
      intro h
      exact (hX i _ (hmem i) h).elim (hwa i) (hwb' i)
    let f (i : Fin (k+1)) : ↥(commonOutside G X a b) := ⟨w i, hY i⟩
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hw : w i = w j := congrArg Subtype.val hij
      have he := hdis i j hne (w i) (hmem i) (hw ▸ hmem j)
      exact he.elim (hwa i) (hwb' i)
    have hcard := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_fin, Fintype.card_coe, CommonClear] using hcard
  · intro hc
    obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hc
    let e : ↥Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYc])
    let w (i : Fin (k+1)) : V := (e.symm i).val
    have hwIn (i) : w i ∈ commonOutside G X a b := hY (e.symm i).property
    have hw (i) := (mem_commonOutside G).mp (hwIn i)
    let walk (i) : G.Walk a b := .cons (hw i).1 (.cons (hw i).2.1 .nil)
    have hlength (i) : (walk i).length = G.dist a b := hd.symm
    let p (i) : G.Path a b := ⟨walk i, (walk i).isPath_of_length_eq_dist (hlength i)⟩
    have hsup (i) : (p i).val.support = [a, w i, b] := rfl
    refine ⟨p, hlength, ?_, ?_⟩
    · intro i z hz hzX
      rw [hsup] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact ((hw i).2.2 hzX).elim
      · exact Or.inr rfl
    · intro i j hne z hi hj
      by_contra! hh
      have zi : z = w i := by simpa [hsup, hh.1, hh.2] using hi
      have zj : z = w j := by simpa [hsup, hh.1, hh.2] using hj
      exact hne (e.symm.injective (Subtype.ext (zi.symm.trans zj)))


private theorem complement_count (X : Finset V) {a b : V} (hab : G.Adj a b) :
    (commonOutside Gᶜ X a b).card =
      Fintype.card V - (G.neighborFinset a ∪ G.neighborFinset b ∪ X).card := by
  rw [← Finset.card_compl]
  congr 1
  ext w
  by_cases hwa : w = a
  · subst w
    simp [commonOutside, hab.symm]
  by_cases hwb : w = b
  · subst w
    simp [commonOutside, hab]
  simp [commonOutside, Ne.symm hwa, Ne.symm hwb, and_assoc]

/-- Cicerone's dual condition for distinct nonadjacent pairs in the same
membership class of the selection. -/
def DualShortest (X : Finset V) (k : ℕ) : Prop :=
  ∀ a b, a ≠ b → ¬ G.Adj a b → (a ∈ X ↔ b ∈ X) → ShortestClear G X k a b

private theorem dual_complement_iff (X : Finset V) {D : ℕ}
    (hD : D < Fintype.card V)
    (hdiam : ∀ ⦃a b⦄, G.Adj a b → Gᶜ.dist a b = 2) :
    DualShortest Gᶜ X (Fintype.card V - D - 1) ↔
      ∀ a b, G.Adj a b → (a ∈ X ↔ b ∈ X) →
        (G.neighborFinset a ∪ G.neighborFinset b ∪ X).card ≤ D := by
  constructor
  · intro h a b hab hm
    have hc := h a b hab.ne (by simp [hab]) hm
    have hp := (shortest_clear_iff Gᶜ X _ (hdiam hab)).mp hc
    rw [CommonClear, complement_count G X hab] at hp
    omega
  · intro h a b hne hna hm
    have hab : G.Adj a b := by simpa [hne] using hna
    have hp := h a b hab hm
    apply (shortest_clear_iff Gᶜ X _ (hdiam hab)).mpr
    rw [CommonClear, complement_count G X hab]
    omega

private theorem exists_same_class (P : Fin 3 → Prop) : ∃ i j, i ≠ j ∧ (P i ↔ P j) := by
  classical
  obtain ⟨i, j, hij, hval⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i => decide (P i)) (by simp)
  exact ⟨i, j, hij, decide_eq_decide.mp hval⟩

/-- Complementary pairs and clause triangles force a satisfying assignment. -/
private theorem assignment_of_dual {n m D : ℕ} (X : Finset V)
    (literal : Fin n → Bool → V) (triangle : Fin m → Fin 3 → V)
    (satisfies : (Fin n → Bool) → Fin m → Prop)
    (hvariable : ∀ i, G.Adj (literal i true) (literal i false) ∧
        D < (G.neighborFinset (literal i true) ∪ G.neighborFinset (literal i false)).card)
    (hclause : ∀ σ c, ¬ satisfies σ c → ∀ i j, i ≠ j →
        G.Adj (triangle c i) (triangle c j) ∧
        D < (G.neighborFinset (triangle c i) ∪ G.neighborFinset (triangle c j) ∪
          Finset.univ.image (fun v => literal v (σ v))).card)
    (hX : ∀ a b, G.Adj a b → (a ∈ X ↔ b ∈ X) →
      (G.neighborFinset a ∪ G.neighborFinset b ∪ X).card ≤ D) :
    ∃ σ, ∀ c, satisfies σ c := by
  let σ (i : Fin n) := decide (literal i true ∈ X)
  have hLit (i : Fin n) : literal i (σ i) ∈ X := by
    obtain ⟨ha, hc⟩ := hvariable i
    have hn : ¬ (literal i true ∈ X ↔ literal i false ∈ X) := by
      intro hh
      have hcard := hX _ _ ha hh
      have hle := Finset.card_le_card (Finset.subset_union_left (s₂ := X) (s₁ :=
        G.neighborFinset (literal i true) ∪ G.neighborFinset (literal i false)))
      omega
    by_cases ht : literal i true ∈ X
    · simp [σ, ht]
    · have hf : literal i false ∈ X := by
        by_contra! h
        exact hn (by simp [ht, h])
      simp [σ, ht, hf]
  have hSel : Finset.univ.image (fun i => literal i (σ i)) ⊆ X := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hLit i
  refine ⟨σ, fun c => ?_⟩
  by_contra hbad
  obtain ⟨i, j, hij, hsame⟩ := exists_same_class (fun i => triangle c i ∈ X)
  obtain ⟨ha, hc⟩ := hclause σ c hbad i j hij
  have hcard := hX _ _ ha hsame
  have hsub : G.neighborFinset (triangle c i) ∪ G.neighborFinset (triangle c j) ∪
      Finset.univ.image (fun v => literal v (σ v)) ⊆
      G.neighborFinset (triangle c i) ∪ G.neighborFinset (triangle c j) ∪ X := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (hSel h)
  have hle := Finset.card_le_card hsub
  omega

omit [Fintype V] in
private theorem clause_edge_iff (A X : Finset V) (D : ℕ)
    (hA : A.card + X.card = D + 1) :
    (A ∪ X).card ≤ D ↔ (A ∩ X).Nonempty := by
  have h := Finset.card_union_add_card_inter A X
  rw [← Finset.card_pos]
  omega

end ShortestPaths

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Lit n

variable {n m : ℕ}

def Normalized (F : Formula n m) : Prop :=
  ∀ c, Function.Injective (fun i => (F c i).1)

def Satisfies (F : Formula n m) (s : Fin n → Bool) (c : Fin m) : Prop :=
  ∃ j, s (F c j).1 = (F c j).2

private def flip (l : Lit n) : Lit n := (l.1, !l.2)

@[simp] private theorem flip_flip (l : Lit n) : flip (flip l) = l := by
  rcases l with ⟨i, b⟩
  cases b <;> rfl

@[simp] private theorem flip_ne (l : Lit n) : flip l ≠ l := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [flip]

def u (n : ℕ) : ℕ := n + 10

def d (n m : ℕ) : ℕ := m * (n + 13) + n + 20

def D (n m : ℕ) : ℕ := 2 * d n m - 1

def p (n m : ℕ) : ℕ := d n m - n - 8

private def slot (F : Formula n m) (c : Fin m) (l : Lit n) : Prop := ∃ j, F c j = l

private instance (F : Formula n m) (c : Fin m) (l : Lit n) : Decidable (slot F c l) :=
  inferInstanceAs (Decidable (∃ j, F c j = l))

private def occurrences (F : Formula n m) (l : Lit n) : Finset (Fin m) :=
  univ.filter fun c => slot F c l

@[no_expose] def pad (F : Formula n m) (l : Lit n) : ℕ :=
  d n m - (1 + (occurrences F l).card * (u n + 3))

inductive Vertex (F : Formula n m)
  | literal (l : Lit n)
  | triangle (c : Fin m) (j : Fin 3)
  | helper (c : Fin m) (j : Fin (u n))
  | triangleLeaf (c : Fin m) (j : Fin 3) (t : Fin (p n m))
  | literalLeaf (owner : (l : Lit n) × Fin (pad F l))
  | isolated (i : Fin (D n m + 2))
  deriving DecidableEq, Fintype

variable (F : Formula n m)

private def adj : Vertex F → Vertex F → Prop
  | .literal a, .literal b => flip a = b
  | .triangle c i, .triangle e j => c = e ∧ i ≠ j
  | .triangle c _, .literal l | .literal l, .triangle c _ => slot F c l
  | .helper c _, .literal l | .literal l, .helper c _ => slot F c l
  | .triangle c _, .helper e _ | .helper e _, .triangle c _ => c = e
  | .triangle c i, .triangleLeaf e j _
  | .triangleLeaf e j _, .triangle c i => c = e ∧ i = j
  | .literal l, .literalLeaf owner | .literalLeaf owner, .literal l => l = owner.1
  | _, _ => False

@[no_expose] def H : SimpleGraph (Vertex F) where
  Adj := adj F
  symm := by
    constructor
    intro a b h
    cases a <;> cases b <;> simp only [adj] at h ⊢
    all_goals try assumption
    · rw [← h, flip_flip]
    · exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    constructor
    intro a h
    cases a <;> simp_all [adj]

@[no_expose] instance : DecidableRel (H F).Adj := by
  intro a b
  change Decidable (adj F a b)
  cases a <;> cases b <;> simp only [adj] <;> infer_instance

abbrev G : SimpleGraph (Vertex F) := (H F)ᶜ

abbrev N := Fintype.card (Vertex F)

def k := N F - D n m - 1

private theorem pad_bound (l : Lit n) : n + 19 ≤ pad F l := by
  have hc : (occurrences F l).card ≤ m := by
    simpa [occurrences] using card_filter_le (univ : Finset (Fin m)) (fun c => slot F c l)
  have hm := Nat.mul_le_mul_right (n + 13) hc
  have he : u n + 3 = n + 13 := rfl
  rw [pad, d, he]
  omega

private theorem triangle_degree_arithmetic : p n m + u n + 5 = d n m + 7 := by
  unfold p u d
  omega

private def isolatedZero : Vertex F :=
  .isolated ⟨0, by omega⟩

private theorem isolatedZero_universal (a : Vertex F) (ha : a ≠ isolatedZero F) :
    (G F).Adj a (isolatedZero F) := by
  have h : ¬ (H F).Adj a (isolatedZero F) := by cases a <;> simp [isolatedZero, H, adj]
  exact ⟨ha, h⟩

private theorem edist_two {a b : Vertex F} (h : (H F).Adj a b) : (G F).edist a b = 2 := by
  have haz : a ≠ isolatedZero F := by
    rintro rfl
    cases b <;> simp [isolatedZero, H, adj] at h
  have hbz : b ≠ isolatedZero F := by
    rintro rfl
    cases a <;> simp [isolatedZero, H, adj] at h
  exact (G F).edist_eq_two_iff.mpr
    ⟨h.ne, by simp [h], ⟨isolatedZero F, (G F).mem_commonNeighbors.mpr
      ⟨isolatedZero_universal F a haz, isolatedZero_universal F b hbz⟩⟩⟩

private theorem dist_two {a b : Vertex F} (h : (H F).Adj a b) : (G F).dist a b = 2 := by
  simp [SimpleGraph.dist, edist_two F h]

private def triangles (c : Fin m) (s : Finset (Fin 3)) : Finset (Vertex F) :=
  s.image (Vertex.triangle c)

private def helpers (c : Finset (Fin m)) : Finset (Vertex F) :=
  (c ×ˢ (univ : Finset (Fin (u n)))).image (fun q => Vertex.helper q.1 q.2)

private def triangleLeaves (c : Fin m) (s : Finset (Fin 3)) : Finset (Vertex F) :=
  (s ×ˢ (univ : Finset (Fin (p n m)))).image (fun q => Vertex.triangleLeaf c q.1 q.2)

private def clauseLiterals (c : Fin m) : Finset (Vertex F) :=
  univ.image (fun j => Vertex.literal (F c j))

private def incidentTriangles (s : Finset (Fin m)) : Finset (Vertex F) :=
  (s ×ˢ (univ : Finset (Fin 3))).image (fun q => Vertex.triangle q.1 q.2)

private def literalLeaves (l : Lit n) : Finset (Vertex F) :=
  (univ : Finset (Fin (pad F l))).image (fun t => Vertex.literalLeaf ⟨l, t⟩)

private theorem card_triangles (c : Fin m) (s : Finset (Fin 3)) :
    (triangles F c s).card = s.card := by
  apply card_image_of_injective
  intro a b h
  simpa using h

private theorem card_helpers (s : Finset (Fin m)) :
    (helpers F s).card = s.card * u n := by
  rw [helpers, card_image_of_injective, card_product]
  · simp
  · rintro ⟨a, b⟩ ⟨c, e⟩ h
    simpa using h

private theorem card_triangleLeaves (c : Fin m) (s : Finset (Fin 3)) :
    (triangleLeaves F c s).card = s.card * p n m := by
  rw [triangleLeaves, card_image_of_injective, card_product]
  · simp
  · rintro ⟨a, b⟩ ⟨c', e⟩ h
    simpa using h

private theorem card_clauseLiterals (hF : Normalized F) (c : Fin m) :
    (clauseLiterals F c).card = 3 := by
  rw [clauseLiterals, card_image_of_injective]
  · simp
  · intro a b h
    exact hF c (congrArg Prod.fst (Vertex.literal.inj h))

private theorem card_incidentTriangles (s : Finset (Fin m)) :
    (incidentTriangles F s).card = s.card * 3 := by
  rw [incidentTriangles, card_image_of_injective, card_product]
  · simp
  · rintro ⟨a, b⟩ ⟨c, e⟩ h
    simpa using h

private theorem card_literalLeaves (l : Lit n) :
    (literalLeaves F l).card = pad F l := by
  rw [literalLeaves, card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

private theorem triangle_neighbors (c : Fin m) (i : Fin 3) :
    (H F).neighborFinset (.triangle c i) =
      triangles F c (univ.erase i) ∪ clauseLiterals F c ∪
      helpers F {c} ∪ triangleLeaves F c {i} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v <;> simp [H, adj, triangles, clauseLiterals, helpers, triangleLeaves,
    Finset.mem_image, slot, and_comm, eq_comm]

private theorem literal_neighbors (l : Lit n) :
    (H F).neighborFinset (.literal l) =
      {Vertex.literal (flip l)} ∪ incidentTriangles F (occurrences F l) ∪
      helpers F (occurrences F l) ∪ literalLeaves F l := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v
  case literalLeaf owner =>
    rcases owner with ⟨owner, t⟩
    simp only [H, adj, literalLeaves, incidentTriangles, helpers, mem_union, mem_singleton,
      reduceCtorEq, false_or, mem_image, mem_univ, true_and, and_false, exists_false]
    constructor
    · rintro rfl
      exact ⟨t, rfl⟩
    · rintro ⟨_, h⟩
      exact congrArg Sigma.fst (Vertex.literalLeaf.inj h)
  all_goals simp [H, adj, incidentTriangles, helpers, literalLeaves, occurrences, eq_comm]

private theorem clause_edge_neighbors (c : Fin m) {i j : Fin 3} (hij : i ≠ j) :
    (H F).neighborFinset (.triangle c i) ∪ (H F).neighborFinset (.triangle c j) =
      triangles F c univ ∪ clauseLiterals F c ∪ helpers F {c} ∪ triangleLeaves F c {i, j} := by
  ext v
  cases v <;> simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset] <;>
    simp [H, adj, triangles, clauseLiterals, helpers, triangleLeaves,
      Finset.mem_image, slot, and_comm, eq_comm] <;> grind

private theorem card_triangle_blocks (hF : Normalized F) (c : Fin m)
    (s t : Finset (Fin 3)) :
    (triangles F c s ∪ clauseLiterals F c ∪ helpers F {c} ∪
      triangleLeaves F c t).card = s.card + 3 + u n + t.card * p n m := by
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_triangles, card_clauseLiterals F hF, card_helpers, card_triangleLeaves]
  · simp
  all_goals
    rw [Finset.disjoint_left]
    intro x
    cases x <;> simp [triangles, clauseLiterals, helpers, triangleLeaves]

private theorem card_literal_blocks (l : Lit n) :
    ({Vertex.literal (flip l)} ∪ incidentTriangles F (occurrences F l) ∪
      helpers F (occurrences F l) ∪ literalLeaves F l).card =
      1 + (occurrences F l).card * (u n + 3) + pad F l := by
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_incidentTriangles, card_helpers, card_literalLeaves, Finset.card_singleton, Nat.mul_add]
  · omega
  all_goals
    rw [Finset.disjoint_left]
    intro x
    cases x <;> simp [incidentTriangles, helpers, literalLeaves]

private theorem triangle_degree (hF : Normalized F) (c : Fin m) (i : Fin 3) :
    ((H F).neighborFinset (.triangle c i)).card = d n m + 7 := by
  rw [triangle_neighbors, card_triangle_blocks F hF]
  have h := triangle_degree_arithmetic (n := n) (m := m)
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  omega

private theorem literal_degree (l : Lit n) :
    ((H F).neighborFinset (.literal l)).card = d n m := by
  rw [literal_neighbors, card_literal_blocks]
  have h := pad_bound F l
  unfold pad at h ⊢
  omega

private theorem clause_edge_count (hF : Normalized F) (c : Fin m) {i j : Fin 3} (hij : i ≠ j) :
    ((H F).neighborFinset (.triangle c i) ∪ (H F).neighborFinset (.triangle c j)).card =
      D n m - n + 1 := by
  rw [clause_edge_neighbors F c hij, card_triangle_blocks F hF]
  have hnot : i ∉ ({j} : Finset (Fin 3)) := mt mem_singleton.mp hij
  rw [card_insert_of_notMem hnot, card_singleton, card_univ, Fintype.card_fin]
  unfold D p u d
  omega

private theorem opposite_not_same_clause (hF : Normalized F) (c : Fin m) (l : Lit n) :
    ¬ (slot F c l ∧ slot F c (flip l)) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hij : i = j := hF c (by change (F c i).1 = (F c j).1; rw [hi, hj]; rfl)
  exact flip_ne l (hj.symm.trans (hij ▸ hi))

private theorem literal_pair_disjoint (hF : Normalized F) (l : Lit n) :
    Disjoint ((H F).neighborFinset (.literal l)) ((H F).neighborFinset (.literal (flip l))) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  rw [SimpleGraph.mem_neighborFinset] at ha hb
  cases x <;> simp only [H, adj, flip_flip] at ha hb
  · exact flip_ne l (ha.trans hb.symm)
  · exact opposite_not_same_clause F hF _ l ⟨ha, hb⟩
  · exact opposite_not_same_clause F hF _ l ⟨ha, hb⟩
  · exact flip_ne l (hb.trans ha.symm)

private theorem literal_pair_count (hF : Normalized F) (l : Lit n) :
    ((H F).neighborFinset (.literal l) ∪ (H F).neighborFinset (.literal (flip l))).card =
      D n m + 1 := by
  rw [card_union_of_disjoint (literal_pair_disjoint F hF l), literal_degree, literal_degree]
  unfold D d
  omega

private abbrev U (a b : Vertex F) :=
  (H F).neighborFinset a ∪ (H F).neighborFinset b

private theorem helper_neighbors (c : Fin m) (i : Fin (u n)) :
    (H F).neighborFinset (.helper c i) = triangles F c univ ∪ clauseLiterals F c := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v <;> simp [H, adj, triangles, clauseLiterals, slot, eq_comm]

private theorem helper_degree (hF : Normalized F) (c : Fin m) (i : Fin (u n)) :
    ((H F).neighborFinset (.helper c i)).card = 6 := by
  rw [helper_neighbors, card_union_of_disjoint, card_triangles, card_clauseLiterals F hF]
  · simp
  rw [Finset.disjoint_left]
  intro x
  cases x <;> simp [triangles, clauseLiterals]

private theorem triangleLeaf_neighbors (c : Fin m) (i : Fin 3) (t : Fin (p n m)) :
    (H F).neighborFinset (.triangleLeaf c i t) = {Vertex.triangle c i} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v <;> simp [H, adj, eq_comm]

private theorem literalLeaf_neighbors (l : Lit n) (t : Fin (pad F l)) :
    (H F).neighborFinset (.literalLeaf ⟨l,t⟩) = {Vertex.literal l} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  cases v <;> simp [H, adj]

private theorem mixed_intersection (c : Fin m) (i : Fin 3) (l : Lit n) (hl : slot F c l) :
    u n ≤ ((H F).neighborFinset (.triangle c i) ∩ (H F).neighborFinset (.literal l)).card := by
  have h : helpers F {c} ⊆
      (H F).neighborFinset (.triangle c i) ∩ (H F).neighborFinset (.literal l) := by
    intro v hv
    obtain ⟨⟨e, j⟩, hm, rfl⟩ := Finset.mem_image.mp hv
    have he : e = c := by simpa using (Finset.mem_product.mp hm).1
    subst e
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨rfl, hl⟩
  simpa [card_helpers] using card_le_card h

private theorem mixed_union_bound (hF : Normalized F) (c : Fin m) (i : Fin 3)
    (l : Lit n) (hl : slot F c l) :
    (U F (.triangle c i) (.literal l)).card + n ≤ D n m - 2 := by
  have hc := card_union_add_card_inter ((H F).neighborFinset (.triangle c i))
    ((H F).neighborFinset (.literal l))
  rw [triangle_degree F hF, literal_degree] at hc
  have hi := mixed_intersection F c i l hl
  change (U F _ _).card + _ = _ at hc
  unfold D u at *
  omega

private inductive EdgeFamily : Vertex F → Vertex F → Prop
  | pair (l : Lit n) : EdgeFamily (.literal l) (.literal (flip l))
  | clause (c : Fin m) {i j : Fin 3} (hij : i ≠ j) : EdgeFamily (.triangle c i) (.triangle c j)
  | mixed (c : Fin m) (i : Fin 3) (l : Lit n) (hl : slot F c l) :
      EdgeFamily (.triangle c i) (.literal l)
  | triangleHelper (c : Fin m) (i : Fin 3) (j : Fin (u n)) :
      EdgeFamily (.triangle c i) (.helper c j)
  | literalHelper (c : Fin m) (j : Fin (u n)) (l : Lit n) (hl : slot F c l) :
      EdgeFamily (.literal l) (.helper c j)
  | triangleLeaf (c : Fin m) (i : Fin 3) (t : Fin (p n m)) :
      EdgeFamily (.triangle c i) (.triangleLeaf c i t)
  | literalLeaf (l : Lit n) (t : Fin (pad F l)) :
      EdgeFamily (.literal l) (.literalLeaf ⟨l, t⟩)

private theorem edge_family {a b : Vertex F} (hab : (H F).Adj a b) :
    EdgeFamily F a b ∨ EdgeFamily F b a := by
  cases a <;> cases b <;> simp only [H, adj] at hab
  · subst_vars
    exact Or.inl (.pair _)
  · exact Or.inr (.mixed _ _ _ hab)
  · exact Or.inl (.literalHelper _ _ _ hab)
  · rename_i l leaf
    rcases leaf with ⟨owner, t⟩
    change l = owner at hab
    subst l
    exact Or.inl (.literalLeaf _ _)
  · exact Or.inl (.mixed _ _ _ hab)
  · rcases hab with ⟨rfl, hij⟩
    exact Or.inl (.clause _ hij)
  · subst_vars
    exact Or.inl (.triangleHelper _ _ _)
  · rcases hab with ⟨rfl, rfl⟩
    exact Or.inl (.triangleLeaf _ _ _)
  · exact Or.inr (.literalHelper _ _ _ hab)
  · subst_vars
    exact Or.inr (.triangleHelper _ _ _)
  · rcases hab with ⟨rfl, rfl⟩
    exact Or.inr (.triangleLeaf _ _ _)
  · rename_i leaf l
    rcases leaf with ⟨owner, t⟩
    change l = owner at hab
    subst l
    exact Or.inr (.literalLeaf _ _)

private theorem card_union_add_le {a b : Vertex F} (ha : ((H F).neighborFinset a).card ≤ d n m + 7)
    (hb : ((H F).neighborFinset b).card ≤ 6) :
    (U F a b).card + n ≤ D n m := by
  have h := card_union_le ((H F).neighborFinset a) ((H F).neighborFinset b)
  change (U F a b).card ≤ _ at h
  unfold D d at *
  omega

private theorem family_high_degree (hF : Normalized F) {a b : Vertex F}
    (h : EdgeFamily F a b) : d n m ≤ ((H F).neighborFinset a).card := by
  cases h <;> simp only [literal_degree, triangle_degree F hF] <;> omega

private theorem family_adj {a b : Vertex F} (h : EdgeFamily F a b) : (H F).Adj a b := by
  cases h <;> simp_all [H, adj]

private theorem union_lower (hF : Normalized F) {a b : Vertex F} (hab : (H F).Adj a b) :
    d n m + 1 ≤ (U F a b).card := by
  suffices h : ∀ {x y : Vertex F}, EdgeFamily F x y → d n m + 1 ≤ (U F x y).card by
    exact (edge_family F hab).elim h (fun h' => by simpa [Finset.union_comm] using h h')
  intro x y h
  have ha := family_adj F h
  have hs : insert x ((H F).neighborFinset x) ⊆ U F x y := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact mem_union_right _ (((H F).mem_neighborFinset _ _).mpr ha.symm)
    · exact mem_union_left _ hv
  have hcard := card_le_card hs
  rw [card_insert_of_notMem (by simp : x ∉ (H F).neighborFinset x)] at hcard
  have hdeg := family_high_degree F hF h
  omega

private theorem union_upper (hF : Normalized F) {a b : Vertex F} (hab : (H F).Adj a b) :
    (U F a b).card ≤ D n m + 1 := by
  suffices h : ∀ {x y : Vertex F}, EdgeFamily F x y → (U F x y).card ≤ D n m + 1 by
    exact (edge_family F hab).elim h (fun h' => by simpa [Finset.union_comm] using h h')
  intro x y h
  cases h with
  | pair l => rw [literal_pair_count F hF]
  | clause c hij =>
    rw [clause_edge_count F hF c hij]
    omega
  | mixed c i l hl => have h := mixed_union_bound F hF c i l hl; omega
  | triangleHelper c i j =>
    have h := card_union_add_le F (a := .triangle c i) (b := .helper c j)
      (by rw [triangle_degree F hF]) (by rw [helper_degree F hF])
    omega
  | literalHelper c j l hl =>
    have h := card_union_add_le F (a := .literal l) (b := .helper c j)
      (by rw [literal_degree]; omega) (by rw [helper_degree F hF])
    omega
  | triangleLeaf c i t =>
    have h := card_union_add_le F (a := .triangle c i) (b := .triangleLeaf c i t)
      (by rw [triangle_degree F hF]) (by simp [triangleLeaf_neighbors])
    omega
  | literalLeaf l t =>
    have h := card_union_add_le F (a := .literal l) (b := .literalLeaf ⟨l,t⟩)
      (by rw [literal_degree]; omega) (by simp [literalLeaf_neighbors])
    omega

private def selected (s : Fin n → Bool) : Finset (Vertex F) :=
  univ.image fun i => Vertex.literal (i, s i)

private theorem selected_card (s : Fin n → Bool) : (selected F s).card = n := by
  rw [selected, card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.fst (Vertex.literal.inj h)

@[simp] private theorem literal_mem_selected (s : Fin n → Bool) (l : Lit n) :
    Vertex.literal l ∈ selected F s ↔ s l.1 = l.2 := by
  rcases l with ⟨i, b⟩
  simp [selected, Prod.mk.injEq]

private theorem clause_meets_selected (s : Fin n → Bool) (c : Fin m) (i j : Fin 3) :
    (U F (.triangle c i) (.triangle c j) ∩ selected F s).Nonempty ↔ Satisfies F s c := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    have ha := (mem_inter.mp hx).1
    simp only [U, mem_union, SimpleGraph.mem_neighborFinset] at ha
    change slot F c (v, s v) ∨ slot F c (v, s v) at ha
    rw [or_self] at ha
    obtain ⟨t, ht⟩ := ha
    exact ⟨t, by rw [ht]⟩
  · rintro ⟨t, ht⟩
    refine ⟨Vertex.literal (F c t), mem_inter.mpr ⟨?_, (literal_mem_selected F s _).mpr ht⟩⟩
    exact mem_union_left _ (((H F).mem_neighborFinset _ _).mpr ⟨t, rfl⟩)

private theorem clause_selected_bound_iff (hF : Normalized F) (s : Fin n → Bool)
    (c : Fin m) {i j : Fin 3} (hij : i ≠ j) :
    (U F (.triangle c i) (.triangle c j) ∪ selected F s).card ≤ D n m ↔
      Satisfies F s c := by
  rw [← clause_meets_selected F s c i j]
  apply clause_edge_iff
  rw [clause_edge_count F hF c hij, selected_card]
  unfold D d
  omega

private theorem bound_of_add {a b : Vertex F} {s : Fin n → Bool}
    (h : (U F a b).card + n ≤ D n m) :
    (U F a b ∪ selected F s).card ≤ D n m := by
  have hu := card_union_le (U F a b) (selected F s)
  rw [selected_card] at hu
  omega

private theorem selected_edge_family (hF : Normalized F) (s : Fin n → Bool)
    (hs : ∀ c, Satisfies F s c) {a b : Vertex F} (h : EdgeFamily F a b)
    (he : a ∈ selected F s ↔ b ∈ selected F s) :
    (U F a b ∪ selected F s).card ≤ D n m := by
  cases h with
  | pair l =>
    rcases l with ⟨i, b⟩
    exfalso
    rw [literal_mem_selected, literal_mem_selected] at he
    cases b <;> cases h : s i <;> simp [flip, h] at he
  | clause c hij =>
    exact (clause_selected_bound_iff F hF s c hij).mpr (hs c)
  | mixed c i l hl =>
    apply bound_of_add F
    have h := mixed_union_bound F hF c i l hl
    omega
  | triangleHelper c i j =>
    apply bound_of_add F
    exact card_union_add_le F (by rw [triangle_degree F hF]) (by rw [helper_degree F hF])
  | literalHelper c j l hl =>
    apply bound_of_add F
    exact card_union_add_le F (by rw [literal_degree]; omega) (by rw [helper_degree F hF])
  | triangleLeaf c i t =>
    apply bound_of_add F
    exact card_union_add_le F (by rw [triangle_degree F hF]) (by simp [triangleLeaf_neighbors])
  | literalLeaf l t =>
    apply bound_of_add F
    exact card_union_add_le F (by rw [literal_degree]; omega) (by simp [literalLeaf_neighbors])

private theorem selected_edge_bound (hF : Normalized F) (s : Fin n → Bool)
    (hs : ∀ c, Satisfies F s c) {a b : Vertex F} (hab : (H F).Adj a b)
    (he : a ∈ selected F s ↔ b ∈ selected F s) :
    (U F a b ∪ selected F s).card ≤ D n m := by
  rcases edge_family F hab with h | h
  · exact selected_edge_family F hF s hs h he
  · simpa [Finset.union_comm (s₁ := (H F).neighborFinset b) (s₂ := (H F).neighborFinset a)]
      using selected_edge_family F hF s hs h he.symm

private theorem isolated_card_le : D n m + 2 ≤ N F := by
  have hc := Fintype.card_le_of_injective (Vertex.isolated (F := F)) (by
    intro a b h
    simpa using h)
  simpa using hc

private theorem dual_iff_edge_bounds (X : Finset (Vertex F)) :
    DualShortest (G F) X (k F) ↔
      ∀ a b, (H F).Adj a b → (a ∈ X ↔ b ∈ X) → (U F a b ∪ X).card ≤ D n m := by
  have hc := isolated_card_le F
  exact dual_complement_iff (H F) X (show D n m < N F by omega) (fun _ _ => dist_two F)

private theorem satisfiable_iff_dual (hF : Normalized F) :
    (∃ s : Fin n → Bool, ∀ c, Satisfies F s c) ↔
      ∃ X : Finset (Vertex F), DualShortest (G F) X (k F) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨selected F s, (dual_iff_edge_bounds F _).mpr fun _ _ hab he =>
      selected_edge_bound F hF s hs hab he⟩
  · rintro ⟨X, hX⟩
    apply assignment_of_dual (H F) X
      (fun i b => Vertex.literal (i, b)) Vertex.triangle (Satisfies F)
      (D := D n m) ?_ ?_ ((dual_iff_edge_bounds F X).mp hX)
    · intro i
      have h := literal_pair_count F hF (i, true)
      exact ⟨rfl, by change D n m < (U F (.literal (i,true)) (.literal (i,false))).card
                     change (U F (.literal (i,true)) (.literal (i,false))).card = D n m + 1 at h
                     omega⟩
    · intro s c hbad i j hij
      refine ⟨⟨rfl, hij⟩, ?_⟩
      exact Nat.lt_of_not_ge (fun h => hbad ((clause_selected_bound_iff F hF s c hij).mp h))

private theorem fault_positive : 1 ≤ k F := by
  have h := isolated_card_le F
  unfold k
  omega

private theorem diameter_two (hn : 0 < n) : (G F).ediam = 2 := by
  have hpair : (H F).Adj (.literal (⟨0, hn⟩, true)) (.literal (⟨0, hn⟩, false)) := rfl
  apply le_antisymm
  · apply SimpleGraph.ediam_le_of_edist_le
    intro a b
    by_cases hab : a = b
    · subst b
      simp
    by_cases hg : (G F).Adj a b
    · rw [((G F).edist_eq_one_iff_adj).mpr hg]
      decide
    have hh : (H F).Adj a b := by simpa [hab] using hg
    rw [edist_two F hh]
  · rw [← edist_two F hpair]
    exact SimpleGraph.edist_le_ediam

private theorem connected (hn : 0 < n) : (G F).Connected := by
  let : Nonempty (Vertex F) := ⟨isolatedZero F⟩
  apply SimpleGraph.connected_of_ediam_ne_top
  rw [diameter_two F hn]
  decide

private theorem literal_leaf_edge_count (l : Lit n) (t : Fin (pad F l)) :
    (U F (.literal l) (.literalLeaf ⟨l,t⟩)).card = d n m + 1 := by
  unfold U
  rw [literalLeaf_neighbors, Finset.union_comm, Finset.singleton_union,
    card_insert_of_notMem (by simp), literal_degree]

abbrev Codegree (a b : Vertex F) := (commonOutside (G F) ∅ a b).card

private theorem nonadj_iff {a b : Vertex F} : (a ≠ b ∧ ¬ (G F).Adj a b) ↔ (H F).Adj a b := by
  constructor
  · rintro ⟨hne, hna⟩
    simpa [hne] using hna
  · intro h
    exact ⟨h.ne, by simp [h]⟩

private theorem codegree_eq {a b : Vertex F} (h : (H F).Adj a b) :
    Codegree F a b = N F - (U F a b).card := by
  simpa using complement_count (H F) ∅ h

private theorem shortest_nonadj_iff (X : Finset (Vertex F)) (f : ℕ)
    {a b : Vertex F} (hne : a ≠ b) (hna : ¬ (G F).Adj a b) :
    ShortestClear (G F) X f a b ↔
      f + 1 ≤ (commonOutside (G F) X a b).card :=
  shortest_clear_iff (G F) X f (dist_two F (nonadj_iff F |>.mp ⟨hne, hna⟩))

/-- Bounds and attainment for the two extrema, over distinct nonadjacent pairs of G. -/
def CodegreeExtrema (lo hi : ℕ) : Prop :=
  (∀ a b, a ≠ b → ¬ (G F).Adj a b → lo ≤ Codegree F a b ∧ Codegree F a b ≤ hi) ∧
  (∃ a b, a ≠ b ∧ ¬ (G F).Adj a b ∧ Codegree F a b = lo) ∧
  (∃ a b, a ≠ b ∧ ¬ (G F).Adj a b ∧ Codegree F a b = hi)

def maxCodegree := N F - d n m - 1

private theorem codegree_extrema (hF : Normalized F) (hn : 0 < n) :
    CodegreeExtrema F (k F) (maxCodegree F) := by
  have hd := isolated_card_le F
  let l : Lit n := (⟨0, hn⟩, true)
  have hpair : (H F).Adj (.literal l) (.literal (flip l)) := rfl
  obtain ⟨hne, hna⟩ := (nonadj_iff F).mpr hpair
  have ht := pad_bound F l
  let t : Fin (pad F l) := ⟨0, by omega⟩
  have hleaf : (H F).Adj (.literal l) (.literalLeaf ⟨l,t⟩) := rfl
  obtain ⟨hnl, hnal⟩ := (nonadj_iff F).mpr hleaf
  refine ⟨?_, ⟨_, _, hne, hna, ?_⟩, ⟨_, _, hnl, hnal, ?_⟩⟩
  · intro a b ha hb
    have hab := (nonadj_iff F).mp ⟨ha, hb⟩
    have hl := union_lower F hF hab
    have hu := union_upper F hF hab
    rw [codegree_eq F hab]
    unfold k maxCodegree
    omega
  · rw [codegree_eq F hpair, literal_pair_count F hF]
    unfold k
    omega
  · rw [codegree_eq F hleaf, literal_leaf_edge_count]
    unfold maxCodegree
    omega

private theorem fault_lt_max : k F < maxCodegree F := by
  have h := isolated_card_le F
  unfold k maxCodegree D d at *
  omega

open scoped BigOperators

private theorem vertex_card :
    N F = 2 * n + 3 * m + m * u n + 3 * m * p n m +
      (∑ l : Lit n, pad F l) + (D n m + 2) := by
  change Fintype.card (Vertex F) = _
  rw [← Fintype.card_congr (Vertex.proxyTypeEquiv F)]
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod]
  ring

private theorem slot_count (hF : Normalized F) (c : Fin m) :
    ((univ : Finset (Lit n)).filter (slot F c)).card = 3 := by
  have h : univ.filter (slot F c) = univ.image (F c) := by
    ext l
    simp [slot]
  rw [h, card_image_of_injective]
  · simp
  · intro i j hij
    exact hF c (congrArg Prod.fst hij)

private theorem occurrence_sum (hF : Normalized F) :
    ∑ l : Lit n, (occurrences F l).card = 3 * m := by
  simp only [occurrences, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter, slot_count F hF]
  simp [Nat.mul_comm]

private theorem padding_sum (hF : Normalized F) :
    (∑ l : Lit n, pad F l) + 2 * n + 3 * m * (u n + 3) = 2 * n * d n m := by
  have he (l : Lit n) : pad F l + (1 + (occurrences F l).card * (u n + 3)) = d n m := by
    have h := pad_bound F l
    unfold pad at *
    omega
  have h := congrArg (fun f : Lit n → ℕ => ∑ l : Lit n, f l) (funext he)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, occurrence_sum F hF] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, sum_const,
    card_univ, smul_eq_mul, mul_one] at h
  calc
    _ = (∑ l : Lit n, pad F l) + n * 2 + m * 3 * (u n + 3) := by ring
    _ = n * 2 * d n m := by
      rw [← h]
      ring
    _ = _ := by ring

/-- Exact count written without natural-number subtraction. -/
private theorem vertex_card_exact (hF : Normalized F) :
    N F + 2 * m * u n + 6 * m = 2 * n * d n m + 3 * m * p n m + (D n m + 2) := by
  have h := padding_sum F hF
  rw [vertex_card F]
  calc
    _ = (∑ l : Lit n, pad F l) + 2 * n + 3 * m * (u n + 3) +
        (3 * m * p n m + (D n m + 2)) := by ring
    _ = _ := by rw [h]; omega

private theorem vertex_card_bound (hF : Normalized F) :
    N F ≤ 4 * (n + m + 20) ^ 3 := by
  let T := n + m + 20
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hd : d n m ≤ T ^ 2 := by
    calc
      d n m = m * (n + 13) + (n + 20) := by unfold d; omega
      _ ≤ m * T + T := by dsimp [T]; gcongr <;> omega
      _ = (m + 1) * T := by ring
      _ ≤ T * T := by gcongr; dsimp [T]; omega
      _ = T ^ 2 := by ring
  have hcount := vertex_card_exact F hF
  have hp : p n m ≤ d n m := by unfold p; omega
  have hD : D n m + 2 ≤ 2 * d n m + 1 := by unfold D d; omega
  have hmul : 3 * m * p n m ≤ 3 * m * d n m := by gcongr
  change N F ≤ 4 * T ^ 3
  calc
    N F ≤ (2 * n + 3 * m + 2) * d n m + 1 := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    _ ≤ (3 * T) * T ^ 2 + 1 := by
      gcongr
      dsimp [T]
      omega
    _ = 3 * T ^ 3 + 1 := by ring
    _ ≤ 4 * T ^ 3 := by
      have hpow : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT
      omega

/-- Two unary headers, followed by a full row-major binary adjacency matrix. -/
def matrixLength := N F + 1 + (k F + 1) + N F * N F

private theorem matrix_length_bound (hF : Normalized F) :
    matrixLength F ≤ 36 * (n + m + 20) ^ 6 := by
  let T := n + m + 20
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hpow : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT
  have hn := vertex_card_bound F hF
  change N F ≤ 4 * T ^ 3 at hn
  have hk : k F ≤ N F := by unfold k; omega
  unfold matrixLength
  change _ ≤ 36 * T ^ 6
  calc
    _ ≤ (N F + 2) ^ 2 := by
      have h : (N F + 2) ^ 2 = N F * N F + 4 * N F + 4 := by ring
      omega
    _ ≤ (6 * T ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 36 * T ^ 6 := by ring

/-- Correctness and size of the graph for every normalized clause list. Repeated
clauses and the empty clause list are allowed. -/
theorem constructor_correct (hF : Normalized F) (hn : 3 ≤ n) :
    (∀ a b (X : Finset (Vertex F)) f, a ≠ b → ¬ (G F).Adj a b →
      (ShortestClear (G F) X f a b ↔
        f + 1 ≤ (commonOutside (G F) X a b).card)) ∧
    matrixLength F ≤ 36 * (n + m + 20) ^ 6 ∧
    N F ≤ 4 * (n + m + 20) ^ 3 ∧
    N F + 2 * m * u n + 6 * m = 2 * n * d n m + 3 * m * p n m + (D n m + 2) ∧
    (G F).Connected ∧ (G F).ediam = 2 ∧
    k F = N F - 2 * d n m ∧ 1 ≤ k F ∧ k F < maxCodegree F ∧
    CodegreeExtrema F (k F) (maxCodegree F) ∧
    ((∃ s : Fin n → Bool, ∀ c, Satisfies F s c) ↔
      ∃ X : Finset (Vertex F), DualShortest (G F) X (k F)) := by
  have hpos : 0 < n := by omega
  have hk : k F = N F - 2 * d n m := by unfold k D d; omega
  exact ⟨fun _ _ X f => shortest_nonadj_iff F X f,
    matrix_length_bound F hF, vertex_card_bound F hF, vertex_card_exact F hF,
    connected F hpos, diameter_two F hpos, hk, fault_positive F, fault_lt_max F,
    codegree_extrema F hF hpos, satisfiable_iff_dual F hF⟩

namespace ExactThree

/- The source CNF format follows Complexity/SAT.lean and Complexity/SATVariants.lean
   in RBarish-UTokyo/NPCompleteness-Lean4 at revision
   3e603e795b44fedcf7d6dd65b7d1e30547ead925 (Apache-2.0).
   The unary prefix comes from the existing UnaryWords port. The local list encoding
   and semantics retain just the operations used by the graph reduction.
   See docs/reports/licenses/RBarishBinaryMachine-LICENSE.txt. -/

/-- A variable index and its satisfying polarity. -/
abbrev Literal := ℕ × Bool
abbrev CNF := List (List Literal)

/-- Each clause has exactly three slots on distinct variables. -/
def WellFormed (f : CNF) : Prop :=
  ∀ c ∈ f, c.length = 3 ∧ (c.map Prod.fst).Nodup

/-- Each clause contains a literal whose polarity agrees with the assignment. -/
def Satisfiable (f : CNF) : Prop :=
  ∃ a : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

open Complexity.SAT (Word writeNat)

/-- Unary list lengths and variable indices, with one sign bit before each variable index. -/
def encode (f : CNF) : Word :=
  writeNat f.length ++ f.flatMap fun c =>
    writeNat c.length ++ c.flatMap fun l => l.2 :: writeNat l.1

/-- The binary language of encoded satisfiable exact-three formulas. -/
def Language (w : Word) : Prop :=
  ∃ f : CNF, encode f = w ∧ WellFormed f ∧ Satisfiable f

private def variableBound (f : CNF) : ℕ :=
  f.flatten.foldr (fun l b => max (l.1 + 1) b) 0

private theorem lt_foldr {xs : List Literal} {l : Literal} (h : l ∈ xs) :
    l.1 < xs.foldr (fun a b => max (a.1 + 1) b) 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (ih h).trans_le (le_max_right _ _)

/-- Three fresh variables for a satisfiable final clause, including on empty input. -/
@[no_expose] def variableCount (f : CNF) : ℕ := variableBound f + 3

private theorem clauseLength {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) : (f[c.val]).length = 3 :=
  (hf _ (List.getElem_mem c.isLt)).1

private def getLiteral {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : Literal :=
  f[c.val][j.val]'(by rw [clauseLength hf c]; exact j.isLt)

private theorem literalBound {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) :
    (getLiteral hf c j).1 < variableBound f :=
  lt_foldr (List.mem_flatten.mpr ⟨f[c.val], List.getElem_mem c.isLt, List.getElem_mem _⟩)

private def inputClause {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : Lit (variableCount f) :=
  (⟨(getLiteral hf c j).1,
    (literalBound hf c j).trans_le (Nat.le_add_right _ _)⟩, (getLiteral hf c j).2)

/-- Preserve clause and slot order and append one fresh all-negative clause. -/
@[no_expose] def formula {f : CNF} (hf : WellFormed f) : Formula (variableCount f) (f.length + 1) :=
  fun c j =>
    if h : c.val < f.length then inputClause hf ⟨c.val, h⟩ j
    else (Fin.natAdd (variableBound f) j, false)

private theorem formula_input {f : CNF} (hf : WellFormed f)
    (c : Fin f.length) (j : Fin 3) : formula hf c.castSucc j = inputClause hf c j := by
  simp [formula, c.isLt]

private theorem formula_normalized {f : CNF} (hf : WellFormed f) :
    Normalized (formula hf) := by
  intro c i j hij
  by_cases hc : c.val < f.length
  · simp only [formula, dite_eq_left hc] at hij
    let a : Fin f.length := ⟨c.val, hc⟩
    have he : (getLiteral hf a i).1 = (getLiteral hf a j).1 := congrArg Fin.val hij
    have hlen := clauseLength hf a
    have hi : i.val < (f[a.val].map Prod.fst).length := by simp [hlen]
    have hj : j.val < (f[a.val].map Prod.fst).length := by simp [hlen]
    apply Fin.ext
    apply (hf f[a.val] (List.getElem_mem a.isLt)).2.eq_of_getElem_eq hi hj
    simpa only [List.getElem_map, getLiteral] using he
  · simp only [formula, dite_eq_right hc] at hij
    have h := congrArg Fin.val hij
    change variableBound f + i.val = variableBound f + j.val at h
    exact Fin.ext (Nat.add_left_cancel h)

private theorem sat_iff_input_clauses {f : CNF} (hf : WellFormed f) (a : ℕ → Bool) :
    (∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2) ↔
      ∀ c : Fin f.length, ∃ j : Fin 3, a (getLiteral hf c j).1 = (getLiteral hf c j).2 := by
  constructor
  · intro h c
    obtain ⟨l, hl, he⟩ := h f[c.val] (List.getElem_mem c.isLt)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
    exact ⟨⟨j, clauseLength hf c ▸ hj⟩, he⟩
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj⟩ := h ⟨i, hi⟩
    exact ⟨getLiteral hf ⟨i, hi⟩ j, List.getElem_mem _, hj⟩

private theorem formula_satisfiable_iff {f : CNF} (hf : WellFormed f) :
    Satisfiable f ↔ ∃ s : Fin (variableCount f) → Bool, ∀ c, Satisfies (formula hf) s c := by
  constructor
  · rintro ⟨a, ha⟩
    let s : Fin (variableCount f) → Bool :=
      fun v => if v.val < variableBound f then a v.val else false
    refine ⟨s, fun c => ?_⟩
    by_cases hc : c.val < f.length
    · obtain ⟨j, hj⟩ := (sat_iff_input_clauses hf a).mp ha ⟨c.val, hc⟩
      exact ⟨j, by simpa [formula, hc, inputClause, s, literalBound] using hj⟩
    · exact ⟨0, by simp [formula, hc, s]⟩
  · rintro ⟨s, hs⟩
    let a : ℕ → Bool := fun v => if h : v < variableCount f then s ⟨v, h⟩ else false
    refine ⟨a, (sat_iff_input_clauses hf a).mpr fun c => ?_⟩
    obtain ⟨j, hj⟩ := hs c.castSucc
    have hb : (getLiteral hf c j).1 < variableCount f := (inputClause hf c j).1.isLt
    exact ⟨j, by simpa [formula_input, inputClause, a, hb] using hj⟩

end ExactThree

open ExactThree in
/-- Word semantics of the graph reduction for unary-prefix exact-three CNF. -/
theorem encoded_exact_three_iff_dual (w : Complexity.SAT.Word) :
    Language w ↔ ∃ f : CNF, encode f = w ∧
      ∃ hf : WellFormed f, ∃ X : Finset (Vertex (formula hf)),
        DualShortest (G (formula hf)) X (k (formula hf)) := by
  have graph (f : CNF) (hf : WellFormed f) :
      Satisfiable f ↔ ∃ X : Finset (Vertex (formula hf)),
        DualShortest (G (formula hf)) X (k (formula hf)) := by
    have hn : 3 ≤ variableCount f := Nat.le_add_left _ _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hsat⟩ :=
      constructor_correct (formula hf) (formula_normalized hf) hn
    exact (formula_satisfiable_iff hf).trans hsat
  constructor
  · rintro ⟨f, hw, hf, hs⟩
    exact ⟨f, hw, hf, (graph f hf).mp hs⟩
  · rintro ⟨f, hw, hf, hs⟩
    exact ⟨f, hw, hf, (graph f hf).mpr hs⟩

end D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction
