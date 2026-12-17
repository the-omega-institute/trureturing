/- GID: D5/S3/Combinatorics/GroupWords/TwistedNecklaces
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupWords/TwistedNecklaces
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Adjacent increments and ordered prefixes identify twisted vertex classes with cyclic K-product words. -/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Order.SuccPred.Nat

/-!
# Twisted homogeneous necklaces

Darij Grinberg and Peter Mao ask in arXiv:2405.08937v4 §8 for an analogue of the homogeneous
necklace bijection for cyclic words whose ordered product lies in a
conjugation-closed set. The vertex model has a twist at the seam.

Admission basis: open-problem-resolution (#44829).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupWords.TwistedNecklaces

universe u
variable {G : Type u} [Group G]

def ConjClosed (K : Set G) : Prop :=
  ∀ (g : G) ⦃h : G⦄, h ∈ K → g * h * g⁻¹ ∈ K

/-- The first vertex and the remaining `m` vertices of a word of length `m + 1`. -/
@[ext] structure Vertex (K : Set G) (m : ℕ) where
  first : G
  rest : List G
  length_rest : rest.length = m
  twist : G
  twist_mem : twist ∈ K

abbrev Word (K : Set G) (m : ℕ) :=
  { a : List G // a.length = m + 1 ∧ a.prod ∈ K }

variable {K : Set G} {m : ℕ}

def Vertex.vertices (v : Vertex K m) : List G := v.first :: v.rest

def translate (closed : ConjClosed K) (g : G) (v : Vertex K m) : Vertex K m where
  first := g * v.first
  rest := v.rest.map (g * ·)
  length_rest := by simp [v.length_rest]
  twist := g * v.twist * g⁻¹
  twist_mem := closed g v.twist_mem

/-- The left shift of the vertex word, with the twist applied to the departing vertex. -/
def shift (v : Vertex K m) : Vertex K m where
  first := (v.rest ++ [v.twist * v.first]).head (by simp)
  rest := (v.rest ++ [v.twist * v.first]).tail
  length_rest := by simp [v.length_rest]
  twist := v.twist
  twist_mem := v.twist_mem

/-- Increments along a path with a specified terminal vertex. -/
private def pathEdges (b : G) (rest : List G) (terminal : G) : List G :=
  match rest with
  | [] => [b⁻¹ * terminal]
  | c :: tail => b⁻¹ * c :: pathEdges c tail terminal

@[simp] private theorem length_pathEdges (b : G) (rest : List G) (terminal : G) :
    (pathEdges b rest terminal).length = rest.length + 1 := by
  induction rest generalizing b with
  | nil => rfl
  | cons c tail ih => simp [pathEdges, ih]

private theorem pathEdges_eq_map_range (b : G) (rest : List G) (terminal : G) :
    pathEdges b rest terminal = (List.range (rest.length + 1)).map
      (fun i => ((b :: rest).getD i terminal)⁻¹ * (b :: rest).getD (i + 1) terminal) := by
  induction rest generalizing b with
  | nil => simp [pathEdges, List.range_succ_eq_map]
  | cons c tail ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simpa only [pathEdges, List.getD_cons_zero, List.getD_cons_succ, Function.comp_def] using
      congrArg (List.cons (b⁻¹ * c)) (ih c)

private theorem prod_pathEdges (b : G) (rest : List G) (terminal : G) :
    (pathEdges b rest terminal).prod = b⁻¹ * terminal := by
  rw [pathEdges_eq_map_range]
  simpa [div_eq_mul_inv, List.getD, List.getElem?_eq_none (Nat.le_refl rest.length)] using
    List.prod_range_div' (rest.length + 1) (fun i => ((b :: rest).getD i terminal)⁻¹)

private theorem pathEdges_translate (g b : G) (rest : List G) (terminal : G) :
    pathEdges (g * b) (rest.map (g * ·)) (g * terminal) = pathEdges b rest terminal := by
  induction rest generalizing b with
  | nil => simp [pathEdges, mul_inv_rev, mul_assoc]
  | cons c tail ih => simp [pathEdges, ih, mul_inv_rev, mul_assoc]

private theorem pathEdges_append_terminal (b : G) (rest : List G) (c d : G) :
    pathEdges b (rest ++ [c]) d = pathEdges b rest c ++ [c⁻¹ * d] := by
  induction rest generalizing b with
  | nil => rfl
  | cons a tail ih => simp [pathEdges, ih]

private theorem pathEdges_shift (h b : G) (rest : List G) :
    let next := rest ++ [h * b]
    let first := next.head (by simp [next])
    pathEdges first next.tail (h * first) = (pathEdges b rest (h * b)).rotate 1 := by
  cases rest with
  | nil =>
    simp [pathEdges, List.rotate_cons_succ, mul_inv_rev, mul_assoc]
  | cons c tail =>
    simp [pathEdges, pathEdges_append_terminal, List.rotate_cons_succ, mul_inv_rev, mul_assoc]

/-- Adjacent increments with the terminal vertex given by the twist. -/
def increments (v : Vertex K m) : List G :=
  pathEdges v.first v.rest (v.twist * v.first)

/-- The increment word, with its ordered product in the conjugation-closed set. -/
def edges (closed : ConjClosed K) (v : Vertex K m) : Word K m :=
  ⟨increments v, by simp [increments, v.length_rest], by
    rw [increments, prod_pathEdges, ← mul_assoc]
    simpa only [inv_inv] using closed v.first⁻¹ v.twist_mem⟩

private theorem edges_translate (closed : ConjClosed K) (g : G) (v : Vertex K m) :
    edges closed (translate closed g v) = edges closed v := by
  apply Subtype.ext
  change pathEdges (g * v.first) (v.rest.map (g * ·))
    ((g * v.twist * g⁻¹) * (g * v.first)) = _
  have endpoint : (g * v.twist * g⁻¹) * (g * v.first) = g * (v.twist * v.first) := by
    simp [mul_assoc]
  rw [endpoint]
  exact pathEdges_translate g v.first v.rest (v.twist * v.first)

private theorem edges_shift (closed : ConjClosed K) (v : Vertex K m) :
    (edges closed (shift v)).val = (edges closed v).val.rotate 1 :=
  pathEdges_shift v.twist v.first v.rest

private def normalize (closed : ConjClosed K) (v : Vertex K m) : Vertex K m :=
  translate closed v.first⁻¹ v

@[simp] private theorem normalize_first (closed : ConjClosed K) (v : Vertex K m) :
    (normalize closed v).first = 1 := by
  simp [normalize, translate]

/-- Ordered prefix products starting at `b`, with one vertex per increment. -/
private def prefixFrom (b : G) (a : List G) : List G :=
  match a with
  | [] => []
  | c :: tail => b :: prefixFrom (b * c) tail

@[simp] private theorem length_prefixFrom (b : G) (a : List G) :
    (prefixFrom b a).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons c tail ih => simp [prefixFrom, ih]

private theorem prefixFrom_pathEdges (g b : G) (rest : List G) (terminal : G) :
    prefixFrom (g * b) (pathEdges b rest terminal) = (b :: rest).map (g * ·) := by
  induction rest generalizing b with
  | nil => rfl
  | cons c tail ih => simp [prefixFrom, pathEdges, ih, mul_assoc]

private theorem pathEdges_prefixFrom (b c : G) (tail : List G) :
    pathEdges b (prefixFrom (b * c) tail) (b * (c :: tail).prod) = c :: tail := by
  induction tail generalizing b c with
  | nil => simp [prefixFrom, pathEdges]
  | cons d tail ih =>
    simp only [prefixFrom, pathEdges, inv_mul_cancel_left, List.prod_cons, List.cons.injEq,
      true_and]
    simpa only [List.prod_cons, mul_assoc] using ih (b * c) d

def prefixes (a : Word K m) : Vertex K m where
  first := 1
  rest := (prefixFrom 1 a.val).tail
  length_rest := by simp [a.property.1]
  twist := a.val.prod
  twist_mem := a.property.2

private theorem prefixes_edges (closed : ConjClosed K) (v : Vertex K m) :
    prefixes (edges closed v) = normalize closed v := by
  have listEq : prefixFrom 1 (edges closed v).val =
      v.vertices.map (v.first⁻¹ * ·) := by
    simpa only [inv_mul_cancel, edges, increments, Vertex.vertices] using prefixFrom_pathEdges v.first⁻¹ v.first v.rest
      (v.twist * v.first)
  apply Vertex.ext
  · exact (normalize_first closed v).symm
  · simpa [prefixes, normalize, translate, Vertex.vertices] using congrArg List.tail listEq
  · change (pathEdges v.first v.rest (v.twist * v.first)).prod = _
    simp [prod_pathEdges, normalize, translate, mul_assoc]

private theorem edges_prefixes (closed : ConjClosed K) (a : Word K m) :
    edges closed (prefixes a) = a := by
  apply Subtype.ext
  rcases a with ⟨l, hl, hp⟩
  cases l with
  | nil => simp at hl
  | cons c tail =>
    change pathEdges 1 ((prefixFrom 1 (c :: tail)).tail) ((c :: tail).prod * 1) = c :: tail
    simpa [prefixFrom] using pathEdges_prefixFrom (1 : G) c tail

/-- The two generating moves on twisted vertex words. -/
inductive VertexStep (closed : ConjClosed K) : Vertex K m → Vertex K m → Prop
  | left (g : G) (v : Vertex K m) : VertexStep closed v (translate closed g v)
  | shift (v : Vertex K m) :
      VertexStep closed v (_root_.D5.S3.Combinatorics.GroupWords.TwistedNecklaces.shift v)

abbrev TwistedClasses (closed : ConjClosed K) (m : ℕ) :=
  Quot (VertexStep (m := m) closed)

/-- Cyclic classes are defined by rotation of the increment lists. -/
def cyclicSetoid (K : Set G) (m : ℕ) : Setoid (Word K m) where
  r a b := a.val.IsRotated b.val
  iseqv :=
    { refl := fun a => List.IsRotated.refl a.val
      symm := List.IsRotated.symm
      trans := List.IsRotated.trans }

abbrev CyclicClasses (K : Set G) (m : ℕ) := Quotient (cyclicSetoid K m)

private theorem edges_shift_iterate (closed : ConjClosed K) (k : ℕ) (v : Vertex K m) :
    (edges closed (shift^[k] v)).val = (edges closed v).val.rotate k := by
  have hShift : Function.Semiconj (fun w : Vertex K m => (edges closed w).val)
      shift (fun l : List G => l.rotate 1) := edges_shift closed
  have hRotate : Function.Semiconj (fun n : ℕ => (edges closed v).val.rotate n)
      Nat.succ (fun l : List G => l.rotate 1) :=
    fun n => (List.rotate_rotate _ n 1).symm
  have hSucc : Nat.succ^[k] 0 = k := by
    change (Order.succ : ℕ → ℕ)^[k] 0 = k
    exact (Order.succ_iterate (0 : ℕ) k).trans (Nat.zero_add k)
  calc
    _ = (fun l : List G => l.rotate 1)^[k] (edges closed v).val :=
      hShift.iterate_right k v
    _ = _ := by simpa only [hSucc, List.rotate_zero] using (hRotate.iterate_right k 0).symm

private theorem vertexClass_eq_shift_iterate (closed : ConjClosed K) (k : ℕ) (v : Vertex K m) :
    Quot.mk (VertexStep closed) v = Quot.mk (VertexStep closed) (shift^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Quot.sound (VertexStep.shift _))

private def toCyclicClasses (closed : ConjClosed K) (m : ℕ) :
    TwistedClasses closed m → CyclicClasses K m :=
  Quot.lift (fun v => ⟦edges closed v⟧) (by
    intro v w step
    cases step with
    | left g v => rw [edges_translate]
    | shift v =>
      change (⟦edges closed v⟧ : CyclicClasses K m) = ⟦edges closed (shift v)⟧
      apply Quotient.sound
      exact ⟨1, (edges_shift closed v).symm⟩)

private def fromCyclicClasses (closed : ConjClosed K) (m : ℕ) :
    CyclicClasses K m → TwistedClasses closed m :=
  Quotient.lift (fun a => Quot.mk _ (prefixes a)) (by
    intro a b steps
    obtain ⟨k, hk⟩ := steps
    let shifted := shift^[k] (prefixes a)
    have edgeEq : edges closed shifted = b := by
      apply Subtype.ext
      simpa only [shifted, edges_shift_iterate, edges_prefixes] using hk
    calc
      Quot.mk (VertexStep closed) (prefixes a) =
          Quot.mk (VertexStep closed) shifted := vertexClass_eq_shift_iterate closed k _
      _ = Quot.mk (VertexStep closed) (prefixes b) := by
        rw [← edgeEq, prefixes_edges]
        exact Quot.sound (VertexStep.left shifted.first⁻¹ shifted))

/-- Twisted vertex necklaces correspond to cyclic words whose ordered product is in `K`. -/
def necklaceEquiv (closed : ConjClosed K) (m : ℕ) :
    TwistedClasses closed m ≃ CyclicClasses K m where
  toFun := toCyclicClasses closed m
  invFun := fromCyclicClasses closed m
  left_inv := by
    intro c
    induction c using Quot.ind with
    | mk v =>
      change Quot.mk (VertexStep closed) (prefixes (edges closed v)) = Quot.mk _ v
      rw [prefixes_edges]
      exact (Quot.sound (VertexStep.left v.first⁻¹ v)).symm
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      change (⟦edges closed (prefixes a)⟧ : CyclicClasses K m) = ⟦a⟧
      rw [edges_prefixes]

/-- The §8 bijection is determined by the ordered increments of every twisted representative. -/
theorem result (closed : ConjClosed K) (m : ℕ) :
    ∃! e : TwistedClasses closed m ≃ CyclicClasses K m, ∀ v : Vertex K m,
      ∃ a : Word K m, a.val = increments v ∧ e (Quot.mk _ v) = ⟦a⟧ := by
  refine ⟨necklaceEquiv closed m, fun v => ⟨edges closed v, rfl, rfl⟩, ?_⟩
  intro e he
  apply Equiv.ext
  intro c
  induction c using Quot.ind with
  | mk v =>
    obtain ⟨a, ha, hclass⟩ := he v
    have edgeEq : a = edges closed v := Subtype.ext ha
    exact hclass.trans (congrArg Quotient.mk'' edgeEq)

end D5.S3.Combinatorics.GroupWords.TwistedNecklaces
