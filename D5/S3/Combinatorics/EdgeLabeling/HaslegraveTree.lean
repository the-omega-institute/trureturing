/- GID: D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/HaslegraveTree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Paired grids give bipartite trees with bounded root walks and controlled edge labels. -/

/-
admission_basis: escape-witness (walk_count_lt_vertex_card)
escape_witness: walk_count_lt_vertex_card
proof_shape: content. The parent-edge construction, positional labels and order separation are content.
Direct frozen dependencies: none.
-/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin

/-!
The paired-grid tree for Haslegrave's sum and difference index question (#37448).
Use `ell = 0` for the base tree. The additional `Fin ell` vertices are leaves at the root.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree

open Finset
open scoped BigOperators

abbrev Grid (k r : ℕ) := Fin k → Fin (r + 1)
abbrev Vertex (k r ell : ℕ) := Grid k r ⊕ (Grid k r ⊕ Fin ell)

variable {k r ell : ℕ}

def origin : Grid k r := fun _ => 0

def support (x : Grid k r) : Finset (Fin k) := univ.filter fun i => 0 < (x i).val

private theorem support_nonempty {x : Grid k r} (hx : x ≠ origin) : (support x).Nonempty := by
  classical
  by_contra h
  apply hx
  funext i
  apply Fin.ext
  have hi : i ∉ support x := fun hi => h ⟨i, hi⟩
  simpa [support, origin] using hi

def coord {x : Grid k r} (hx : x ≠ origin) : Fin k :=
  (support x).min' (support_nonempty hx)

private theorem coord_pos {x : Grid k r} (hx : x ≠ origin) : 0 < (x (coord hx)).val := by
  have h := (support x).min'_mem (support_nonempty hx)
  simpa [support, coord] using h

def dec (x : Grid k r) (i : Fin k) : Grid k r :=
  Function.update x i ⟨(x i).val - 1, by have := (x i).isLt; omega⟩

def parent (x : Grid k r) : Grid k r :=
  if hx : x = origin then origin else dec x (coord hx)

def weight (x : Grid k r) : ℕ := ∑ i, (x i).val

def code (x : Grid k r) : ℕ := ∑ i : Fin k, (x i).val * (r + 1)^i.val

private theorem weight_le (x : Grid k r) : weight x ≤ k*r := by
  calc
    weight x ≤ ∑ _i : Fin k, r := Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.mp (x i).isLt)
    _ = k*r := by simp

@[simp] private theorem weight_origin : weight (origin : Grid k r) = 0 := by simp [weight, origin]
@[simp] private theorem code_origin : code (origin : Grid k r) = 0 := by simp [code, origin]

private theorem dec_sum (x : Grid k r) (i : Fin k) (hi : 0 < (x i).val) (w : Fin k → ℕ) :
    (∑ j, (dec x i j).val * w j) + w i = ∑ j, (x j).val * w j := by
  classical
  rw [← univ.sum_erase_add (fun j => (dec x i j).val * w j) (mem_univ i),
      ← univ.sum_erase_add (fun j => (x j).val * w j) (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, (dec x i j).val * w j) =
      ∑ j ∈ univ.erase i, (x j).val * w j := by
    apply sum_congr rfl
    intro j hj
    simp [dec, Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  simp only [dec, Function.update_self]
  have he : (x i).val - 1 + 1 = (x i).val := by omega
  calc
    _ = (∑ j ∈ univ.erase i, (x j).val * w j) + (((x i).val - 1) * w i + 1 * w i) := by
      rw [one_mul, add_assoc]
    _ = _ := by rw [← Nat.add_mul, he]

private theorem weight_parent {x : Grid k r} (hx : x ≠ origin) :
    weight (parent x) + 1 = weight x := by
  simpa [weight, parent, hx] using dec_sum x (coord hx) (coord_pos hx) (fun _ => 1)

private theorem code_parent {x : Grid k r} (hx : x ≠ origin) :
    code (parent x) + (r+1)^(coord hx).val = code x := by
  simpa [code, parent, hx] using dec_sum x (coord hx) (coord_pos hx) (fun i => (r+1)^i.val)

private theorem code_succ (x : Grid (k+1) r) :
    code x = (x 0).val + (r+1) * code (fun i : Fin k => x i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ac_rfl

private theorem code_injective (k r : ℕ) : Function.Injective (@code k r) := by
  induction k with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro x y h
    rw [code_succ, code_succ] at h
    have h0 := congrArg (fun n : ℕ => n % (r+1)) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
      Nat.mod_eq_of_lt (y 0).isLt] at h0
    have ht := congrArg (fun n : ℕ => n / (r+1)) h
    simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos r), Nat.div_eq_of_lt (x 0).isLt,
      Nat.div_eq_of_lt (y 0).isLt, zero_add] at ht
    have he := ih ht
    funext i
    refine Fin.cases ?_ (fun j => congrFun he j) i
    exact Fin.ext h0

private theorem code_lt (x : Grid k r) : code x < (r+1)^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    rw [code_succ, pow_succ']
    have ht := ih (fun i : Fin k => x i.succ)
    have h0 := (x 0).isLt
    have hm := Nat.mul_le_mul_left (r+1) (show code (fun i : Fin k => x i.succ) + 1 ≤ (r+1)^k by omega)
    rw [Nat.mul_add, mul_one] at hm
    omega

abbrev a (x : Grid k r) : Vertex k r ell := .inl x
abbrev b (x : Grid k r) : Vertex k r ell := .inr (.inl x)
abbrev leaf (j : Fin ell) : Vertex k r ell := .inr (.inr j)
abbrev root : Vertex k r ell := a origin

def oriented : Vertex k r ell → Vertex k r ell → Prop
  | .inl x, .inr (.inl y) => x = y ∨ (y ≠ origin ∧ x = parent y)
  | .inl x, .inr (.inr _) => x = origin
  | _, _ => False

def graph (k r ell : ℕ) : SimpleGraph (Vertex k r ell) :=
  SimpleGraph.fromRel oriented

private instance : DecidableRel (@oriented k r ell) := fun u v => by
  rcases u with x | (x | i) <;> rcases v with y | (y | j) <;>
    unfold oriented <;> infer_instance

instance graphDecidableAdj : DecidableRel (graph k r ell).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (@oriented k r ell)).Adj)

private theorem adj_ab (x y : Grid k r) :
    (graph k r ell).Adj (a x) (b y) ↔ x = y ∨ (y ≠ origin ∧ x = parent y) := by
  simp [graph, SimpleGraph.fromRel_adj, oriented, a, b]

private theorem adj_leaf (x : Grid k r) (j : Fin ell) :
    (graph k r ell).Adj (a x) (leaf j) ↔ x = origin := by
  simp [graph, SimpleGraph.fromRel_adj, oriented, a, leaf]

private theorem adj_cases {u v : Vertex k r ell} (h : (graph k r ell).Adj u v) :
    (∃ x y, u = a x ∧ v = b y ∧ (x = y ∨ (y ≠ origin ∧ x = parent y))) ∨
    (∃ x y, v = a x ∧ u = b y ∧ (x = y ∨ (y ≠ origin ∧ x = parent y))) ∨
    (∃ j, u = root ∧ v = leaf j) ∨ (∃ j, v = root ∧ u = leaf j) := by
  rcases u with x | (x | j) <;> rcases v with y | (y | l) <;>
    simp_all [graph, SimpleGraph.fromRel_adj, oriented, a, b, leaf, root]

theorem bipartite (k r ell : ℕ) : (graph k r ell).IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite (s := Set.range (a : Grid k r → Vertex k r ell))
    (t := Set.range (Sum.inr : Grid k r ⊕ Fin ell → Vertex k r ell))
  constructor
  · simp [Set.disjoint_left, a]
  · intro u v h
    rcases adj_cases h with ⟨x,y,rfl,rfl,_⟩ | ⟨x,y,rfl,rfl,_⟩ |
      ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ <;> simp [a,b,leaf,root]

private theorem walk_a (x : Grid k r) :
    ∃ p : (graph k r ell).Walk root (a x), p.length = 2 * weight x := by
  induction n : weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x = origin
    · subst x
      exact ⟨.nil, by simpa using n.symm⟩
    · have hw := weight_parent hx
      obtain ⟨p,hp⟩ := ih (weight (parent x)) (by omega) (parent x) rfl
      have h1 : (graph k r ell).Adj (a (parent x)) (b x) := (adj_ab _ _).2 (Or.inr ⟨hx,rfl⟩)
      have h2 : (graph k r ell).Adj (b x) (a x) := ((adj_ab _ _).2 (Or.inl rfl)).symm
      refine ⟨p.append (.cons h1 (.cons h2 .nil)), ?_⟩
      simp [SimpleGraph.Walk.length_append, hp, SimpleGraph.Walk.length]
      omega

theorem root_walks (hk : 0 < k) (hr : 0 < r) (v : Vertex k r ell) :
    ∃ p : (graph k r ell).Walk root v, p.length ≤ 2*k*r := by
  rcases v with x | (x | j)
  · obtain ⟨p,hp⟩ := walk_a (ell := ell) x
    exact ⟨p, by rw [hp, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (weight_le x)⟩
  · by_cases hx : x = origin
    · subst x
      exact ⟨.cons ((adj_ab _ _).2 (Or.inl rfl)) .nil, by
        exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hr⟩
    · obtain ⟨p,hp⟩ := walk_a (ell := ell) (parent x)
      have hw := weight_parent hx
      have hb := weight_le x
      refine ⟨p.append (.cons ((adj_ab _ _).2 (Or.inr ⟨hx,rfl⟩)) .nil), ?_⟩
      simp [SimpleGraph.Walk.length_append, hp, SimpleGraph.Walk.length, Nat.mul_assoc]
      omega
  · exact ⟨.cons ((adj_leaf _ _).2 rfl) .nil, by
      exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hr⟩

private theorem connected (k r ell : ℕ) : (graph k r ell).Connected := by
  have fromRoot (v : Vertex k r ell) : (graph k r ell).Reachable root v := by
    rcases v with x | (x | j)
    · obtain ⟨p, _⟩ := walk_a (ell := ell) x
      exact ⟨p⟩
    · obtain ⟨p, _⟩ := walk_a (ell := ell) x
      exact ⟨p.append (.cons ((adj_ab _ _).2 (Or.inl rfl)) .nil)⟩
    · exact ⟨.cons ((adj_leaf _ _).2 rfl) .nil⟩
  exact { preconnected := fun u v => (fromRoot u).symm.trans (fromRoot v)
          nonempty := ⟨root⟩ }

theorem vertex_card (k r ell : ℕ) : Fintype.card (Vertex k r ell) = 2*(r+1)^k+ell := by
  simp [Vertex, Grid]
  omega

private abbrev EdgeIndex (k r ell : ℕ) :=
  Grid k r ⊕ ({x : Grid k r // x ≠ origin} ⊕ Fin ell)

open scoped Sym2

private def edgeOf : EdgeIndex k r ell → (graph k r ell).edgeSet
  | .inl x =>
    ⟨s(a x, b x), (SimpleGraph.mem_edgeSet _).2 ((adj_ab _ _).2 (Or.inl rfl))⟩
  | .inr (.inl x) =>
    ⟨s(a (parent x.val), b x.val), (SimpleGraph.mem_edgeSet _).2
      ((adj_ab _ _).2 (Or.inr ⟨x.property,rfl⟩))⟩
  | .inr (.inr j) =>
    ⟨s(root, leaf j), (SimpleGraph.mem_edgeSet _).2 ((adj_leaf _ _).2 rfl)⟩

private theorem parent_ne {x : Grid k r} (hx : x ≠ origin) : parent x ≠ x := by
  have h := weight_parent hx
  intro he
  rw [he] at h
  omega

private theorem edgeOf_injective (k r ell : ℕ) : Function.Injective (@edgeOf k r ell) := by
  intro u v huv
  have h := congrArg Subtype.val huv
  rcases u with x | (x | j) <;> rcases v with y | (y | l) <;>
    simp only [edgeOf, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, and_false, or_false] at h
  · exact congrArg Sum.inl h.1
  · exact (parent_ne y.property (h.1.symm.trans h.2)).elim
  · exact (parent_ne x.property (h.1.trans h.2.symm)).elim
  · exact congrArg (fun q => Sum.inr (Sum.inl q)) (Subtype.ext h.2)
  · exact congrArg (fun q => Sum.inr (Sum.inr q)) h.2

private theorem edgeOf_surjective (k r ell : ℕ) : Function.Surjective (@edgeOf k r ell) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases adj_cases ((SimpleGraph.mem_edgeSet _).1 he) with
      ⟨x,y,rfl,rfl,rfl | ⟨hy,rfl⟩⟩ | ⟨x,y,rfl,rfl,rfl | ⟨hy,rfl⟩⟩ |
      ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
    · exact ⟨.inl x, Subtype.ext rfl⟩
    · exact ⟨.inr (.inl ⟨y,hy⟩), Subtype.ext rfl⟩
    · exact ⟨.inl x, Subtype.ext (Sym2.eq_iff.2 (Or.inr ⟨rfl,rfl⟩))⟩
    · exact ⟨.inr (.inl ⟨y,hy⟩), Subtype.ext (Sym2.eq_iff.2 (Or.inr ⟨rfl,rfl⟩))⟩
    · exact ⟨.inr (.inr j), Subtype.ext rfl⟩
    · exact ⟨.inr (.inr j), Subtype.ext (Sym2.eq_iff.2 (Or.inr ⟨rfl,rfl⟩))⟩

private theorem edge_card_add_one (k r ell : ℕ) :
    Nat.card (graph k r ell).edgeSet + 1 = 2*(r+1)^k+ell := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨edgeOf_injective k r ell, edgeOf_surjective k r ell⟩)]
  rw [Nat.card_eq_fintype_card]
  have hc : Fintype.card {x : Grid k r // x ≠ origin} = (r+1)^k - 1 := by
    rw [Fintype.card_subtype_compl (fun x : Grid k r => x = origin), Fintype.card_subtype_eq]
    simp [Grid]
  simp only [EdgeIndex, Fintype.card_sum, Fintype.card_fin, hc]
  have hg : Fintype.card (Grid k r) = (r+1)^k := by simp [Grid]
  rw [hg]
  change (r+1)^k + ((r+1)^k - 1 + ell) + 1 = 2*(r+1)^k+ell
  have hp : 0 < (r+1)^k := Nat.pow_pos (Nat.succ_pos r)
  omega

theorem isTree (k r ell : ℕ) : (graph k r ell).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  exact ⟨connected k r ell, by rw [edge_card_add_one, Nat.card_eq_fintype_card, vertex_card]⟩

private def unit (hr : 0 < r) (i : Fin k) : Grid k r :=
  fun j => if j = i then ⟨1, by omega⟩ else 0

private theorem unit_ne_origin (hr : 0 < r) (i : Fin k) : unit hr i ≠ origin := by
  intro h
  have hi := congrArg (fun x : Grid k r => (x i).val) h
  simp [unit, origin] at hi

private theorem parent_unit (hr : 0 < r) (i : Fin k) : parent (unit hr i) = origin := by
  have hn := unit_ne_origin hr i
  have hi := coord_pos hn
  have hc : coord hn = i := by
    by_contra h
    simp [unit, h] at hi
  rw [parent, dite_eq_right hn, hc]
  funext j
  by_cases hji : j = i
  · subst j
    apply Fin.ext
    simp [dec, unit, origin]
  · simp [dec, unit, origin, hji]

private def rootNeighbor (hr : 0 < r) :
    Option (Fin k) ⊕ Fin ell → (graph k r ell).neighborSet root
  | .inl none => ⟨b origin, (adj_ab _ _).2 (Or.inl rfl)⟩
  | .inl (some i) => ⟨b (unit hr i),
      (adj_ab _ _).2 (Or.inr ⟨unit_ne_origin hr i, (parent_unit hr i).symm⟩)⟩
  | .inr j => ⟨leaf j, (adj_leaf _ _).2 rfl⟩

private theorem rootNeighbor_injective (hr : 0 < r) :
    Function.Injective (rootNeighbor (k := k) (ell := ell) hr) := by
  intro u v huv
  have h := congrArg Subtype.val huv
  rcases u with (_ | i) | j <;> rcases v with (_ | l) | m <;>
    simp only [rootNeighbor, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at h
  · rfl
  · exact (unit_ne_origin hr l h.symm).elim
  · exact (unit_ne_origin hr i h).elim
  · have hval := congrArg (fun x : Grid k r => (x i).val) h
    have hi : i = l := by
      by_contra hne
      simp [unit, hne] at hval
    subst l
    rfl
  · exact congrArg Sum.inr h

theorem root_degree_ge (hr : 0 < r) :
    k+1+ell ≤ (graph k r ell).degree root := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_le_of_injective _ (rootNeighbor_injective (k := k) (ell := ell) hr)

/-- The reflection constant for the sum labeling. -/
def offset (k r : ℕ) : ℤ := 2 * ((r+1)^k : ℕ)

def sumLabel : Vertex k r ell → ℤ
  | .inl x => code x
  | .inr (.inl x) => offset k r - code x
  | .inr (.inr j) => offset k r + (j.val : ℤ) + 1

private def power (r i : ℕ) : ℕ := (r+1)^i

private theorem power_pos (r i : ℕ) : 0 < power r i := Nat.pow_pos (Nat.succ_pos r)

private theorem power_injective (hr : 0 < r) : Function.Injective (power r) :=
  (show StrictMono (power r) from fun _ _ h => Nat.pow_lt_pow_right (by omega) h).injective

private def diffValue (r i : ℕ) : ℕ := 2 * power r i - 1

private theorem diffValue_cast (r i : ℕ) : (diffValue r i : ℤ) = 2 * (power r i : ℤ) - 1 := by
  have hp := power_pos r i
  unfold diffValue
  omega

def diffLabel : Vertex k r ell → ℤ
  | .inl x => 2 * (code x : ℤ)
  | .inr (.inl x) => 2 * (code x : ℤ) - 1
  | .inr (.inr j) => -(diffValue r (j.val+1) : ℤ)

theorem sumLabel_injective (k r ell : ℕ) : Function.Injective (@sumLabel k r ell) := by
  intro u v h
  rcases u with x | (x | i) <;> rcases v with y | (y | j) <;>
    simp only [sumLabel] at h
  · exact congrArg Sum.inl (code_injective k r (by omega))
  · have hx := code_lt x
    have hy := code_lt y
    unfold offset at h
    omega
  · have hx := code_lt x
    unfold offset at h
    omega
  · have hx := code_lt x
    have hy := code_lt y
    unfold offset at h
    omega
  · exact congrArg (fun q => Sum.inr (Sum.inl q)) (code_injective k r (by omega))
  · omega
  · have hy := code_lt y
    unfold offset at h
    omega
  · omega
  · exact congrArg (fun q => Sum.inr (Sum.inr q)) (Fin.ext (by omega))

private theorem diffValue_injective (hr : 0 < r) : Function.Injective (diffValue r) := by
  intro i j h
  apply power_injective hr
  have hi := diffValue_cast r i
  have hj := diffValue_cast r j
  omega

private theorem diffValue_succ_gt_one (hr : 0 < r) (i : ℕ) : 1 < diffValue r (i+1) := by
  have hp : power r 0 < power r (i+1) := Nat.pow_lt_pow_right (by omega) (Nat.succ_pos i)
  change 1 < power r (i+1) at hp
  have h := diffValue_cast r (i+1)
  omega

theorem diffLabel_injective (hr : 0 < r) :
    Function.Injective (@diffLabel k r ell) := by
  intro u v h
  rcases u with x | (x | i) <;> rcases v with y | (y | j) <;>
    simp only [diffLabel] at h
  · exact congrArg Sum.inl (code_injective k r (by omega))
  · omega
  · have hj := diffValue_succ_gt_one hr j.val
    omega
  · omega
  · exact congrArg (fun q => Sum.inr (Sum.inl q)) (code_injective k r (by omega))
  · have hj := diffValue_succ_gt_one hr j.val
    omega
  · have hi := diffValue_succ_gt_one hr i.val
    omega
  · have hi := diffValue_succ_gt_one hr i.val
    omega
  · have he := diffValue_injective hr (show diffValue r (i.val+1) = diffValue r (j.val+1) by omega)
    exact congrArg (fun q => Sum.inr (Sum.inr q)) (Fin.ext (by omega))

private def sumValue (k r ell : ℕ) : Option (Fin k) ⊕ Fin ell → ℤ
  | .inl none => offset k r
  | .inl (some i) => offset k r - power r i.val
  | .inr j => offset k r + (j.val : ℤ) + 1

/-- The reflected sums, together with the additional root-leaf sums. -/
def sumSet (k r ell : ℕ) : Finset ℤ := univ.image (sumValue k r ell)

/-- The possible absolute differences, including that of every matching edge. -/
def diffSet (k r : ℕ) : Finset ℕ := (univ : Finset (Fin k)).image fun i => diffValue r i.val

theorem sumSet_card (hr : 0 < r) : (sumSet k r ell).card = k+1+ell := by
  rw [sumSet, card_image_of_injective, card_univ]
  · simp
  · intro u v h
    rcases u with (_ | i) | j <;> rcases v with (_ | l) | m <;> simp only [sumValue] at h
    · rfl
    · have hp := power_pos r l.val
      omega
    · omega
    · have hp := power_pos r i.val
      omega
    · have he := power_injective hr (show power r i.val = power r l.val by omega)
      exact congrArg (fun q => Sum.inl (some q)) (Fin.ext he)
    · omega
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))

theorem diffSet_card (hr : 0 < r) : (diffSet k r).card = k := by
  rw [diffSet, card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun _ _ h => Fin.ext (diffValue_injective hr h)

private theorem sumValue_mem (i : Option (Fin k) ⊕ Fin ell) :
    sumValue k r ell i ∈ sumSet k r ell := mem_image_of_mem _ (mem_univ i)

private theorem diffValue_mem (i : Fin k) : diffValue r i.val ∈ diffSet k r :=
  mem_image_of_mem _ (mem_univ i)

theorem edge_sum_mem {u v : Vertex k r ell} (h : (graph k r ell).Adj u v) :
    sumLabel u + sumLabel v ∈ sumSet k r ell := by
  have ab (x y : Grid k r) (hxy : x = y ∨ (y ≠ origin ∧ x = parent y)) :
      sumLabel (a x : Vertex k r ell) + sumLabel (b y : Vertex k r ell) ∈ sumSet k r ell := by
    rcases hxy with rfl | ⟨hy, rfl⟩
    · convert sumValue_mem (k := k) (r := r) (ell := ell) (.inl none) using 1
      simp [sumLabel, sumValue]
    · have hc := code_parent hy
      change code (parent y) + power r (coord hy).val = code y at hc
      convert sumValue_mem (k := k) (r := r) (ell := ell) (.inl (some (coord hy))) using 1
      simp only [sumLabel, sumValue]
      omega
  have extra (j : Fin ell) :
      sumLabel (root : Vertex k r ell) + sumLabel (leaf j : Vertex k r ell) ∈ sumSet k r ell := by
    simpa [sumLabel, sumValue] using sumValue_mem (k := k) (r := r) (.inr j)
  rcases adj_cases h with ⟨x,y,rfl,rfl,hxy⟩ | ⟨x,y,rfl,rfl,hxy⟩ |
    ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact ab x y hxy
  · rw [add_comm]
    exact ab x y hxy
  · exact extra j
  · rw [add_comm]
    exact extra j

private theorem natAbs_sub_swap (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by
  rw [← Int.natAbs_neg (x-y), neg_sub]

theorem edge_diff_mem (hk : 0 < k) (hell : ell < k) {u v : Vertex k r ell}
    (h : (graph k r ell).Adj u v) : (diffLabel u - diffLabel v).natAbs ∈ diffSet k r := by
  have ab (x y : Grid k r) (hxy : x = y ∨ (y ≠ origin ∧ x = parent y)) :
      (diffLabel (a x : Vertex k r ell) - diffLabel (b y : Vertex k r ell)).natAbs ∈ diffSet k r := by
    rcases hxy with rfl | ⟨hy, rfl⟩
    · have he : diffLabel (a x : Vertex k r ell) - diffLabel (b x : Vertex k r ell) = 1 := by
        simp only [diffLabel]
        omega
      rw [he]
      exact diffValue_mem (r := r) (⟨0, hk⟩ : Fin k)
    · have hc := code_parent hy
      change code (parent y) + power r (coord hy).val = code y at hc
      have hv := diffValue_cast r (coord hy).val
      have he : diffLabel (a (parent y) : Vertex k r ell) - diffLabel (b y : Vertex k r ell) =
          -(diffValue r (coord hy).val : ℤ) := by
        simp only [diffLabel]
        omega
      rw [he, Int.natAbs_neg]
      exact diffValue_mem (r := r) (coord hy)
  have extra (j : Fin ell) :
      (diffLabel (root : Vertex k r ell) - diffLabel (leaf j : Vertex k r ell)).natAbs ∈ diffSet k r := by
    simpa [diffLabel] using diffValue_mem (r := r) (⟨j.val+1, by omega⟩ : Fin k)
  rcases adj_cases h with ⟨x,y,rfl,rfl,hxy⟩ | ⟨x,y,rfl,rfl,hxy⟩ |
    ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact ab x y hxy
  · rw [natAbs_sub_swap]
    exact ab x y hxy
  · exact extra j
  · rw [natAbs_sub_swap]
    exact extra j

/-- The threshold in the paired-grid construction makes the order exceed the
walk-count bound for at most `k - 1` absolute differences. -/
theorem walk_count_lt_vertex_card (hk : 0 < k)
    (hr : (4*k+1)^(k-1) ≤ r) :
    (2 * (2*k*r) + 1)^(k-1) < Fintype.card (Vertex k r ell) := by
  have hrpos : 0 < r :=
    lt_of_lt_of_le (Nat.pow_pos (by omega)) hr
  have hbase : 2 * (2*k*r) + 1 ≤ (4*k+1)*r := by
    rw [Nat.add_mul, one_mul, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hk' : k - 1 + 1 = k := by omega
  calc
    _ ≤ ((4*k+1)*r)^(k-1) := Nat.pow_le_pow_left hbase _
    _ = (4*k+1)^(k-1) * r^(k-1) := Nat.mul_pow _ _ _
    _ ≤ r * r^(k-1) := Nat.mul_le_mul_right _ hr
    _ = r^k := by rw [← pow_succ', hk']
    _ ≤ (r+1)^k := Nat.pow_le_pow_left (Nat.le_succ r) _
    _ < _ := by
      rw [vertex_card]
      have hp : 0 < (r+1)^k := Nat.pow_pos (Nat.succ_pos r)
      omega

end D5.S3.Combinatorics.EdgeLabeling.HaslegraveTree
