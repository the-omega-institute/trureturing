/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralSourceMatrix
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralSourceMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full clause adjacency permanent splits by the subset of labeled external ring edges. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralSourceMatrix
open ThreeLiteralWireContraction ThreeLiteralClausePermanent Finset
set_option autoImplicit false
variable {n m : ℕ}

abbrev Vertex (n m : ℕ) := Fin n ⊕ Fin m × Fin 7
abbrev Wire (L : Layout n m) := (p : Lit n) × Fin (L.len p + 1)

theorem vertex_count : Fintype.card (Vertex n m) = n + 7*m := by
  simp [Vertex,Nat.mul_comm]

/-- A ring starts at its variable and leaves each occurrence at its output row. -/
def src (L : Layout n m) (e : Wire L) : Vertex n m :=
  Fin.cases (.inl e.1.1) (fun j =>
    let o := L.slot.symm ⟨e.1,j⟩
    .inr (o.1,outputRow o.2)) e.2

/-- It enters the next occurrence at its input column and returns to its variable. -/
def dst (L : Layout n m) (e : Wire L) : Vertex n m :=
  Fin.lastCases (.inl e.1.1) (fun j =>
    let o := L.slot.symm ⟨e.1,j⟩
    .inr (o.1,inputCol o.2)) e.2

theorem empty_ring_loop (L : Layout n m) (p : Lit n) (h : L.len p = 0) :
    src L ⟨p,0⟩ = .inl p.1 ∧ dst L ⟨p,0⟩ = .inl p.1 := by
  have last : (0 : Fin (L.len p + 1)) = Fin.last _ := Fin.ext h.symm
  exact ⟨rfl, by simp [dst,last]⟩

def internal : Vertex n m → Vertex n m → ℤ
  | .inr (c,i), .inr (d,j) => if c = d then matrix i j else 0
  | _, _ => 0

abbrev At (L : Layout n m) (v : Vertex n m) := {e : Wire L // dst L e = v}

/-- Add the unit weights, including distinct external edges with coincident endpoints. -/
def adjacency (L : Layout n m) : Matrix (Vertex n m) (Vertex n m) ℤ := Matrix.of fun i j =>
  internal i j + ∑ e : At L j, if src L e.val = i then 1 else 0

/-- Name each edge by its destination variable ring or its destination occurrence. -/
def ending (L : Layout n m) : Lit n ⊕ Occ m → Wire L
  | .inl p => ⟨p,Fin.last _⟩
  | .inr o => ⟨(L.slot o).1,(L.slot o).2.castSucc⟩

private theorem ending_onto (L : Layout n m) : Function.Surjective (ending L) := by
  rintro ⟨p,i⟩
  induction i using Fin.lastCases with
  | last => exact ⟨.inl p,rfl⟩
  | cast j =>
    refine ⟨.inr (L.slot.symm ⟨p,j⟩),?_⟩
    exact congrArg (fun z : (p : Lit n) × Fin (L.len p) => (⟨z.1,z.2.castSucc⟩ : Wire L))
      (L.slot.apply_symm_apply ⟨p,j⟩)

private theorem dst_ending_root (L : Layout n m) (p : Lit n) :
    dst L (ending L (.inl p)) = .inl p.1 := by simp [dst,ending]

private theorem dst_ending_occ (L : Layout n m) (o : Occ m) :
    dst L (ending L (.inr o)) = .inr (o.1,inputCol o.2) := by simp [dst,ending]

theorem arrivals_le_two (L : Layout n m) (v : Vertex n m) : Fintype.card (At L v) ≤ 2 := by
  let tag (e : At L v) := e.val.1.2
  have hinj : Function.Injective tag := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ pol
    have hd := he.trans hf.symm
    obtain ⟨s,rfl⟩ := ending_onto L e
    obtain ⟨t,rfl⟩ := ending_onto L f
    apply Subtype.ext
    cases s with
    | inl p =>
      cases t with
      | inl q =>
        have same := Sum.inl.inj ((dst_ending_root L p).symm.trans (hd.trans (dst_ending_root L q)))
        exact congrArg (fun a => ending L (.inl a)) (Prod.ext same pol)
      | inr o => simp [dst_ending_occ,dst_ending_root] at hd
    | inr o =>
      cases t with
      | inl p => simp [dst_ending_occ,dst_ending_root] at hd
      | inr u =>
        have same := Sum.inr.inj ((dst_ending_occ L o).symm.trans (hd.trans (dst_ending_occ L u)))
        have ports : Function.Injective inputCol := by decide +kernel
        exact congrArg (fun z => ending L (.inr z))
          (Prod.ext (congrArg (fun z : Fin m × Fin 7 => z.1) same) (ports (congrArg (fun z : Fin m × Fin 7 => z.2) same)))
  simpa using Fintype.card_le_of_injective tag hinj

/-- Parallel arcs still leave every integer entry within a fixed alphabet. -/
theorem entry_bounds (L : Layout n m) (i j : Vertex n m) :
    -1 ≤ adjacency L i j ∧ adjacency L i j ≤ 5 := by
  have fixed : ∀ a b : Fin 7, -1 ≤ matrix a b ∧ matrix a b ≤ 3 := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have base : -1 ≤ internal i j ∧ internal i j ≤ 3 := by
    cases i with
    | inl _ => cases j <;> simp [internal]
    | inr u =>
      cases j with
      | inl _ => simp [internal]
      | inr v =>
        change -1 ≤ (if u.1 = v.1 then matrix u.2 v.2 else 0) ∧ _ ≤ 3
        by_cases h : u.1 = v.1
        · simpa [h,internal] using fixed u.2 v.2
        · simp [h,internal]
  let weight (e : At L j) : ℤ := if src L e.val = i then 1 else 0
  have lower : 0 ≤ ∑ e, weight e := sum_nonneg (fun _ _ => by unfold weight; split <;> decide)
  have upper : ∑ e, weight e ≤ ∑ _ : At L j, (1 : ℤ) :=
    sum_le_sum (fun _ _ => by unfold weight; split <;> decide)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at upper
  have size : (Fintype.card (At L j) : ℤ) ≤ 2 := by exact_mod_cast arrivals_le_two L j
  change -1 ≤ internal i j + ∑ e, weight e ∧ internal i j + ∑ e, weight e ≤ 5
  omega

/-- Partition all edge selections into the bits arriving at each column. -/
def byDestination (L : Layout n m) : Edges L ≃ ((v : Vertex n m) → Finset (At L v)) where
  toFun x v := univ.filter fun e => x e.val.1 e.val.2 = true
  invFun y p j := decide (⟨⟨p,j⟩,rfl⟩ ∈ y (dst L ⟨p,j⟩))
  left_inv x := by
    funext p j
    simp
  right_inv y := by
    funext v
    ext e
    obtain ⟨e,rfl⟩ := e
    simp

/-- Empty selection leaves the internal column. A singleton fixes its source.
Two or more selected arrivals give a zero column. -/
def column (L : Layout n m) (i j : Vertex n m) (S : Finset (At L j)) : ℤ :=
  (if S = ∅ then internal i j else 0) +
    ∑ e : At L j, if S = {e} then (if src L e.val = i then 1 else 0) else 0

theorem sum_column (L : Layout n m) (i j : Vertex n m) :
    (∑ S, column L i j S) = adjacency L i j := by
  simp only [column,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun (S : Finset (At L j)) (e : At L j) =>
    if S = {e} then (if src L e.val = i then (1 : ℤ) else 0) else 0)]
  simp [adjacency]

def selected (L : Layout n m) (x : Edges L) : Matrix (Vertex n m) (Vertex n m) ℤ :=
  Matrix.of fun i j => column L i j (byDestination L x j)

/-- Multilinearity in the columns, with every choice of external edges counted once. -/
theorem permanent_expansion (L : Layout n m) :
    (adjacency L).permanent = ∑ x : Edges L, (selected L x).permanent := by
  classical
  simp only [Matrix.permanent]
  rw [Finset.sum_comm (f := fun (x : Edges L) (p : Equiv.Perm (Vertex n m)) =>
    ∏ j, selected L x (p j) j)]
  apply sum_congr rfl
  intro p _
  simp only [← sum_column,Fintype.prod_sum,selected,Matrix.of_apply]
  exact ((byDestination L).sum_comp (fun y => ∏ j, column L (p j) j (y j))).symm

theorem column_singleton (L : Layout n m) (i j : Vertex n m) (e : At L j) :
    column L i j {e} = if src L e.val = i then 1 else 0 := by
  simp [column]

theorem collision_at_destination (L : Layout n m) (x : Edges L) (j : Vertex n m)
    (h : 1 < (byDestination L x j).card) : (selected L x).permanent = 0 := by
  apply sum_eq_zero
  intro p _
  apply prod_eq_zero (mem_univ j)
  have ne : byDestination L x j ≠ ∅ := by intro eq; simp [eq] at h
  have many (e : At L j) : byDestination L x j ≠ {e} := by intro eq; simp [eq] at h
  simp [selected,column,ne,many]

theorem collision_at_source (L : Layout n m) (x : Edges L) {i j : Vertex n m} (hne : i ≠ j)
    (e : At L i) (f : At L j) (hi : byDestination L x i = {e})
    (hj : byDestination L x j = {f}) (hrow : src L e.val = src L f.val) :
    (selected L x).permanent = 0 := by
  apply sum_eq_zero
  intro p _
  by_cases used : src L e.val = p i
  · have bad : src L f.val ≠ p j := fun eq => hne (p.injective (used.symm.trans (hrow.trans eq)))
    apply prod_eq_zero (mem_univ j)
    simp [selected,hj,column_singleton,bad]
  · apply prod_eq_zero (mem_univ i)
    simp [selected,hi,column_singleton,used]

end D5.S3.Geometry.AngularReadouts.ThreeLiteralSourceMatrix
