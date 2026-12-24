/- GID: D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Binary matrices with vanishing three-minors admit four nonzero adjacency templates. -/
import D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.Spectral
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

/-- The numerical indicator of an entry of a binary matrix. -/
def bit (x : Bool) : ℤ := if x then 1 else 0

variable {α β : Type*}

/-- The usual two-by-two minor. -/
def minor2 (B : α → β → Bool) (r s : α) (c d : β) : ℤ :=
  bit (B r c) * bit (B s d) - bit (B r d) * bit (B s c)

/-- The usual three-by-three minor in the indicated row and column order. -/
def minor3 (B : α → β → Bool) (r s u : α) (c d v : β) : ℤ :=
  bit (B r c) * (bit (B s d) * bit (B u v) - bit (B s v) * bit (B u d)) -
    bit (B r d) * (bit (B s c) * bit (B u v) - bit (B s v) * bit (B u c)) +
    bit (B r v) * (bit (B s c) * bit (B u d) - bit (B s d) * bit (B u c))

def ZeroThreeMinors (B : α → β → Bool) : Prop :=
  ∀ r s u c d v, minor3 B r s u c d v = 0

def IdentityPivot (B : α → β → Bool) (r s : α) (c d : β) : Prop :=
  B r c = true ∧ B r d = false ∧ B s c = false ∧ B s d = true

def TrianglePivot (B : α → β → Bool) (r s : α) (c d : β) : Prop :=
  B r c = true ∧ B r d = true ∧ B s c = true ∧ B s d = false

/-- Every nonzero two-by-two binary minor can be put into the identity or
three-one triangular form by permuting its two rows or columns. -/
theorem pivot_dichotomy (B : α → β → Bool) (h : ∃ r s c d, minor2 B r s c d ≠ 0) :
    (∃ r s c d, IdentityPivot B r s c d) ∨ (∃ r s c d, TrianglePivot B r s c d) := by
  obtain ⟨r,s,c,d,h⟩ := h
  cases hrc : B r c <;> cases hrd : B r d <;> cases hsc : B s c <;> cases hsd : B s d <;>
    simp [minor2,bit,hrc,hrd,hsc,hsd] at h
  all_goals first
    | exact Or.inl ⟨r,s,c,d,hrc,hrd,hsc,hsd⟩
    | exact Or.inl ⟨r,s,d,c,hrd,hrc,hsd,hsc⟩
    | exact Or.inr ⟨r,s,c,d,hrc,hrd,hsc,hsd⟩
    | exact Or.inr ⟨r,s,d,c,hrd,hrc,hsd,hsc⟩
    | exact Or.inr ⟨s,r,c,d,hsc,hsd,hrc,hrd⟩
    | exact Or.inr ⟨s,r,d,c,hsd,hsc,hrd,hrc⟩

/-- All entries are determined by their two row and two column pivot bits. -/
theorem identity_formula (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : IdentityPivot B r s c d) (x : α) (y : β) :
    bit (B x y) = bit (B x c)*bit (B r y) + bit (B x d)*bit (B s y) := by
  have hz := h r s x c d y
  rcases p with ⟨p1,p2,p3,p4⟩
  simp only [minor3,p1,p2,p3,p4,(show bit true = 1 from rfl),(show bit false = 0 from rfl),one_mul,zero_mul,sub_zero,zero_sub] at hz
  linear_combination hz

/-- The eleven pattern cannot occur on both sides of an identity pivot. -/
theorem identity_no_both_eleven (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : IdentityPivot B r s c d)
    {x : α} {y : β} (hx : B x c = true ∧ B x d = true) :
    ¬ (B r y = true ∧ B s y = true) := by
  intro hy
  rcases hx with ⟨hx1,hx2⟩
  rcases hy with ⟨hy1,hy2⟩
  have := identity_formula B h p x y
  cases hxy : B x y <;> simp [hxy,hx1,hx2,hy1,hy2,bit] at this

/-- Formula for the three-one triangular pivot. -/
theorem triangle_formula (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : TrianglePivot B r s c d) (x : α) (y : β) :
    bit (B x y) = bit (B x c)*bit (B s y) + bit (B x d)*bit (B r y) -
      bit (B x d)*bit (B s y) := by
  have hz := h r s x c d y
  rcases p with ⟨p1,p2,p3,p4⟩
  simp only [minor3,p1,p2,p3,p4,(show bit true = 1 from rfl),(show bit false = 0 from rfl),one_mul,zero_mul,sub_zero,zero_sub] at hz
  linear_combination -hz

/-- Without an identity pivot, the zero-one pattern is forbidden among rows
of a triangular pivot. -/
theorem triangle_row_no_zero_one (B : α → β → Bool)
    (h : ¬ ∃ r s c d, IdentityPivot B r s c d)
    {r s : α} {c d : β} (p : TrianglePivot B r s c d) (x : α) :
    ¬(B x c = false ∧ B x d = true) := by
  intro hx
  exact h ⟨s,x,c,d,p.2.2.1,p.2.2.2,hx.1,hx.2⟩

theorem triangle_col_no_zero_one (B : α → β → Bool)
    (h : ¬ ∃ r s c d, IdentityPivot B r s c d)
    {r s : α} {c d : β} (p : TrianglePivot B r s c d) (y : β) :
    ¬(B r y = false ∧ B s y = true) := by
  intro hy
  exact h ⟨r,s,d,y,p.2.1,hy.1,p.2.2.2,hy.2⟩

/-- When all two-by-two minors vanish, one nonzero entry determines the
entire matrix as the product of its row and column indicators. -/
theorem one_formula (B : α → β → Bool) (h : ∀ r s c d, minor2 B r s c d = 0)
    {r : α} {c : β} (p : B r c = true) (x : α) (y : β) :
    bit (B x y) = bit (B x c)*bit (B r y) := by
  have hz := h r x c y
  simp only [minor2,p,(show bit true = 1 from rfl),one_mul] at hz
  linear_combination hz


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

inductive Shape where
  | single | twoEdges | path4 | path5
  deriving DecidableEq

/-- Class 5 is isolated in every template. All classes below `active` are
used, and all classes between `active` and 5 are empty. -/
def Shape.active : Shape → ℕ
  | .single => 2
  | .twoEdges => 4
  | .path4 => 4
  | .path5 => 5

def Shape.adj (s : Shape) (i j : Fin 6) : Bool :=
  match s with
  | .single => decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  | .twoEdges => decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
                         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2))
  | .path4 => decide (i.val < 4 ∧ j.val < 4 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))
  | .path5 => decide (i.val < 5 ∧ j.val < 5 ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val))

lemma shape_comm : ∀ s : Shape, ∀ i j : Fin 6, s.adj i j = s.adj j i := by
  intro s
  cases s <;> decide

/-- The class associated with the two pivot bits of a row (false) or
column (true). Invalid patterns are isolated and are excluded separately. -/
def label (s : Shape) (col a b : Bool) : Fin 6 :=
  match s, col, a, b with
  | .single, false, true, _ => 0
  | .single, true, true, _ => 1
  | .twoEdges, false, true, false => 0
  | .twoEdges, false, false, true => 2
  | .twoEdges, true, true, false => 1
  | .twoEdges, true, false, true => 3
  | .path4, false, true, false => 0
  | .path4, false, true, true => 2
  | .path4, true, true, true => 1
  | .path4, true, true, false => 3
  | .path5, false, true, false => 0
  | .path5, false, true, true => 2
  | .path5, false, false, true => 4
  | .path5, true, true, false => 1
  | .path5, true, false, true => 3
  | _, _, _, _ => 5

private theorem label_allowed : ∀ (s : Shape) (col a b : Bool), (label s col a b).val < s.active ∨ label s col a b = 5 := by
  intro s
  cases s <;> decide
private theorem label_same_side : ∀ (s : Shape) (col a b c d : Bool), s.adj (label s col a b) (label s col c d) = false := by
  intro s
  cases s <;> decide

private theorem single_table : ∀ a c e : Bool, bit e = bit a*bit c →
    e = Shape.single.adj (label .single false a false) (label .single true c false) := by decide
private theorem separate_table : ∀ a b c d e : Bool, ¬(a = true ∧ b = true) →
    ¬(c = true ∧ d = true) → bit e = bit a*bit c + bit b*bit d →
    e = Shape.twoEdges.adj (label .twoEdges false a b) (label .twoEdges true c d) := by decide
private theorem p4_table : ∀ a b c d e : Bool, ¬(a = false ∧ b = true) →
    ¬(c = false ∧ d = true) → bit e = bit a*bit d + bit b*bit c - bit b*bit d →
    e = Shape.path4.adj (label .path4 false a b) (label .path4 true c d) := by decide
private theorem p5_table : ∀ a b c d e : Bool, ¬(c = true ∧ d = true) →
    bit e = bit a*bit c + bit b*bit d →
    e = Shape.path5.adj (label .path5 false a b) (label .path5 true c d) := by decide

variable {α β : Type*}

/-- A binary bipartite matrix is a blow-up of a template, with possible
isolated vertices, if each active class occurs and all entries agree. -/
def Represented (B : α → β → Bool) (s : Shape) : Prop :=
  ∃ f : α → Fin 6, ∃ g : β → Fin 6,
    (∀ x, (f x).val < s.active ∨ f x = 5) ∧
    (∀ y, (g y).val < s.active ∨ g y = 5) ∧
    (∀ x x', s.adj (f x) (f x') = false) ∧
    (∀ y y', s.adj (g y) (g y') = false) ∧
    (∀ x y, B x y = s.adj (f x) (g y)) ∧
    (∀ i : Fin 6, i.val < s.active → (∃ x, f x = i) ∨ (∃ y, g y = i))

private theorem repOfPatterns (B : α → β → Bool) (s : Shape)
    (row : α → Bool × Bool) (col : β → Bool × Bool)
    (hc : ∀ x y, B x y = s.adj (label s false (row x).1 (row x).2)
                                   (label s true (col y).1 (col y).2))
    (hcover : ∀ i : Fin 6, i.val < s.active →
      (∃ x, label s false (row x).1 (row x).2 = i) ∨
      (∃ y, label s true (col y).1 (col y).2 = i)) : Represented B s := by
  exact ⟨fun x => label s false (row x).1 (row x).2,
    fun y => label s true (col y).1 (col y).2,
    fun x => label_allowed _ _ _ _,fun y => label_allowed _ _ _ _,
    fun x x' => label_same_side _ _ _ _ _ _,fun y y' => label_same_side _ _ _ _ _ _,hc,hcover⟩

private theorem single_rep (B : α → β → Bool) (h : ∀ r s c d, minor2 B r s c d = 0)
    {r : α} {c : β} (hrc : B r c = true) : Represented B .single := by
  apply repOfPatterns B .single (fun x => (B x c,false)) (fun y => (B r y,false))
  · intro x y
    exact single_table _ _ _ (one_formula B h hrc x y)
  · intro i hi
    fin_cases i <;> norm_num [Shape.active] at hi
    · exact Or.inl ⟨r,by simp [label,hrc]⟩
    · exact Or.inr ⟨c,by simp [label,hrc]⟩

private theorem separate_rep (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : IdentityPivot B r s c d)
    (hr : ∀ x, ¬(B x c = true ∧ B x d = true))
    (hc : ∀ y, ¬(B r y = true ∧ B s y = true)) : Represented B .twoEdges := by
  apply repOfPatterns B .twoEdges (fun x => (B x c,B x d)) (fun y => (B r y,B s y))
  · intro x y
    exact separate_table _ _ _ _ _ (hr x) (hc y) (identity_formula B h p x y)
  · rcases p with ⟨p1,p2,p3,p4⟩
    intro i hi
    fin_cases i <;> norm_num [Shape.active] at hi
    · exact Or.inl ⟨r,by simp [label,p1,p2]⟩
    · exact Or.inr ⟨c,by simp [label,p1,p3]⟩
    · exact Or.inl ⟨s,by simp [label,p3,p4]⟩
    · exact Or.inr ⟨d,by simp [label,p2,p4]⟩

private theorem path4_rep (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : TrianglePivot B r s c d)
    (hi : ¬ ∃ r s c d, IdentityPivot B r s c d) : Represented B .path4 := by
  apply repOfPatterns B .path4 (fun x => (B x c,B x d)) (fun y => (B r y,B s y))
  · intro x y
    exact p4_table _ _ _ _ _ (triangle_row_no_zero_one B hi p x)
      (triangle_col_no_zero_one B hi p y) (triangle_formula B h p x y)
  · rcases p with ⟨p1,p2,p3,p4⟩
    intro i hi
    fin_cases i <;> norm_num [Shape.active] at hi
    · exact Or.inl ⟨s,by simp [label,p3,p4]⟩
    · exact Or.inr ⟨c,by simp [label,p1,p3]⟩
    · exact Or.inl ⟨r,by simp [label,p1,p2]⟩
    · exact Or.inr ⟨d,by simp [label,p2,p4]⟩

private theorem path5_rep (B : α → β → Bool) (h : ZeroThreeMinors B)
    {r s : α} {c d : β} (p : IdentityPivot B r s c d)
    (x : α) (hx : B x c = true ∧ B x d = true) : Represented B .path5 := by
  apply repOfPatterns B .path5 (fun x => (B x c,B x d)) (fun y => (B r y,B s y))
  · intro z y
    exact p5_table _ _ _ _ _ (identity_no_both_eleven B h p hx) (identity_formula B h p z y)
  · rcases p with ⟨p1,p2,p3,p4⟩
    intro i hi
    fin_cases i <;> norm_num [Shape.active] at hi
    · exact Or.inl ⟨r,by simp [label,p1,p2]⟩
    · exact Or.inr ⟨c,by simp [label,p1,p3]⟩
    · exact Or.inl ⟨x,by simp [label,hx.1,hx.2]⟩
    · exact Or.inr ⟨d,by simp [label,p2,p4]⟩
    · exact Or.inl ⟨s,by simp [label,p3,p4]⟩

private theorem zeroThreeMinors_swap (B : α → β → Bool) (h : ZeroThreeMinors B) :
    ZeroThreeMinors (fun y x => B x y) := by
  intro r s u c d v
  have hz := h c d v r s u
  unfold minor3 at hz ⊢
  dsimp
  linear_combination hz

private theorem represented_swap (B : α → β → Bool) (s : Shape)
    (h : Represented (fun y x => B x y) s) : Represented B s := by
  obtain ⟨f,g,hf,hg,hff,hgg,hcross,hcover⟩ := h
  refine ⟨g,f,hg,hf,hgg,hff,?_,?_⟩
  · intro x y
    exact (hcross y x).trans (shape_comm _ _ _)
  · intro i hi
    exact (hcover i hi).symm

/-- Binary matrices with no nonzero third minor, omitting the zero matrix,
are precisely blow-ups of one of four templates. This direction is all
that is needed for the spectral exclusion. -/
theorem classify (B : α → β → Bool) (h : ZeroThreeMinors B)
    (hnz : ∃ x y, B x y = true) : ∃ s : Shape, Represented B s := by
  classical
  by_cases hi : ∃ r s c d, IdentityPivot B r s c d
  · obtain ⟨r,s,c,d,p⟩ := hi
    by_cases hr : ∃ x, B x c = true ∧ B x d = true
    · obtain ⟨x,hx⟩ := hr
      exact ⟨.path5,path5_rep B h p x hx⟩
    by_cases hc : ∃ y, B r y = true ∧ B s y = true
    · obtain ⟨y,hy⟩ := hc
      have p' : IdentityPivot (fun y x => B x y) c d r s := ⟨p.1,p.2.2.1,p.2.1,p.2.2.2⟩
      exact ⟨.path5,represented_swap B _ (path5_rep _ (zeroThreeMinors_swap B h) p' y hy)⟩
    · exact ⟨.twoEdges,separate_rep B h p (fun x hx => hr ⟨x,hx⟩) (fun y hy => hc ⟨y,hy⟩)⟩
  by_cases hzero : ∀ r s c d, minor2 B r s c d = 0
  · obtain ⟨r,c,hrc⟩ := hnz
    exact ⟨.single,single_rep B hzero hrc⟩
  · push Not at hzero
    rcases pivot_dichotomy B hzero with hI | ⟨r,s,c,d,p⟩
    · exact (hi hI).elim
    · exact ⟨.path4,path4_rep B h p hi⟩


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

namespace D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

open Matrix

abbrev LeftSide {n : ℕ} (color : Fin n → Bool) := {i : Fin n // color i = false}
abbrev RightSide {n : ℕ} (color : Fin n → Bool) := {i : Fin n // color i = true}

noncomputable def biBlock {n : ℕ} (G : SimpleGraph (Fin n)) (color : Fin n → Bool)
    (x : LeftSide color) (y : RightSide color) : Bool :=
  @decide (G.Adj x.val y.val) (Classical.propDecidable _)

lemma cast_bit_block {n : ℕ} (G : SimpleGraph (Fin n)) (color : Fin n → Bool)
    (x : LeftSide color) (y : RightSide color) :
    (bit (biBlock G color x y) : ℝ) = realAdj G x.val y.val := by
  classical
  rw [realAdj_eq,SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj x.val y.val <;> simp [bit,biBlock,h]

private theorem minor3_cast_det {α β : Type*} (B : α → β → Bool)
    (r s u : α) (c d v : β) :
    (minor3 B r s u c d v : ℝ) =
      (Matrix.of (fun i j : Fin 3 => (bit (B (![r,s,u] i) (![c,d,v] j)) : ℝ))).det := by
  rw [Matrix.det_fin_three]
  simp [minor3]
  ring

/-- Rank at most four forces every three-by-three minor of the biadjacency
matrix to vanish: the corresponding permuted six-by-six submatrix is
block diagonal with the selected minor and its transpose. -/
theorem zeroThreeMinors_of_rank {n : ℕ} (G : SimpleGraph (Fin n)) (color : Fin n → Bool)
    (proper : ∀ {u v}, G.Adj u v → color u ≠ color v) (hrank : (realAdj G).rank ≤ 4) :
    ZeroThreeMinors (biBlock G color) := by
  classical
  intro r s u c d v
  let rows : Fin 3 → LeftSide color := ![r,s,u]
  let cols : Fin 3 → RightSide color := ![c,d,v]
  let f : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim (fun i => (rows i).val) (fun j => (cols j).val)
  let g : Fin 3 ⊕ Fin 3 → Fin n := Sum.elim (fun j => (cols j).val) (fun i => (rows i).val)
  let C : Matrix (Fin 3) (Fin 3) ℝ := (realAdj G).submatrix (fun i => (rows i).val) (fun j => (cols j).val)
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (realAdj G).submatrix f g
  have hsame : ∀ a b : Fin n, color a = color b → realAdj G a b = 0 := by
    intro a b he
    have hn : ¬G.Adj a b := fun ha => proper ha he
    simp [realAdj_eq,SimpleGraph.adjMatrix_apply,hn]
  have hsymm (a b : Fin n) : realAdj G a b = realAdj G b a := by
    rw [realAdj_eq,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply,G.adj_comm]
  have hM : M = Matrix.fromBlocks C 0 0 Cᵀ := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => simpa [M,f,g] using (hsame (rows i).val (rows j).val
          ((rows i).property.trans (rows j).property.symm))
    | inr i =>
      cases j with
      | inl j => simpa [M,f,g] using (hsame (cols i).val (cols j).val
          ((cols i).property.trans (cols j).property.symm))
      | inr j => simpa [M,C,f,g] using hsymm (cols i).val (rows j).val
  have hmr := (Matrix.rank_submatrix_le (realAdj G) f g).trans hrank
  have hd : C.det = 0 := by
    by_contra hnz
    have hdet : M.det ≠ 0 := by
      rw [hM,Matrix.det_fromBlocks_zero₂₁,Matrix.det_transpose]
      exact mul_ne_zero hnz hnz
    have hfull := Matrix.rank_of_det_ne_zero hdet
    change M.rank ≤ 4 at hmr
    norm_num at hfull
    omega
  have heq : C = Matrix.of (fun i j : Fin 3 =>
      (bit (biBlock G color (rows i) (cols j)) : ℝ)) := by
    ext i j
    exact (cast_bit_block G color (rows i) (cols j)).symm
  have hminor : (minor3 (biBlock G color) r s u c d v : ℝ) = C.det := by
    rw [minor3_cast_det,heq]
  exact_mod_cast hminor.trans hd


end D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
