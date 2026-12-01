/- GID: D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph
   mirror-E: none(waiver:noncomputational)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Eval.Defs, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Bipartite]
   utility: none
   digest: The signed five-color prism has the Adinkra square law and integral Smith factors one and twenty. -/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# The five-color Adinkra prism on the signed four-color K₄,₄

The underlying graph is Example 6 of Iga–Klivans–Kostiuk–Yuen,
*Eigenvalues and Critical Groups of Adinkras*, arXiv:2202.02821v1.
Color 4 is the distinguished prism matching in the deformation of §6.2.
-/

open Matrix
open scoped BigOperators Polynomial

namespace AdinkraPrismGraph

/-- Each layer is a K₄,₄. Labels 0–3 are on one side and 4–7 on the other. -/
abbrev Base := Fin 8
abbrev Vertex := Sum Base Base
abbrev Color := Fin 5

def prismColor : Color := Fin.last 4

/-- The four horizontal colors are the bitwise differences of the two-bit labels. -/
def step (c : Color) (v : Vertex) : Vertex :=
  if c = prismColor then v.swap else
    v.map (· ^^^ Fin.ofNat 8 (4 + c.val)) (· ^^^ Fin.ofNat 8 (4 + c.val))

def H : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,  1,  1,  1;
     1, -1,  1, -1;
     1, -1, -1,  1;
     1,  1, -1, -1]

def side (i : Base) : Bool := decide (4 ≤ i.val)

def label (i : Base) : Fin 4 := Fin.ofNat 4 i.val

/-- Signed adjacency of the eight-vertex base in the order given by `Base`. -/
def A : Matrix Base Base ℤ := of fun i j =>
  if side i = side j then 0 else
    if side i then H (label j) (label i) else H (label i) (label j)

/-- Matching edges are positive. The second layer reverses all horizontal signs. -/
def sign (c : Color) (v : Vertex) : ℤ :=
  if c = prismColor then 1 else
    match v, step c v with
    | .inl i, .inl j => A i j
    | .inr i, .inr j => -A i j
    | _, _ => 0

/-- The two heights encode parity of the base side and prism layer. -/
def height : Vertex → ℤ
  | .inl i => if side i then 1 else 0
  | .inr i => if side i then 0 else 1

private theorem step_involutive : ∀ c v, step c (step c v) = v := by decide

private theorem step_ne : ∀ c v, step c v ≠ v := by decide

private theorem step_color_injective : ∀ v c d, step c v = step d v → c = d := by decide

private theorem step_commute : ∀ c d v, step c (step d v) = step d (step c v) := by decide

private theorem sign_reverse : ∀ c v, sign c (step c v) = sign c v := by decide

private theorem sign_values : ∀ c v, sign c v = 1 ∨ sign c v = -1 := by decide

private theorem height_step : ∀ c v, |height (step c v) - height v| = 1 := by decide

def graph : SimpleGraph Vertex where
  Adj v w := ∃ c : Color, step c v = w
  symm := ⟨by
    rintro v _ ⟨c, rfl⟩
    exact ⟨c, step_involutive c v⟩⟩
  loopless := ⟨by
    rintro v ⟨c, h⟩
    exact step_ne c v h⟩

private theorem unique_color {v w : Vertex} (h : graph.Adj v w) :
    ∃! c : Color, step c v = w := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc, fun d hd => step_color_injective v d c (hd.trans hc.symm)⟩

private theorem reachable_step (c : Color) (v : Vertex) : graph.Reachable v (step c v) :=
  (show graph.Adj v (step c v) from ⟨c, rfl⟩).reachable

private def root : Vertex := .inl 0

private def horizontalStart (i : Base) : Vertex :=
  if side i then root else step 0 root

private def labelColor (i : Base) : Color := (label i).castSucc

/-- The endpoint of the horizontal route from the base vertex to index `i`. -/
def rootRoute (i : Base) : Vertex := step (labelColor i) (horizontalStart i)

private theorem root_route : ∀ i, rootRoute i = .inl i := by
  decide

/-- The prism is connected, with a specified route to each vertex of the first layer. -/
theorem connected : graph.Connected ∧ (∀ i, rootRoute i = .inl i) := by
  refine ⟨?_, root_route⟩
  have lower (i : Base) : graph.Reachable root (.inl i) := by
    rw [← root_route i]
    change graph.Reachable root (step (labelColor i) (horizontalStart i))
    apply SimpleGraph.Reachable.trans _ (reachable_step _ _)
    unfold horizontalStart
    split
    · exact SimpleGraph.Reachable.refl _
    · exact reachable_step _ _
  have toVertex (v : Vertex) : graph.Reachable root v := by
    cases v with
    | inl i => exact lower i
    | inr i =>
      exact (lower i).trans (reachable_step prismColor (.inl i))
  exact { preconnected := fun v w => (toVertex v).symm.trans (toVertex w)
          nonempty := ⟨root⟩ }

private def bipartition : Vertex → Fin 2
  | .inl i => if side i then 1 else 0
  | .inr i => if side i then 0 else 1

private theorem bipartition_step : ∀ c v, bipartition v ≠ bipartition (step c v) := by
  decide

private theorem bipartite : graph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk bipartition (by
    rintro v _ ⟨c, rfl⟩
    exact bipartition_step c v)⟩

/-- In cyclic order, the vertices visited by alternating colors `c` and `d`. -/
def alternatingSquare {W K : Type*} (neighbor : K → W → W)
    (c d : K) (v : W) : Fin 4 → W :=
  ![v, neighbor c v, neighbor d (neighbor c v), neighbor d v]

abbrev square := alternatingSquare step

private theorem square_vertices_distinct :
    ∀ c d v i j, c ≠ d → square c d v i = square c d v j → i = j := by
  decide

private theorem square_closes (c d : Color) (v : Vertex) :
    step c (step d (step c v)) = step d v := by
  rw [step_commute c d, step_involutive]

private theorem square_sign : ∀ c d v, c ≠ d →
    sign c v * sign d (step c v) * sign c (step d (step c v)) * sign d (step d v) = -1 := by
  decide

/-- Number of negative edges along the alternating closed walk. -/
def dashCount (c d : Color) (v : Vertex) : ℕ :=
  (if sign c v = -1 then 1 else 0) +
  (if sign d (step c v) = -1 then 1 else 0) +
  (if sign c (step d (step c v)) = -1 then 1 else 0) +
  (if sign d (step d v) = -1 then 1 else 0)

/-- Each two-color square has one or three dashed edges. -/
theorem square_dash_count (c d : Color) (v : Vertex) (h : c ≠ d) :
    dashCount c d v = 1 ∨ dashCount c d v = 3 := by
  have hsign := square_sign c d v h
  unfold dashCount
  rcases sign_values c v with h₁ | h₁ <;>
    rcases sign_values d (step c v) with h₂ | h₂ <;>
    rcases sign_values c (step d (step c v)) with h₃ | h₃ <;>
    rcases sign_values d (step d v) with h₄ | h₄ <;>
    norm_num [h₁, h₂, h₃, h₄] at hsign <;> norm_num [h₁, h₂, h₃, h₄]

/-- Definition 3 in matching form. Each pair of distinct colors
closes an alternating square and exhausts the incident edges of those colors
at its four distinct vertices. -/
structure IsAdinkra {W : Type*} [Fintype W] {N : ℕ}
    (graph : SimpleGraph W) (step : Fin N → W → W) (sign : Fin N → W → ℤ)
    (height : W → ℤ) : Prop where
  colorsPos : 0 < N
  nonempty : Nonempty W
  bipartite : graph.IsBipartite
  matching : ∀ c v, step c (step c v) = v
  loopless : ∀ c v, step c v ≠ v
  adj_iff : ∀ v w, graph.Adj v w ↔ ∃ c, step c v = w
  uniqueColor : ∀ v w, graph.Adj v w → ∃! c, step c v = w
  symmetricSign : ∀ c v, sign c (step c v) = sign c v
  signUnit : ∀ c v, sign c v = 1 ∨ sign c v = -1
  squareDistinct : ∀ c d v, c ≠ d → Function.Injective (alternatingSquare step c d v)
  squareCloses : ∀ c d v, step c (step d (step c v)) = step d v
  oddDash : ∀ c d v, c ≠ d →
    sign c v * sign d (step c v) * sign c (step d (step c v)) * sign d (step d v) = -1
  heightStep : ∀ c v, |height (step c v) - height v| = 1

theorem isAdinkra : IsAdinkra graph step sign height where
  colorsPos := by decide
  nonempty := ⟨root⟩
  bipartite := bipartite
  matching := step_involutive
  loopless := step_ne
  adj_iff := fun _ _ => Iff.rfl
  uniqueColor := fun _ _ => unique_color
  symmetricSign := sign_reverse
  signUnit := sign_values
  squareDistinct := fun c d v h _ _ => square_vertices_distinct c d v _ _ h
  squareCloses := square_closes
  oddDash := square_sign
  heightStep := height_step

def bicolorGraph (c d : Color) : SimpleGraph Vertex where
  Adj v w := step c v = w ∨ step d v = w
  symm := ⟨by
    intro v w h
    rcases h with h | h
    · subst w
      exact Or.inl (step_involutive c v)
    · subst w
      exact Or.inr (step_involutive d v)⟩
  loopless := ⟨fun v => not_or.mpr ⟨step_ne c v, step_ne d v⟩⟩

private theorem square_preserved : ∀ c d v i,
    (∃ j, square c d v j = step c (square c d v i)) ∧
    (∃ j, square c d v j = step d (square c d v i)) := by
  decide

/-- The two-color component of `v` has precisely the vertices of its alternating square. -/
theorem bicolor_reachable_iff (c d : Color) (v w : Vertex) :
    (bicolorGraph c d).Reachable v w ↔ ∃ i : Fin 4, square c d v i = w := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ adj ih =>
      obtain ⟨i, rfl⟩ := ih
      rcases adj with h | h
      · rw [← h]
        exact (square_preserved c d v i).1
      · rw [← h]
        exact (square_preserved c d v i).2
  · rintro ⟨i, rfl⟩
    have hc (u : Vertex) : (bicolorGraph c d).Reachable u (step c u) :=
      (show (bicolorGraph c d).Adj u (step c u) from Or.inl rfl).reachable
    have hd (u : Vertex) : (bicolorGraph c d).Reachable u (step d u) :=
      (show (bicolorGraph c d).Adj u (step d u) from Or.inr rfl).reachable
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact hc v
    · exact (hc v).trans (hd (step c v))
    · exact hd v

def colorAdj (c : Color) : Matrix Vertex Vertex ℤ := of fun v w =>
  if step c v = w then sign c v else 0

def horizontalAdj : Matrix Vertex Vertex ℤ := fromBlocks A 0 0 (-A)

def matchingAdj : Matrix Vertex Vertex ℤ := fromBlocks 0 1 1 0

private theorem horizontalAdj_eq : horizontalAdj = ∑ c : Fin 4, colorAdj c.castSucc := by
  apply Matrix.ext
  have entries : ∀ i j : Vertex,
      horizontalAdj i j - (∑ c : Fin 4, colorAdj c.castSucc) i j = (0 : ℤ) := by
    decide
  exact fun i j => sub_eq_zero.mp (entries i j)

private theorem matchingAdj_eq : matchingAdj = colorAdj prismColor := by
  ext v w
  cases v <;> cases w <;> simp [matchingAdj, colorAdj, step, sign, one_apply, eq_comm]

def C : Matrix Vertex Vertex ℤ := fromBlocks A 1 1 (-A)

theorem C_eq_sum : C = ∑ c : Color, colorAdj c := by
  rw [Fin.sum_univ_castSucc, ← horizontalAdj_eq,
    show (Fin.last 4 : Color) = prismColor from rfl, ← matchingAdj_eq]
  simp [C, horizontalAdj, matchingAdj, fromBlocks_add]

theorem A_eq_blocks :
    A = Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 H Hᵀ 0) := by
  apply Matrix.ext
  have entries : ∀ i j : Base,
      A i j - (Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 H Hᵀ 0)) i j =
        (0 : ℤ) := by
    decide
  exact fun i j => sub_eq_zero.mp (entries i j)

private theorem A_sq : A * A = (4 : Matrix Base Base ℤ) := by
  apply Matrix.ext
  have entries : ∀ i j : Base, (A * A) i j - (4 : Matrix Base Base ℤ) i j = (0 : ℤ) := by
    decide
  exact fun i j => sub_eq_zero.mp (entries i j)

def P : Matrix Base Base ℤ := 5 - A

def Q : Matrix Base Base ℤ := 5 + A

private theorem P_mul_Q : P * Q = 21 := by
  unfold P Q
  noncomm_ring [A_sq]
  norm_num

/-- Integer signed Laplacian of the prism. -/
def L : Matrix Vertex Vertex ℤ := fromBlocks P (-1) (-1) Q

theorem L_eq : L = 5 - C := by
  ext i j
  cases i <;> cases j <;> simp [L, P, Q, C, ofNat_apply, Matrix.sub_apply, one_apply]

/-- Row operations for the integral Smith form. -/
def U : Matrix Vertex Vertex ℤ := fromBlocks 0 (-1) 1 P

def Uinv : Matrix Vertex Vertex ℤ := fromBlocks P 1 (-1) 0

/-- Column operations for the integral Smith form. -/
def V : Matrix Vertex Vertex ℤ := fromBlocks 1 Q 0 1

def Vinv : Matrix Vertex Vertex ℤ := fromBlocks 1 (-Q) 0 1

private theorem U_mul_Uinv : U * Uinv = 1 := by
  simp [U, Uinv, fromBlocks_multiply, fromBlocks_one]

private theorem V_mul_Vinv : V * Vinv = 1 := by
  simp [V, Vinv, fromBlocks_multiply, fromBlocks_one]

def smithFactors : Vertex → ℤ := Sum.elim (fun _ => 1) (fun _ => 20)

def vertexOrder : Vertex ≃ Fin 16 := finSumFinEquiv

private theorem smithFactors_chain : ∀ i j : Fin 16, i ≤ j →
    smithFactors (vertexOrder.symm i) ∣ smithFactors (vertexOrder.symm j) := by
  decide

private theorem integral_smith_reduction : U * L * V = diagonal smithFactors := by
  have step₁ : U * L = fromBlocks 1 (-Q) 0 20 := by
    simp [U, L, fromBlocks_multiply, P_mul_Q]
    norm_num
  rw [step₁, V, fromBlocks_multiply]
  simp only [one_mul, zero_add, zero_mul, add_neg_cancel, mul_one]
  ext i j
  cases i <;> cases j <;> simp [smithFactors, diagonal_apply, one_apply, ofNat_apply]

theorem integerSmith :
    IsUnit U.det ∧ IsUnit V.det ∧ U * L * V = diagonal smithFactors ∧
      ∀ i j : Fin 16, i ≤ j → smithFactors (vertexOrder.symm i) ∣ smithFactors (vertexOrder.symm j) :=
  ⟨isUnit_det_of_right_inverse U_mul_Uinv, isUnit_det_of_right_inverse V_mul_Vinv,
    integral_smith_reduction, smithFactors_chain⟩

/-- Polynomial Laplacian with the fifth color as the distinguished matching. -/
noncomputable def M : Matrix Vertex Vertex ℤ[X] :=
  let a := A.map Polynomial.C
  let u := (Polynomial.X + 4 : ℤ[X]) • (1 : Matrix Base Base ℤ[X])
  let x := (Polynomial.X : ℤ[X]) • (1 : Matrix Base Base ℤ[X])
  fromBlocks (u - a) (-x) (-x) (u + a)

theorem M_eq :
    M = (Polynomial.X + 4 : ℤ[X]) • (1 : Matrix Vertex Vertex ℤ[X]) -
      ((Polynomial.X : ℤ[X]) • (colorAdj prismColor).map Polynomial.C +
        (∑ c : Fin 4, colorAdj c.castSucc).map Polynomial.C) := by
  rw [← horizontalAdj_eq, ← matchingAdj_eq]
  ext i j
  cases i <;> cases j <;>
    simp [M, horizontalAdj, matchingAdj, fromBlocks_map, Matrix.sub_apply, Matrix.add_apply, one_apply,
      map_apply]

end AdinkraPrismGraph
