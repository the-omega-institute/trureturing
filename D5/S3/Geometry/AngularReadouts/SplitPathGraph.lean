/- GID: D5/S3/Geometry/AngularReadouts/SplitPathGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SplitPathGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The completed alternating paths for a square matrix define a simple cubic graph with globally compatible wall roles. -/
import D5.S3.Geometry.AngularReadouts.BrightCapMatching
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace D5.S3.Geometry.AngularReadouts.SplitPathGraph
open BrightCapMatching SimpleGraph
set_option autoImplicit false

/-- Matrix order is m+2. A position on a row or column path is a terminal
    or the gap between two consecutive terminals. -/
abbrev Position (m : ℕ) := Fin (m+2) ⊕ Fin (m+1)
abbrev Vertex (m : ℕ) := Bool × Fin (m+2) × Position m

variable {m : ℕ}

private def across (b : Bool) (i : Fin (m+2)) : Fin (m+2) :=
  if b then (finRotate (m+2)).symm i else finRotate (m+2) i

private theorem across_back (b : Bool) (i : Fin (m+2)) :
    across (!b) (across b i) = i := by cases b <;> simp [across]

private theorem rotate_ne (i : Fin (m+2)) : finRotate (m+2) i ≠ i := by
  rw [finRotate_apply]
  simp

private theorem across_ne (b : Bool) (i : Fin (m+2)) : across b i ≠ i := by
  cases b
  · exact rotate_ne i
  · change (finRotate (m+2)).symm i ≠ i
    intro eq
    exact rotate_ne i ((congrArg (finRotate (m+2)) eq).symm.trans (Equiv.apply_symm_apply _ _))

/-- At a terminal the first leg points toward the preceding gap; at the
    left endpoint it uses the cyclic completion to the other side. -/
def firstLeg : Vertex m → Vertex m
  | (b,i,.inl j) =>
    if h : j.val = 0 then (!b,across b i,.inl j)
    else (b,i,.inr ⟨j.val-1, by omega⟩)
  | (b,i,.inr k) => (b,i,.inl k.succ)

/-- The second leg uses the following gap or the right endpoint completion. -/
def secondLeg : Vertex m → Vertex m
  | (b,i,.inl j) =>
    if h : j.val < m+1 then (b,i,.inr ⟨j.val,h⟩)
    else (!b,across b i,.inl j)
  | (b,i,.inr k) => (b,i,.inl k.castSucc)

/-- The opposite wall is a matrix edge at a terminal and a completion edge at a gap. -/
def opposite : Vertex m → Vertex m
  | (b,i,.inl j) => (!b,j,.inl i)
  | (b,i,.inr k) => (!b,i,.inr k)

private theorem first_back : Function.Involutive (@firstLeg m) := by
  rintro ⟨b,i,j|k⟩
  · by_cases h : j.val = 0
    · simp [firstLeg,h,across_back]
    · simp [firstLeg,h,Fin.ext_iff]
      omega
  · change firstLeg (b,i,Sum.inl k.succ) = _
    simp [firstLeg]

private theorem second_back : Function.Involutive (@secondLeg m) := by
  rintro ⟨b,i,j|k⟩
  · by_cases h : j.val < m+1 <;> simp [secondLeg,h,across_back]
  · simp [secondLeg,k.isLt]

private theorem opposite_back : Function.Involutive (@opposite m) := by
  rintro ⟨b,i,j|k⟩ <;> simp [opposite]

private theorem legs_ne (v : Vertex m) : firstLeg v ≠ secondLeg v := by
  rcases v with ⟨b,i,j|k⟩
  · by_cases h : j.val = 0
    · simp [firstLeg,secondLeg,h]
    · by_cases t : j.val < m+1 <;> simp [firstLeg,secondLeg,h,t,Fin.ext_iff]
      omega
  · simp [firstLeg,secondLeg,Fin.ext_iff]

private theorem first_ne_opposite (v : Vertex m) : firstLeg v ≠ opposite v := by
  rcases v with ⟨b,i,j|k⟩
  · by_cases h : j.val = 0 <;> simp [firstLeg,opposite,h]
    intro hij hji
    exact across_ne b i (hij.trans hji)
  · simp [firstLeg,opposite]

private theorem second_ne_opposite (v : Vertex m) : secondLeg v ≠ opposite v := by
  rcases v with ⟨b,i,j|k⟩
  · by_cases h : j.val < m+1 <;> simp [secondLeg,opposite,h]
    intro hij hji
    exact across_ne b i (hij.trans hji)
  · simp [secondLeg,opposite]

def neighbor (v : Vertex m) : Fin 3 → Vertex m := ![firstLeg v,secondLeg v,opposite v]

theorem neighbor_injective (v : Vertex m) : Function.Injective (neighbor v) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;>
    simp_all [neighbor, legs_ne v,first_ne_opposite v,second_ne_opposite v,
      (legs_ne v).symm,(first_ne_opposite v).symm,(second_ne_opposite v).symm]

theorem neighbor_back (v : Vertex m) (i : Fin 3) :
    neighbor (neighbor v i) i = v := by
  fin_cases i
  · exact first_back v
  · exact second_back v
  · exact opposite_back v

private theorem no_loop (v : Vertex m) (i : Fin 3) : neighbor v i ≠ v := by
  rcases v with ⟨b,a,j|k⟩ <;> fin_cases i <;> cases b <;>
    simp [neighbor,firstLeg,secondLeg,opposite] <;> split <;> simp

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj v w := ∃ i : Fin 3, neighbor v i = w
  symm := ⟨by rintro v w ⟨i,rfl⟩; exact ⟨i,neighbor_back v i⟩⟩
  loopless := ⟨by rintro v ⟨i,eq⟩; exact no_loop v i eq⟩

private def isOpposite (v w : Vertex m) : Bool := decide (opposite v = w)

private theorem isOpposite_symm (v w : Vertex m) : isOpposite v w = isOpposite w v := by
  exact decide_eq_decide.mpr ⟨fun h => h ▸ opposite_back v,
    fun h => h ▸ opposite_back w⟩

/-- Both endpoints use the same opposite-wall bit on their common edge. -/
noncomputable def layout (m : ℕ) : Layout (graph m) where
  frame v := Equiv.ofBijective (fun i : Fin 3 => (⟨neighbor v i,i,rfl⟩ : (graph m).neighborSet v)) <| by
    constructor
    · intro i j h
      exact neighbor_injective v (congrArg Subtype.val h)
    · rintro ⟨w,i,rfl⟩
      exact ⟨i,rfl⟩
  low e := Sym2.lift ⟨isOpposite,isOpposite_symm⟩ e.val
  role v i := by
    change isOpposite v (neighbor v i) = decide (i = 2)
    fin_cases i <;> simp [isOpposite,neighbor,Ne.symm (first_ne_opposite v),
      Ne.symm (second_ne_opposite v)]

/-- The two parts are the row terminals together with the column gaps, and their complement. -/
def color : Vertex m → Bool
  | (b,_,.inl _) => b
  | (b,_,.inr _) => !b

theorem color_flip {v w : Vertex m} (e : (graph m).Adj v w) : color w = !(color v) := by
  obtain ⟨i,rfl⟩ := e
  rcases v with ⟨b,a,j|k⟩
  · by_cases h : j.val = 0 <;> by_cases t : j.val < m+1 <;> fin_cases i <;>
      simp [neighbor,firstLeg,secondLeg,opposite,h,t,color]
  · fin_cases i <;> simp [neighbor,firstLeg,secondLeg,opposite,color]

theorem vertex_count (m : ℕ) :
    Fintype.card (Vertex m) = 2 * (m+2) * (2*m+3) := by
  simp [Vertex, Position, Fintype.card_prod, Fintype.card_sum]
  ring

open scoped Classical in
theorem edge_count (m : ℕ) : (graph m).edgeFinset.card = 3 * (m+2) * (2*m+3) := by
  have degree (v : Vertex m) : (graph m).degree v = 3 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_fin 3]
    exact Fintype.card_congr ((layout m).frame v).symm
  have twice := (graph m).sum_degrees_eq_twice_card_edges
  simp only [degree, Finset.sum_const, Finset.card_univ, smul_eq_mul, vertex_count] at twice
  nlinarith

end D5.S3.Geometry.AngularReadouts.SplitPathGraph
