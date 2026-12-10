/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallImplications
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallImplications
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full Hall polynomial on a paired matrix evaluates a weighted sum over all closed subsets of a directed graph. Sentinel row and column entries supply the two unary weights, and the sentinel intersection supplies a global factor. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPairedBoundary

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallImplications
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallThreshold KleinOctantSATHallPairedBoundary
variable {k : ℕ}
abbrev Arcs (k : ℕ) := Fin k → Fin k → Bool
def Closed (E : Arcs k) (s : Finset (Fin k)) := ∀ i∈s, ∀ j∈sᶜ, E i j=false

def factor (E : Arcs k) (yes no : Fin k → ℚ) (g : ℚ) (i j : Fin (k+1)) : ℚ :=
  Fin.cases (Fin.cases g no j) (fun a => Fin.cases (yes a) (fun b =>
    if a=b ∨ E a b=true then 0 else 1) j) i

def matrix (E : Arcs k) (yes no : Fin k → ℚ) (g : ℚ) (p : Cell (k+1)) :=
  1-factor E yes no g p.1 p.2

private theorem side_prod {R : Type*} [CommMonoid R] (s : Finset (Fin k)) (f : Fin (k+1) → R) :
    ∏ j ∈ side s,f j = f 0 * ∏ j ∈ s,f j.succ := by
  rw [side,prod_insert,prod_map]
  · rfl
  · simp [Fin.coe_succEmb]

open scoped Classical in
private theorem cross (E : Arcs k) (s : Finset (Fin k)) :
    (∏ i ∈ s,∏ j ∈ sᶜ,if i=j ∨ E i j=true then (0:ℚ) else 1) =
    if Closed E s then 1 else 0 := by
  classical
  by_cases h : Closed E s
  · rw [ite_eq_left h]
    apply prod_eq_one
    intro i hi
    apply prod_eq_one
    intro j hj
    have ne : i≠j := fun e => (mem_compl.mp hj) (e ▸ hi)
    simp [ne,h i hi j hj]
  · rw [ite_eq_right h]
    unfold Closed at h
    push Not at h
    obtain ⟨i,hi,j,hj,yes⟩ := h
    apply prod_eq_zero hi
    apply prod_eq_zero hj
    simp [Bool.eq_true_of_not_eq_false yes]

open scoped Classical in
theorem evaluate (E : Arcs k) (yes no : Fin k → ℚ) (g : ℚ) :
    aeval (matrix E yes no g) (polynomial (bank (k+1) (k+1))) =
    1-g*∑ s : Finset (Fin k),if Closed E s then
      (∏ i ∈ s,yes i)*(∏ j ∈ sᶜ,no j) else 0 := by
  classical
  simp only [polynomial,map_sub,map_one,map_sum,map_prod,aeval_X,matrix,sub_sub_cancel]
  let term (r : KleinOctantSATHallRectangles.Rect (k+1)) := ∏ p ∈ cells r,factor E yes no g p.1 p.2
  change 1-∑ r ∈ bank (k+1) (k+1),term r=_
  have kill (r) (_ : r∈bank (k+1) (k+1)) (h : ¬Avoids r) : term r=0 := by
    unfold Avoids at h
    push Not at h
    obtain ⟨i,hr,hc⟩ := h
    apply prod_eq_zero (show (i.succ,i.succ)∈cells r from mem_product.mpr ⟨hr,hc⟩)
    simp [factor]
  rw [sum_rectangles term kill,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [term,cells,rectangle,Finset.prod_product,side_prod,factor,Fin.cases_zero,Fin.cases_succ,prod_mul_distrib]
  rw [cross]
  split <;> ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallImplications
