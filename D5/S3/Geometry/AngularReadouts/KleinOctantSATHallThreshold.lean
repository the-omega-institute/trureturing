/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over the rationals the sum of all bounded Hall rectangle penalties is a signed polynomial that splits across every partition of the cells. On binary matrices its strict positivity detects exactly the absence of the selected obstructions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRectangles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATMultipleCutBudget
open KleinOctantSATHallRectangles KleinOctantSATMatchingCutSignature
open scoped Classical
variable {n k : ℕ}

def bank (n k : ℕ) := univ.filter fun r : Rect n => r.1.card+r.2.card=n+1 ∧ radius r≤k

def cells (r : Rect n) := r.1 ×ˢ r.2
def bit (x : Bits n) (p : Cell n) : ℚ := if x p then 1 else 0

noncomputable def polynomial (B : Finset (Rect n)) : MvPolynomial (Cell n) ℚ :=
  1-∑ r ∈ B,∏ p ∈ cells r,(1-X p)

noncomputable def left (Q : Finset (Cell n)) (a : ↥Q → ℚ) (r : Rect n) : ℚ :=
  -∏ p ∈ cells r,if h : p∈Q then 1-a ⟨p,h⟩ else 1

noncomputable def right (Q : Finset (Cell n)) (b : {p : Cell n // p∉Q} → ℚ) (r : Rect n) : ℚ :=
  ∏ p ∈ cells r,if h : p∈Q then 1 else 1-b ⟨p,h⟩

theorem separated (B : Finset (Rect n)) (Q : Finset (Cell n)) (v : Cell n → ℚ) :
    aeval v (polynomial B)=1+∑ r ∈ B,left Q (fun p => v p) r*right Q (fun p => v p) r := by
  simp only [polynomial,map_sub,map_one,map_sum,map_prod,aeval_X]
  rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [left,right,neg_mul,←Finset.prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p _
  by_cases h : p∈Q <;> simp [h,sub_eq_add_neg]

private theorem value (x : Bits n) (r : Rect n) :
    (∏ p ∈ cells r,(1-bit x p))=if Blank x r then 1 else 0 := by
  classical
  by_cases h : Blank x r
  · rw [ite_eq_left h]
    apply prod_eq_one
    rintro ⟨i,j⟩ yes
    obtain ⟨hi,hj⟩ := mem_product.mp yes
    simp [bit,h i hi j hj]
  · rw [ite_eq_right h]
    unfold Blank at h
    push Not at h
    obtain ⟨i,hi,j,hj,nz⟩ := h
    apply prod_eq_zero (mem_product.mpr ⟨hi,hj⟩ : (i,j)∈cells r)
    have yes : x (i,j)=true := by cases eq : x (i,j) <;> simp_all
    simp [bit,yes]

theorem counts (B : Finset (Rect n)) (x : Bits n) :
    aeval (bit x) (polynomial B)=1-((B.filter (Blank x)).card:ℚ) := by
  simp only [polynomial,map_sub,map_one,map_sum,map_prod,aeval_X,value]
  rw [←Finset.sum_filter]
  simp

theorem positive (k : ℕ) (x : Bits n) :
    0<aeval (bit x) (polynomial (bank n k)) ↔ Passes k x := by
  rw [counts,sub_pos,← Nat.cast_one (R:=ℚ),Nat.cast_lt,Nat.lt_one_iff,card_eq_zero,filter_eq_empty_iff]
  simp [bank,Passes,Boundary]

theorem complete (n k : ℕ) :
    (∀ x : Bits n,0<aeval (bit x) (polynomial (bank n k)) ↔ Matches x) ↔ n≤2*k := by
  simpa only [positive] using dimension n k

/-- Every boundary rectangle is individually necessary in this explicit bank. -/
theorem indispensable (B : Finset (Rect n)) (sub : B⊆bank n k) {r : Rect n}
    (hr : r∈bank n k) (miss : r∉B) :
    aeval (bit (hole r)) (polynomial B)=1 ∧ aeval (bit (hole r)) (polynomial (bank n k))=0 := by
  classical
  have br := (mem_filter.mp hr).2.1
  have one : (bank n k).filter (Blank (hole r))={r} := by
    ext s
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨h,z⟩
      exact (unique_hole br (mem_filter.mp h).2.1).mp z
    · rintro rfl
      exact ⟨hr,(unique_hole br br).mpr rfl⟩
  have none : B.filter (Blank (hole r))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro s hs z
    exact miss (((unique_hole br (mem_filter.mp (sub hs)).2.1).mp z) ▸ hs)
  rw [counts,counts,one,none]
  simp


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold
