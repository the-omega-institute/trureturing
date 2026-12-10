/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallWeightedCNF
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallWeightedCNF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One full Hall polynomial computes the rational literal-weighted model sum for any finite CNF. Each satisfying Boolean assignment contributes the product of its chosen literal weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedClauses
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedCNF
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATHallWeightedClauses KleinOctantSATHallCNF
open KleinOctantSATHallSignedClauses KleinOctantSATHallThreshold
open scoped Classical
variable {n : ℕ}

def literalWeight (w : Fin n → Bool → ℚ) (j : Fin (n+n)) : ℚ :=
  Sum.elim (fun i => w i true) (fun i => w i false) (finSumFinEquiv.symm j)

def encoded (F : Std.Sat.CNF (Fin n)) (w : Fin n → Bool → ℚ) (g : ℚ) :=
  weighted (positive F) pair (literalWeight w) g

private def choice (a : Fin n → Bool) : Fin n ↪ Fin (n+n) where
  toFun i := label i (a i)
  inj' i j eq := by
    have proj (t : Fin n) (b : Bool) :
        Sum.elim id id (finSumFinEquiv.symm (label t b))=t := by cases b <;> simp only [label,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq]
    exact (proj i _).symm.trans ((congrArg (fun u => Sum.elim id id (finSumFinEquiv.symm u)) eq).trans (proj j _))

private theorem chosen (w : Fin n → Bool → ℚ) (a : Fin n → Bool) :
    (∏ j ∈ states a,literalWeight w j) = ∏ i,w i (a i) := by
  have sites : states a=univ.map (choice a) := by
    ext j
    constructor
    · intro h
      obtain ⟨(i|i),rfl⟩ := finSumFinEquiv.surjective j
      · have e := (truth a i true).mp h
        exact mem_map.mpr ⟨i,mem_univ _,by simp [choice,e,label]⟩
      · have e := (truth a i false).mp h
        exact mem_map.mpr ⟨i,mem_univ _,by simp [choice,e,label]⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (truth a i (a i)).mpr rfl
  rw [sites,prod_map]
  apply prod_congr rfl
  intro i _
  change literalWeight w (label i (a i)) = _
  cases e : a i <;> simp only [literalWeight,label,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem exact_sum (F : Std.Sat.CNF (Fin n)) (w : Fin n → Bool → ℚ) (g : ℚ) :
    aeval (encoded F w g) (polynomial (bank (dim F) (dim F))) =
      1-g*∑ a ∈ univ.filter (fun a => F.eval a=true),∏ i,w i (a i) := by
  unfold encoded dim
  rw [weighted_value]
  congr 2
  symm
  apply sum_bij (fun a _ => states a)
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,(accepts_iff F a).mpr (mem_filter.mp ha).2⟩
  · intro a _ b _ e
    funext i
    exact Bool.eq_iff_iff.mpr ((truth a i true).symm.trans (e ▸ truth b i true))
  · intro s hs
    have e := unique_states F s (mem_filter.mp hs).2
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,(accepts_iff ..).mp (by rw [e]; exact (mem_filter.mp hs).2)⟩,e⟩
  · intro a _; exact (chosen w a).symm

theorem ternary (F : Std.Sat.CNF (Fin n)) (w : Fin n → Bool → ℚ)
    (hw : ∀ i b,w i b=1 ∨ w i b= -1) (c : KleinOctantSATBalancedCellPacking.Cell (dim F)) :
    encoded F w (-1) c=0 ∨ encoded F w (-1) c=1 ∨ encoded F w (-1) c=2 := by
  apply KleinOctantSATHallWeightedClauses.alphabet
  intro j
  obtain ⟨(i|i),rfl⟩ := finSumFinEquiv.surjective j <;> simpa only [literalWeight,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using hw i _


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedCNF
