/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallProjectionReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallProjectionReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The strict Hall projection has an explicit cell in the first column for every input matrix entry. These cells recover the original matrix without polynomial evaluation and form an injection in every dimension. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallProjectionReadback
set_option autoImplicit false

open Equiv MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallPermanentProjection
open KleinOctantSATHallPermanentQuery (source query)
open ExactOnePermutationFormula (varIndex varCount cell)
variable {n : ℕ}

def address (u : Cell n) : Cell (order n) :=
  let k := varCount (n+n)+1
  let input : Cell (n+n) := (finSumFinEquiv (.inr u.1),finSumFinEquiv (.inl u.2))
  let literal := KleinOctantSATHallCNF.label ((varIndex (n+n) (cell input)).succ) true
  let site := KleinOctantSATHallClauseChecks.index (k+k) (k+(source (n+n)).clauses.size) k (.inl literal)
  (site.succ,⟨0,Nat.zero_lt_succ _⟩)

theorem read (A : KleinOctantSATHallComplementBlock.Board n) (u : Cell n) :
    readout A (address u)=A u.1 u.2 := by
  simp only [address,readout,query,KleinOctantSATHallWeightedCNF.encoded,KleinOctantSATHallWeightedClauses.weighted,
    KleinOctantSATHallImplications.matrix,KleinOctantSATHallImplications.factor,Fin.cases_succ,
    KleinOctantSATHallClauseChecks.yes,Function.comp_apply,symm_apply_apply,KleinOctantSATHallClauseChecks.positiveWeight,
    KleinOctantSATHallWeightedClauses.weight,Sum.elim_inl,one_mul,KleinOctantSATHallWeightedCNF.literalWeight,
    KleinOctantSATHallCNF.label,ite_true,KleinOctantSATHallSignedDifference.signed,Fin.cons_succ,
    KleinOctantSATHallPermanentQuery.weight,ExactOnePermanentProjection.entry,cell,
    KleinOctantSATHallComplementBlock.board,Matrix.submatrix_apply]
  change 1-(1-A u.1 u.2)=_
  ring

theorem recover (u : Cell n) : substitution n (address u)=Sum.inl u := by
  cases e : substitution n (address u) with
  | inl v =>
    have h := evaluates (KleinOctantSATHallSingleAffineProjection.probe u) (address u)
    by_cases same : u=v
    · simp [same]
    · simp [e,read,KleinOctantSATHallSingleAffineProjection.probe,same] at h
  | inr c =>
    have h := evaluates (0 : KleinOctantSATHallComplementBlock.Board n) (address u)
    have h' := evaluates (KleinOctantSATHallSingleAffineProjection.probe u) (address u)
    simp [e,read] at h
    simp [e,read,h,KleinOctantSATHallSingleAffineProjection.probe] at h'

theorem injective : Function.Injective (@address n) := by
  intro u v eq
  exact Sum.inl.inj ((recover u).symm.trans ((congrArg (substitution n) eq).trans (recover v)))

theorem input_cells (n : ℕ) : Fintype.card (Cell (order n)) = (164*n^2+88*n+19)^2 := by
  simp [Cell,dimension,pow_two]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallProjectionReadback
