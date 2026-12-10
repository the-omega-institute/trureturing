/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPermanentQuery
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPermanentQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single Hall evaluation computes the permanent of an arbitrary rational matrix. A four-clause CNF implements each exact-one constraint, and subtracting the unique all-false assignment removes the constant offset. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedDifference
import D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentQuery
set_option autoImplicit false

open Equiv Finset MvPolynomial KleinOctantSATHallSignedDifference KleinOctantSATHallThreshold
open KleinOctantSATHallCNF (dim)
open ExactOnePermutationFormula (varCount clauses formula varIndex assignments)
variable {v m n : ℕ}

private def check (f : Fin 3 → Fin v) (c : Fin 4) : Std.Sat.CNF.Clause (Fin v) :=
  Std.Sat.CNF.Clause.ofLiterals (![[(f 0,true),(f 1,true),(f 2,true)],
    [(f 0,false),(f 1,false)],[(f 0,false),(f 2,false)],[(f 1,false),(f 2,false)]] c)

def compile (F : ExactOneRookBlocks.Formula v m) : Formula v :=
  ⟨Array.ofFn fun k : Fin (m*4) => let p := finProdFinEquiv.symm k; check (F p.1) p.2⟩

private theorem block (f : Fin 3 → Fin v) (a : Fin v → Bool) :
    (∀ c,(check f c).eval a=true) ↔ ∃! t,a (f t)=true := by
  have spec : ∀ bits : Fin 3 → Bool,
      ((bits 0 || bits 1 || bits 2) && (!(bits 0) || !(bits 1)) &&
       (!(bits 0) || !(bits 2)) && (!(bits 1) || !(bits 2)))=true ↔ ∃! t,bits t=true := by unfold ExistsUnique; decide
  rw [←spec (fun t => a (f t))]
  simp [Fin.forall_fin_succ,check,Std.Sat.CNF.Clause.eval,Bool.or_assoc,and_assoc,exists_or]

theorem accepts (F : ExactOneRookBlocks.Formula v m) (a : Fin v → Bool) :
    (compile F).eval a=true ↔ ExactOneRookBlocks.Satisfies F a := by
  simp only [compile,Std.Sat.CNF.eval,Array.all_eq_true_iff_forall_mem,Array.mem_ofFn,
    forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h c
    exact (block (F c) a).mp (fun j => by simpa only [symm_apply_apply] using h (finProdFinEquiv (c,j)))
  · intro h i
    exact (block _ _).mpr (h _) (finProdFinEquiv.symm i).2

def zeros (v : ℕ) : Formula v :=
  ⟨Array.ofFn (fun i : Fin v => Std.Sat.CNF.Clause.empty.add i false)⟩

private theorem unique_zero (a : Fin v → Bool) : (zeros v).eval a=true ↔ a=fun _ => false := by
  unfold zeros Std.Sat.CNF.eval
  rw [Array.all_eq_true_iff_forall_mem,funext_iff]
  simp only [Array.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  simp

def weight (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin (varCount n)) (b : Bool) : ℚ :=
  if b then ExactOnePermanentProjection.entry A ((varIndex n).symm i) else 1

def source (n : ℕ) := switch (compile (formula n)) (zeros (varCount n))
def size (n : ℕ) := dim (source n)
def query (A : Matrix (Fin n) (Fin n) ℚ) :=
  KleinOctantSATHallWeightedCNF.encoded (source n) (signed (weight A)) (-1)

theorem single (A : Matrix (Fin n) (Fin n) ℚ) :
    aeval (query A) (polynomial (bank (size n) (size n)))=A.permanent := by
  classical
  unfold query size source
  rw [difference]
  have zero : total (zeros (varCount n)) (weight A)=1 := by
    simp [total,sum_filter,unique_zero,weight]
  rw [zero]
  have sat : total (compile (formula n)) (weight A)=A.permanent := by
    let := ExactOneDisjointWeights.satType (formula n)
    rw [←ExactOnePermanentProjection.permanent,ExactOneDisjointWeights.weighted,total]
    rw [sum_subtype (p := ExactOneRookBlocks.Satisfies (formula n)) (F := inferInstance) _
      (fun _ => by simp [accepts])]
    rfl
  rw [sat]
  ring

theorem order (n : ℕ) : size n=41*n^2+44*n+19 := by
  unfold size source
  rw [KleinOctantSATHallSignedDifference.order]
  simp only [compile,zeros,Array.size_ofFn]
  obtain ⟨v,c,_⟩ := ExactOnePermanentProjection.resources n
  rw [v,c]
  ring


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentQuery
