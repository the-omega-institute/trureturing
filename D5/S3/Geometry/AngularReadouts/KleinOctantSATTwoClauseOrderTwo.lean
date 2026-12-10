/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseOrderTwo
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseOrderTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At order two the monotone obstruction is sharp. Two binary implications force two variables to agree and four variable leaves project their model polynomial to the generic two-by-two permanent. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseMonotonePermanent

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseOrderTwo
open Complexity.SAT MvPolynomial
open KleinOctantSATFirstTrueCircuit (modelSum Label)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATClauseFreeVariables (Var assign names)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
open KleinOctantSATTwoClauseMonotonePermanent (Cell)
set_option autoImplicit false

def formula : CNF := [[⟨0,false⟩,⟨1,true⟩],[⟨1,false⟩,⟨0,true⟩]]

private theorem name (i : ℕ) : i∈names formula ↔ i<2 := by
  rw [←occurs_iff]
  simp [formula,occursName]
  omega

private def vertex : Fin 2 ≃ Var formula where
  toFun i := ⟨i.val,(name _).mpr i.isLt⟩
  invFun v := ⟨v.val,(name _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem agrees (a : Var formula → Bool) :
    evalCNF (assign formula a) formula=true ↔ a (vertex 0)=a (vertex 1) := by
  have atV (i : Fin 2) : assign formula a i.val=a (vertex i) := by simp [assign,(name _).mpr i.isLt,vertex]
  have h0 := atV 0
  have h1 := atV 1
  change assign formula a 0=_ at h0
  change assign formula a 1=_ at h1
  have test (b : Assignment) : evalCNF b formula=true ↔ b 0=b 1 := by
    cases x : b 0 <;> cases y : b 1 <;> simp [evalCNF,evalClause,evalLiteral,formula,x,y]
  rw [test,h0,h1]

private def choice : Bool ≃ Sat formula where
  toFun b := ⟨fun _ => b,(agrees _).mpr rfl⟩
  invFun a := a.val (vertex 0)
  left_inv _ := rfl
  right_inv a := by
    apply Subtype.ext; funext v
    obtain ⟨i,rfl⟩ := vertex.surjective v
    fin_cases i
    · rfl
    · exact (agrees a.val).mp a.property

private def perm : Bool → Equiv.Perm (Fin 2)
  | false => Equiv.refl _
  | true => Equiv.swap 0 1

private def permutations : Bool ≃ Equiv.Perm (Fin 2) where
  toFun := perm
  invFun σ := decide (σ 0=1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def replacement (p : Label formula) : Cell 2 ⊕ ℚ := .inl (perm p.2 (vertex.symm p.1),vertex.symm p.1)

theorem project : bind₁ (OmegaMatching.leaf ∘ replacement) (modelSum formula)=Statement.perm ℚ 2 := by
  rw [modelSum,map_sum,Statement.perm,←choice.sum_comp,←permutations.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_prod,←vertex.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp [choice,permutations,replacement,OmegaMatching.leaf]

theorem boundary : (∀ c∈formula, c.length=2) ∧ KleinOctantSATTwoClausePositiveSupport.Nonnegative replacement ∧
    bind₁ (OmegaMatching.leaf ∘ replacement) (modelSum formula)=Statement.perm ℚ 2 := by
  refine ⟨?_,?_,project⟩
  · decide +kernel
  · intro p q h; contradiction

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseOrderTwo
