/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueUnitWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueUnitWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On unit clauses each occurring variable is forced. Compute the rational model polynomial and bound its division-free circuit by twice the number of occurring variables plus one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueDirectoryCollision
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueUnitWeights
open Complexity.SAT MvPolynomial
open KleinOctantSATFirstTrueDirectoryCollision (units occurring_names eval_units satisfiable_iff)
open KleinOctantSATClauseFreeVariables (Var assign)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
set_option autoImplicit false

def forced (xs : List Literal) (v : Var (units xs)) := decide ((⟨v.val,true⟩ : Literal)∈xs)

private theorem forced_eq (xs : List Literal) (a : Sat (units xs)) (v : Var (units xs)) :
    a.val v=forced xs v := by
  have ok := (eval_units _ _).mp a.property
  have present : v.val ∈ (xs.map Literal.var).toFinset :=
    (congrArg (fun s : Finset ℕ => v.val ∈ s) (occurring_names xs)).mp v.property
  obtain ⟨l,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
  obtain ⟨name,b⟩ := l
  change name=v.val at eq
  subst name
  have atVar : assign (units xs) a.val v.val=a.val v := by simp [assign,v.property]
  by_cases h : (⟨v.val,true⟩ : Literal)∈xs
  · simpa [forced,h,atVar] using ok _ h
  · have hb : b=false := by cases b <;> simp_all
    subst b
    simpa [forced,h,atVar] using ok _ mem

theorem polynomial (xs : List Literal) : modelSum (units xs)=
    if xs.all (fun l => !(xs.contains (KleinOctantSATFirstTrueColumnCount.flip l))) then
      ∏ v : Var (units xs), (X (v,forced xs v) : MvPolynomial (Label (units xs)) ℚ) else 0 := by
  classical
  have compat : xs.all (fun l => !(xs.contains (KleinOctantSATFirstTrueColumnCount.flip l)))=true ↔
      Satisfiable (units xs) := by rw [satisfiable_iff]; simp
  by_cases h : Satisfiable (units xs)
  · rw [ite_eq_left (compat.mpr h)]
    obtain ⟨a⟩ := (KleinOctantSATFirstTrueTapeReadout.models_nonempty _).mpr h
    have unique (b : Sat (units xs)) : b=a := Subtype.ext (funext fun v => (forced_eq xs b v).trans (forced_eq xs a v).symm)
    rw [modelSum,Finset.sum_eq_single a]
    · simp_rw [forced_eq xs a]
    · intro b _ ne; exact (ne (unique b)).elim
    · simp
  · rw [ite_eq_right (fun eq => h (compat.mp eq))]
    have : IsEmpty (Sat (units xs)) := ⟨fun a => h ((KleinOctantSATFirstTrueTapeReadout.models_nonempty _).mp ⟨a⟩)⟩
    simp [modelSum]

/-- Decode the actual two files at arbitrary rational weights on a unit-clause input. -/
theorem readout (xs : List Literal) (x : KleinOctantSATFirstTruePairReadout.Weights) :
    KleinOctantSATFirstTruePairReadout.interpret x (KleinOctantSATFirstTrueMeshEmitter.target (encode (units xs)))=
      some (if xs.all (fun l => !(xs.contains (KleinOctantSATFirstTrueColumnCount.flip l))) then
        ∏ v : Var (units xs), x v.val (forced xs v) else 0) := by
  classical
  rw [KleinOctantSATFirstTrueMeshEmitter.weighted,polynomial]
  split <;> simp

theorem circuit (xs : List Literal) : let d := Fintype.card (Var (units xs))
    Nc.CSize (modelSum (units xs)) (2*d+1) d := by
  classical
  rw [polynomial]
  split
  · simpa [Nat.mul_comm] using (Nc.CSize.prod Finset.univ (fun (v : Var (units xs)) _ =>
      Nc.CSize.var (F:=ℚ) (v,forced xs v)))
  · simpa using (Nc.CSize.const (X:=Label (units xs)) (0:ℚ)).mono
      (s':=2*Fintype.card (Var (units xs))+1) (d':=Fintype.card (Var (units xs))) (by omega) (Nat.zero_le _)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueUnitWeights
