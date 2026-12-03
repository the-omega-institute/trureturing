import Reg.D5.S3.Topology.QuantitativeFillings.ReverseLengthEvidence

/-! Source certificate hypotheses constrain the observed count after appending. -/
namespace Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.AppendRight
open _root_.D5.S3.Topology.QuantitativeFillings
open _root_.D5.S3.Topology.BarycentricGraphDistance (Vertex)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Quiver
universe u
noncomputable section

structure Inputs where
  V : Type u
  K : PreAbstractSimplicialComplex V
  x : Vertex K
  y : Vertex K
  z : Vertex K
  p : FacePath K x y
  q : FacePath K x y
  r : FacePath K y z

def signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ P n => @decide (Deformation (P.p.comp P.r) (P.q.comp P.r) n)
      (Classical.propDecidable _)) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law := fun r => ∀ P n, Deformation P.p P.q n → r.readout () P n = true

def sourceScope : Prop :=
  type_of% (@_root_.D5.S3.Topology.QuantitativeFillings.Deformation.append_right.{u})

theorem bridge : sourceScope.{u} ↔ arena.{u}.Law actual := by
  classical
  constructor
  · intro h P n hn
    exact decide_eq_true (@h P.V P.K P.x P.y P.z P.p P.q n hn P.r)
  · intro h V K x y z p q n hn r
    exact of_decide_eq_true (h ⟨V, K, x, y, z, p, q, r⟩ n hn)

theorem subsingleton_count_zero {V : Type*} {K : PreAbstractSimplicialComplex V}
    [Subsingleton (Vertex K)] {x y : Vertex K} {p q : FacePath K x y} {n : ℕ}
    (h : Deformation p q n) : n = 0 := by
  induction h with
  | refl => rfl
  | stutter => rfl
  | backtrack => rfl
  | triangle e f g hxy => exact (hxy (Subsingleton.elim _ _)).elim
  | symm h ih => exact ih
  | trans h k ih ik => simp only [ih, ik, Nat.add_zero]
  | context l r h ih => exact ih

def sample : Inputs.{u} :=
  ⟨ULift.{u} Unit, ReverseLength.pointComplex, ReverseLength.point,
    ReverseLength.point, ReverseLength.point, .nil, .nil, .nil⟩

theorem sample_zero : actual.readout () sample.{u} (0 : ℕ) = true := by
  classical
  exact decide_eq_true (Deformation.refl .nil)

theorem sample_one : actual.readout () sample.{u} (1 : ℕ) = false := by
  classical
  have : Subsingleton (Vertex sample.{u}.K) := by
    change Subsingleton (Vertex ReverseLength.pointComplex.{u})
    infer_instance
  apply decide_eq_false
  intro h
  exact Nat.one_ne_zero (subsingleton_count_zero h)

def erased : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => false) (fun a => nomatch a)

theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have impossible := h sample 0 (Deformation.refl .nil)
  cases impossible

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp
    (@_root_.D5.S3.Topology.QuantitativeFillings.Deformation.append_right.{u}),
    erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨sample, (0 : ℕ), (1 : ℕ), ?_⟩
    intro he
    change actual.readout () sample (0 : ℕ) = actual.readout () sample (1 : ℕ) at he
    rw [sample_zero, sample_one] at he
    cases he

#print axioms family
end
end Reg.D5.S3.Topology.QuantitativeFillings.CountedDeformation.AppendRight
