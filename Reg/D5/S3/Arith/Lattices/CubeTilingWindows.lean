import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.Lattices.CubeTilingWindows
import Mathlib.Tactic.FinCases

open CubeTilingWindows LeanInformationAudit

namespace Reg.D5.S3.Arith.Lattices.CubeTilingWindows

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature where
  Params := Σ d : ℕ, Set (Point d)
  State p := Point p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set (FaceBlock p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p z => windowPartition p.2 z) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {T : Set (Point d)} (hT : IsTiling T),
    (∀ z z' : Point d, windowPartition T z = R.readout () ⟨d, T⟩ z') ↔
      ∃ (t : Point d) (H : AddSubgroup (Point d)),
        IsCoset T t H ∧ H.index = 2 ^ d ∧ H = periods (remainder hT) ∧
          H = periods (fun x => x ∈ T) ∧
          (∀ i : Fin d, (2 ^ d : ℕ) • Pi.single i (1 : ℤ) ∈ H)

abbrev statement := type_of% (@windowPartition_constant_iff_coset)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem zero_tiling : IsTiling (Set.univ : Set (Point 0)) := by
  intro x
  exact ⟨fun i => Fin.elim0 i, Set.mem_univ _, fun b _ => Subsingleton.elim b _⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := (windowPartition_constant_iff_coset zero_tiling).mp
    (fun z z' => congrArg (windowPartition Set.univ) (Subsingleton.elim z z'))
  have heq := (h zero_tiling).mpr hc (0 : Point 0) (0 : Point 0)
  change windowPartition Set.univ (0 : Point 0) = ∅ at heq
  have hm : windowBlock Set.univ (0 : Point 0) (fun i => Fin.elim0 i) ∈
      windowPartition Set.univ (0 : Point 0) := ⟨_, rfl⟩
  rw [heq] at hm
  exact hm

private def phase (x : ℤ) : ℤ := if x < 2 then 0 else 1

private def planar : Set (Point 2) :=
  {x | x 0 % 2 = 0 ∧ (x 1 - phase (x 0)) % 2 = 0}

private theorem planar_tiling : IsTiling planar := by
  intro x
  let a := x 0 % 2
  let c := (x 1 - phase (x 0 - a)) % 2
  let a' : Fin 2 := ⟨a.toNat, by omega⟩
  let c' : Fin 2 := ⟨c.toNat, by omega⟩
  let b : Bits 2 := fun i => if i = 0 then a' else c'
  have hb0 : vertex b 0 = a := by
    change (a.toNat : ℤ) = a
    omega
  have hb1 : vertex b 1 = c := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    change ((if (1 : Fin 2) = 0 then a' else c').val : ℤ) = c
    rw [ite_eq_right h]
    change (c.toNat : ℤ) = c
    omega
  refine ⟨b, ?_, ?_⟩
  · change (x 0 - vertex b 0) % 2 = 0 ∧
      (x 1 - vertex b 1 - phase (x 0 - vertex b 0)) % 2 = 0
    rw [hb0, hb1]
    dsimp [a, c]
    omega
  · intro w hw
    change (x 0 - vertex w 0) % 2 = 0 ∧
      (x 1 - vertex w 1 - phase (x 0 - vertex w 0)) % 2 = 0 at hw
    have hbound (i : Fin 2) : 0 ≤ vertex w i ∧ vertex w i < 2 := by
      change (0 : ℤ) ≤ ((w i).val : ℤ) ∧ ((w i).val : ℤ) < 2
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast (w i).isLt⟩
    have hw0 : vertex w 0 = a := by
      have := hbound 0
      dsimp [a]
      omega
    rw [hw0] at hw
    have hw1 : vertex w 1 = c := by
      have := hbound 1
      dsimp [c]
      omega
    funext i
    apply Fin.ext
    fin_cases i
    · have hv : ((w 0).val : ℤ) = ((b 0).val : ℤ) := hw0.trans hb0.symm
      exact_mod_cast hv
    · have hv : ((w 1).val : ℤ) = ((b 1).val : ℤ) := hw1.trans hb1.symm
      exact_mod_cast hv

private def step : Point 2 := fun i => if i = 0 then 2 else 1

private theorem planar_noncoset : ¬ ∃ (t : Point 2) (H : AddSubgroup (Point 2)),
    IsCoset planar t H := by
  rintro ⟨t, H, hH⟩
  have hz : (0 : Point 2) ∈ planar := by
    change (0 : ℤ) % 2 = 0 ∧ (0 - phase 0) % 2 = 0
    decide
  have hs : step ∈ planar := by
    change (2 : ℤ) % 2 = 0 ∧ (1 - phase 2) % 2 = 0
    decide
  have hns : step + step ∉ planar := by
    change ¬ ((4 : ℤ) % 2 = 0 ∧ (2 - phase 4) % 2 = 0)
    decide
  have ht : -t ∈ H := by simpa using (hH 0).mp hz
  have hstep : step ∈ H := by
    simpa [sub_eq_add_neg, add_assoc] using H.sub_mem ((hH step).mp hs) ht
  exact hns ((hH (step + step)).mpr (by
    simpa [sub_eq_add_neg] using H.add_mem (H.add_mem hstep hstep) ht))

def evidence : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨windowPartition_constant_iff_coset, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro i
    by_contra! heq
    obtain ⟨t, H, hcoset, _⟩ := (windowPartition_constant_iff_coset planar_tiling).mp
      (fun z z' => heq ⟨2, planar⟩ z z')
    exact planar_noncoset ⟨t, H, hcoset⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@windowPartition_constant_iff_coset) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.Lattices.CubeTilingWindows.ConstantIffCoset.__information_unit
  realizationName := `Reg.D5.S3.Arith.Lattices.CubeTilingWindows.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => windowPartition p.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.CubeTilingWindows
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms evidence
#print axioms registration

end
end Reg.D5.S3.Arith.Lattices.CubeTilingWindows

