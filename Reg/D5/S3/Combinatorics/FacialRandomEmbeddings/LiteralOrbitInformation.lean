import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.OrbitCard
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ _ n => Nat.choose (n+19) (n+2)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n : ℕ),
    Fintype.card (Sym NativeCapFlag (n+2))=V.readout () () n
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  change Fintype.card (Sym NativeCapFlag (0+2))=0 at hh
  rw [literal_native_cap_orbit_count] at hh
  norm_num [Nat.choose] at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Nat.choose (0+19) (0+2) ≠ Nat.choose (1+19) (1+2)
  decide

def family : Registration arena (type_of% literal_native_cap_orbit_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨literal_native_cap_orbit_count, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@literal_native_cap_orbit_count) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.literal_native_cap_orbit_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.OrbitCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => Nat.choose (n+19) (n+2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.OrbitCard

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.ClassMinimax
open scoped BigOperators
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ _ n => 1-1/(Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n : ℕ),
    (∀ p : Sym NativeCapFlag (n+2)→ℚ, (∀ a,0≤p a) → (∑ a,p a=1) →
      ∃ a,1-1/(Nat.choose (n+19) (n+2):ℚ)≤1-p a) ∧
    (∃ p : Sym NativeCapFlag (n+2)→ℚ, (∀ a,0≤p a) ∧
      (∑ a,p a=1) ∧ ∀ a,1-p a=V.readout () () n)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p,_,hm,hp⟩ := (h 0).2
  have hpz (a : Sym NativeCapFlag (0+2)) : p a = 0 := by
    have ha := hp a
    change 1-p a=1 at ha
    linarith
  simp only [hpz, Finset.sum_const_zero] at hm
  norm_num at hm
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change 1-1/(Nat.choose (0+19) (0+2):ℚ) ≠ 1-1/(Nat.choose (1+19) (1+2):ℚ)
  have h0 : Nat.choose (0+19) (0+2) = 171 := by decide
  have h1 : Nat.choose (1+19) (1+2) = 1140 := by decide
  rw [h0,h1]
  norm_num

def family : Registration arena (type_of% literal_native_cap_class_minimax) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨literal_native_cap_class_minimax, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@literal_native_cap_class_minimax) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.literal_native_cap_class_minimax.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.ClassMinimax.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => 1-1/(Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg","arg","body","arg","arg","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.ClassMinimax

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.SymmetricMinimax
open scoped BigOperators
open ActualDiamondDecoder FiniteDecoder UniformFibreDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ _ n => (Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n : ℕ),
    let K : ℚ := V.readout () () n
    (∀ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) → (∑ w,p w=1) →
      ∃ E : Finset (Fin (n+2)→NativeCapFlag), E.Nonempty ∧
        nativeCapSymmetric E ∧ 1-1/K≤tv (uniform E) p) ∧
    (∃ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      ∀ E : Finset (Fin (n+2)→NativeCapFlag), E.Nonempty →
        nativeCapSymmetric E → tv (uniform E) p≤1-1/K)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p,hpn,hpm,hu⟩ := (h 0).2
  obtain ⟨E,he,hs,hl⟩ := (literal_native_cap_symmetric_minimax 0).1 p hpn hpm
  have hb := hu E he hs
  change tv (uniform E) p ≤ 1-1/(1:ℚ) at hb
  have h0 : Nat.choose (0+19) (0+2) = 171 := by decide
  change 1-1/(Nat.choose (0+19) (0+2):ℚ)≤tv (uniform E) p at hl
  rw [h0] at hl
  norm_num at hb hl
  linarith
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (Nat.choose (0+19) (0+2):ℚ) ≠ (Nat.choose (1+19) (1+2):ℚ)
  have h0 : Nat.choose (0+19) (0+2) = 171 := by decide
  have h1 : Nat.choose (1+19) (1+2) = 1140 := by decide
  rw [h0,h1]
  norm_num

def family : Registration arena (type_of% literal_native_cap_symmetric_minimax) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨literal_native_cap_symmetric_minimax, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@literal_native_cap_symmetric_minimax) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.literal_native_cap_symmetric_minimax.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.SymmetricMinimax.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => (Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.SymmetricMinimax

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.WordMinimax
open scoped BigOperators
open ActualDiamondDecoder FiniteDecoder UniformFibreDecoder FiniteOrbitInformation
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ _ n => (Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n : ℕ),
    let f := (wordSym : (Fin (n+2)→NativeCapFlag)→Sym NativeCapFlag (n+2))
    let K : ℚ := V.readout () () n
    (∀ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) → (∑ w,p w=1) →
      ∃ a,1-1/K≤tv (uniform (fibre Finset.univ f a)) p) ∧
    (∃ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      ∀ a,tv (uniform (fibre Finset.univ f a)) p=1-1/K)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨p,hpn,hpm,hu⟩ := (h 0).2
  obtain ⟨a,hl⟩ := (literal_native_cap_word_minimax 0).1 p hpn hpm
  have hb := hu a
  change tv (uniform (fibre Finset.univ wordSym a)) p = 1-1/(1:ℚ) at hb
  have h0 : Nat.choose (0+19) (0+2) = 171 := by decide
  change 1-1/(Nat.choose (0+19) (0+2):ℚ)≤tv (uniform (fibre Finset.univ wordSym a)) p at hl
  rw [h0] at hl
  norm_num at hb hl
  linarith
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (Nat.choose (0+19) (0+2):ℚ) ≠ (Nat.choose (1+19) (1+2):ℚ)
  have h0 : Nat.choose (0+19) (0+2) = 171 := by decide
  have h1 : Nat.choose (1+19) (1+2) = 1140 := by decide
  rw [h0,h1]
  norm_num

def family : Registration arena (type_of% literal_native_cap_word_minimax) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨literal_native_cap_word_minimax, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (Subsingleton.elim j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@literal_native_cap_word_minimax) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.literal_native_cap_word_minimax.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.WordMinimax.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => (Nat.choose (n+19) (n+2):ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralOrbitInformation.WordMinimax
