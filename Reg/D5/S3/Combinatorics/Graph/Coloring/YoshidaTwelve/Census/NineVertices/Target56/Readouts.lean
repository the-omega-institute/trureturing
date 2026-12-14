import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data
import Reg.Support.SingleDependentReadout

/-! Shared observations for the Target56 pattern checks and catalog coverage. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Readouts

open _root_.D5.S3.Combinatorics.Graph.Coloring
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open YoshidaEleven YoshidaSeven.ChainWitness

abbrev patternSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Bool)

def patternActual (order : Nat) : Realization patternSignature :=
  realize patternSignature
    (fun _ _ i => checkPatternAt edges order (table.read order i)) (fun e => nomatch e)

def patternRejected : Realization patternSignature :=
  realize patternSignature (fun _ _ _ => false) (fun e => nomatch e)

theorem patternDependence (order good bad : Nat)
    (valid : checkPatternAt edges order (table.read order good) = true)
    (invalid : checkPatternAt edges order (table.read order bad) = false) :
    ObservationalDependence patternSignature (patternActual order) := by
  intro _
  refine ⟨(), good, bad, ?_⟩
  change checkPatternAt edges order (table.read order good) ≠
    checkPatternAt edges order (table.read order bad)
  simp [valid, invalid]

abbrev witnessSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat → Prop)

def witnessActual : Realization witnessSignature :=
  realize witnessSignature (fun _ _ n => HasWitness edges n) (fun e => nomatch e)

def witnessRejected : Realization witnessSignature :=
  realize witnessSignature (fun _ _ _ _ => False) (fun e => nomatch e)

theorem witnessDependence {host : Nat} (atTwelve : HasWitness edges 12 host) :
    ObservationalDependence witnessSignature witnessActual := by
  intro _
  refine ⟨(), 8, 12, ?_⟩
  intro eq
  change HasWitness edges 8 = HasWitness edges 12 at eq
  obtain ⟨row, checked⟩ := Eq.mpr (congrFun eq host) atTwelve
  obtain ⟨shape, _⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨_, _, injective⟩ := of_decide_eq_true shape
  have bound := Fintype.card_le_of_injective (row.place 0) (injective 0)
  simp at bound

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Readouts
