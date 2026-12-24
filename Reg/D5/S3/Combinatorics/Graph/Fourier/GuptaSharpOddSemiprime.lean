import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime
import Reg.Support.UniverseSingleReadout

/-! The labeled graph observation in the odd semiprime sharpness classification. -/

namespace Reg.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime

open _root_.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime
open _root_.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

abbrev Parameters := Σ V : Type u, Σ p : ℕ, ℕ

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => SimpleGraph p.1)
    (fun p => p.1 → p.1 → Prop)

def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => G.Adj) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

open scoped Classical in
abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q)
    (G : SimpleGraph V) (π : ZMod (p * q) ≃ V) (_ : ∃ x y, G.Adj x y),
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    Sharp (G.comap π) ↔
      ∃ (a : (ZMod (p * q))ˣ) (S : Set (ZMod (p * q))),
        a ^ 2 = 1 ∧ S.Nonempty ∧
        (fun z ↦ -(a : ZMod (p * q)) * z) '' S = S ∧
        Disjoint S (Set.range fun x ↦ (1 - (a : ZMod (p * q))) * x) ∧
        ∀ x y, R.readout () ⟨V, p, q⟩ G (π x) (π y) ↔ y - (a : ZMod (p * q)) * x ∈ S

open scoped Classical in
private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let π : ZMod (3 * 5) ≃ ULift.{u} (ZMod (3 * 5)) := Equiv.ulift.symm
  let G : SimpleGraph (ULift.{u} (ZMod (3 * 5))) := ⊤
  have hp : Nat.Prime 3 := by decide
  have hq : Nat.Prime 5 := by decide
  have hpo : Odd (3 : ℕ) := ⟨1, by decide⟩
  have hqo : Odd (5 : ℕ) := ⟨2, by decide⟩
  have hpq : (3 : ℕ) ≠ 5 := by decide
  have hne : (1 : ZMod (3 * 5)) ≠ 0 := by decide
  have hEdge : ∃ x y, G.Adj x y :=
    ⟨π 1, π 0, (SimpleGraph.top_adj _ _).2 (fun he => hne (π.injective he))⟩
  have hSharp := (sharp_iff_twisted_difference hp hq hpo hqo hpq G π hEdge).mpr ?_
  · obtain ⟨a, S, _, ⟨s, hs⟩, _, _, hKernel⟩ := (h hp hq hpo hqo hpq G π hEdge).mp hSharp
    have hs' : s - (a : ZMod (3 * 5)) * 0 ∈ S := by simpa using hs
    exact (hKernel 0 s).mpr hs'
  · refine ⟨1, {z | z ≠ 0}, by simp, ⟨1, hne⟩, ?_, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
      · intro hz
        exact ⟨-z, by simpa using hz, by simp⟩
    · rw [Set.disjoint_left]
      rintro z hz ⟨x, rfl⟩
      exact hz (by simp)
    · intro x y
      change (⊤ : SimpleGraph (ULift.{u} (ZMod (3 * 5)))).Adj (π x) (π y) ↔ y - 1 * x ≠ 0
      rw [SimpleGraph.top_adj, one_mul, sub_ne_zero, ne_comm]
      exact π.injective.ne_iff

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let π : ZMod (3 * 5) ≃ ULift.{u} (ZMod (3 * 5)) := Equiv.ulift.symm
  refine ⟨⟨ULift.{u} (ZMod (3 * 5)), 3, 5⟩, ⊤, ⊥, ?_⟩
  intro h
  have hne : (1 : ZMod (3 * 5)) ≠ 0 := by decide
  have hadj : (⊤ : SimpleGraph (ULift.{u} (ZMod (3 * 5)))).Adj (π 1) (π 0) :=
    (SimpleGraph.top_adj _ _).2 (fun he => hne (π.injective he))
  have h' : (⊤ : SimpleGraph (ULift.{u} (ZMod (3 * 5)))).Adj (π 1) (π 0) =
      (⊥ : SimpleGraph (ULift.{u} (ZMod (3 * 5)))).Adj (π 1) (π 0) :=
    congrFun (congrFun h (π 1)) (π 0)
  exact h'.mp hadj

def family : Registration arena.{u} (type_of% @sharp_iff_twisted_difference.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_iff_twisted_difference.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_iff_twisted_difference.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime.sharp_iff_twisted_difference.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ G => G.Adj)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpOddSemiprime
