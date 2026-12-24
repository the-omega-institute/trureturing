import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation
import Reg.Support.SingleDependentReadout

/-! Source-equivalence laws for the left jet determinant and its midpoint contribution. -/

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation

namespace Boundary

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    ℕ (fun n => Fin (n + 1) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ n nodes =>
      ((evaluation nodes).updateCol (Fin.last n) (fun i => jet (n + 1) (nodes i))).det)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (nodes : Fin (n + 1) → ℝ),
    R.readout () n nodes =
      ((∑ i, nodes i) / ((n : ℝ) + 1) - (((n : ℝ) + 1) ^ 2 - 1) / 3) *
        (evaluation nodes).det

theorem source_equivalence : (type_of% @det_replace_last) ↔ arena.Law actual := Iff.rfl

end Boundary

namespace Opposite

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (ℕ × ℝ × ℝ) (fun p => Fin (p.1 + 1) → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p slots => leftMidpointVariation p.2.1 p.2.2 slots)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (k w : ℝ) (slots : Fin (n + 1) → ℝ),
    R.readout () (n, k, w) slots =
      (w / (2 * ((n : ℝ) + 1)) *
        ∑ i, (rowNode k (slots i) - columnNode k (slots i))) * leftJetBlock k slots

theorem source_equivalence : (type_of% @left_midpoint_variation) ↔ arena.Law actual := Iff.rfl

end Opposite

namespace Moving

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (ℕ × ℕ × ℝ) (fun p => Fin (p.1 + 1) → ℕ) (fun _ => ℝ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ p slots => movingLeftMidpointBlock p.2.1 p.2.2 slots)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n k : ℕ) (w : ℝ) (slots : Fin (n + 1) → ℕ), (∀ i, slots i < k) →
    HasDerivAt (R.readout () (n, k, w) slots)
      (leftMidpointVariation k w (fun i => (slots i : ℝ))) 0

theorem source_equivalence :
    (type_of% @moving_left_midpoint_derivative) ↔ arena.Law actual := Iff.rfl

end Moving

namespace Surviving

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (ℝ × ℝ × ℝ) (fun _ => Bool) (fun _ => ℝ × ℝ)

def actual : Realization signature :=
  realize signature (fun _ p isThree =>
    if isThree then
      (leftMidpointVariation p.1 p.2.2 (fun i : Fin 3 => (i.val : ℝ) + 1),
        centeredLeftVariation p.1 p.2.1 p.2.2 (fun i : Fin 3 => (i.val : ℝ) + 1))
    else
      (leftMidpointVariation p.1 p.2.2 (fun i : Fin 2 => (i.val : ℝ) + 2),
        centeredLeftVariation p.1 p.2.1 p.2.2 (fun i : Fin 2 => (i.val : ℝ) + 2)))
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (k S w : ℝ),
    (R.readout () (k, S, w) true).1 =
        (5 * k * w) * leftJetBlock k (fun i : Fin 3 => (i.val : ℝ) + 1) ∧
    (R.readout () (k, S, w) false).1 =
        (6 * k * w) * leftJetBlock k (fun i : Fin 2 => (i.val : ℝ) + 2) ∧
    (R.readout () (k, S, w) true).2 =
        (-18 * S + (2 * k - 3) * w) * leftJetBlock k (fun i : Fin 3 => (i.val : ℝ) + 1) ∧
    (R.readout () (k, S, w) false).2 =
        (-16 * S + (4 * k - 4) * w) * leftJetBlock k (fun i : Fin 2 => (i.val : ℝ) + 2)

theorem source_equivalence :
    (type_of% @surviving_left_block_variations) ↔ arena.Law actual := Iff.rfl

end Surviving

end Reg.D5.S3.Analytic.Fourier.CauchyCompound.LeftJetVariation
