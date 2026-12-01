import D5.S3.Arith.Robin.PriceRecord.RobinMeshLogWindows
import Reg.Support.SingleDependentReadout

/-! A typed variation of the attained Robin mesh window law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter
open scoped BigOperators Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.GapWeightedFourier (gap)
open _root_.D5.S3.Arith.Robin.ActualTwoPriceDefect (strictInteger)
open _root_.D5.S3.Arith.Robin.ForwardKernel.KappaGap (zeroAbscissa)
open _root_.D5.S3.Arith.Robin.PriceRecord.ActualBalancedCutoff (firstLayerPrice)
open _root_.D5.S3.Arith.Robin.PriceRecord.RobinMeshLogWindows
  (actual_attained_canonical_critical_log_windows)
open _root_.D5.S3.Weil.GronwallLowerEnvelope (robinLogMargin)
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
  (actualData actualOccurrenceEquiv actualZero)
open _root_.D5.S3.Weil.ZeroSum (IsNontrivialZero)

namespace Reg.D5.S3.Arith.Robin.PriceRecord.RobinMeshLogWindows

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Bool (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p _ => if p then -1 else 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : ℂ}
    (hρ : IsNontrivialZero ρ)
    (hhalf : 1 / 2 < R.readout () false ρ.re)
    (hρΘ : R.readout () false ρ.re = R.readout () false zeroAbscissa)
    {N : ℕ → ℕ} (hN : StrictMono N) (hpos : 0 < N 0)
    (hratio : Tendsto (fun k => (N (k + 1) : ℝ) / (N k : ℝ)) atTop (𝓝 1)),
    let y : ℕ → ℝ := fun k => Real.log (N k : ℝ)
    let s : ℕ → ℝ := fun k => Real.rpow (N k : ℝ) (1 - zeroAbscissa) * y k *
      robinLogMargin (strictInteger (firstLayerPrice ((N k : ℝ) + 1)))
    ∃ T H c d : ℝ, 0 < H ∧ 0 < c ∧ 0 < d ∧ ∀ t ≥ T,
      ∃ a b : ℕ, a < b ∧ (∀ k, k ∈ Finset.Ico a b ↔ t ≤ y k ∧ y k < t + H) ∧
        d ≤ R.readout () true
          ((∑ k ∈ (Finset.Ico a b).filter (fun k => c < s k), gap y k) / (y b - y a)) ∧
        d ≤ (∑ k ∈ (Finset.Ico a b).filter (fun k => s k < -c), gap y k) / (y b - y a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let N : ℕ → ℕ := fun k => k + 1
  let x : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij 1
  have hpos : 0 < N 0 := Nat.zero_lt_succ 0
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun k => x (k + 1) / x k) atTop (𝓝 1) := by
    have ht : Tendsto (fun k => 1 + 1 / x k) atTop (𝓝 1) := by
      simpa only [add_zero] using (hx.const_div_atTop (1 : ℝ)).const_add 1
    apply ht.congr
    intro k
    have hxpos : 0 < x k := by dsimp [x]; positivity
    calc
      _ = (x k + 1) / x k := by rw [add_div, div_self hxpos.ne']
      _ = x (k + 1) / x k := by simp [x, Nat.cast_add]
  have hratio : Tendsto (fun k => (N (k + 1) : ℝ) / (N k : ℝ)) atTop (𝓝 1) := by
    simpa only [N, x, Nat.cast_add, Nat.cast_one] using hr
  have hρ : IsNontrivialZero (actualZero 0) :=
    actualData.zero_isNontrivial (actualOccurrenceEquiv 0).1
  have hhalf : (1 : ℝ) / 2 < rejected.readout () false (actualZero 0).re := by
    change (1 : ℝ) / 2 < 1
    norm_num
  have hρΘ :
      rejected.readout () false (actualZero 0).re = rejected.readout () false zeroAbscissa :=
    rfl
  obtain ⟨T, H, c, d, _, _, hd, hwindow⟩ :=
    h (ρ := actualZero 0) hρ hhalf hρΘ (N := N) hN hpos hratio
  obtain ⟨a, b, _, _, hshare, _⟩ := hwindow T le_rfl
  change d ≤ (-1 : ℝ) at hshare
  linarith only [hd, hshare]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨false, 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def family : Registration arena (type_of% @actual_attained_canonical_critical_log_windows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_attained_canonical_critical_log_windows, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

end Reg.D5.S3.Arith.Robin.PriceRecord.RobinMeshLogWindows
