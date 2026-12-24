import D5.S3.Combinatorics.Polycubes.ClassCountFillRate
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source readouts for the convex class-count projection and timing limit. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.ClassCountFillRate

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ClassCountFillRate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Filter Topology
open scoped BigOperators

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

private def emptyMargins : Fin 0 → ℕ := fun i => i.elim0

private theorem emptyDirections : (feasibleVectors emptyMargins emptyMargins 0).Nonempty :=
  ⟨signVector emptyMargins emptyMargins (fun i => i.elim0), _, Nat.zero_le _, rfl⟩

private abbrev hullArena : Arena where
  signature := signature
  Law T := ∀ {d k n : ℕ} {L R : Fin d → ℕ} {m : Fin n → ℕ}
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k)
    (D : ℕ) (g : Fin n → ℕ) (_ : ∀ j, 0 < m j)
    (_ : ∀ j i, marginGap L R (e (b ⟨j, i⟩)) = g j),
    let Q := convexHull ℝ (feasibleVectors L R D)
    let C := classCountHull m g (2 * (T.readout () () D : ℤ) - baseCapacity L R)
    let aligned (x : Axis L R → ℝ) (j : Fin n) (i : Fin (m j)) :=
      (if L (e (b ⟨j, i⟩)).val ≤ R (e (b ⟨j, i⟩)).val then (1 : ℝ) else -1) *
        x (e (b ⟨j, i⟩))
    (∀ x ∈ Q, ∃ q ∈ C,
      (∀ j, ∑ i, aligned x j i = 2 * q j - m j) ∧
      (∑ j, |2 * q j - (m j : ℝ)|) ≤ l1Norm x) ∧
    ∀ q ∈ C, ∃ x ∈ Q,
      (∀ j i, aligned x j i = (2 * q j - m j) / m j) ∧
      l1Norm x = ∑ j, |2 * q j - (m j : ℝ)|

private theorem hull_rejected : ¬ hullArena.Law one := by
  intro h
  let e : Fin 0 ≃ Axis emptyMargins emptyMargins := Equiv.equivOfIsEmpty _ _
  let b : (Σ j : Fin 0, Fin (emptyMargins j)) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  have hh := h e b 0 emptyMargins (fun j => j.elim0) (fun j => j.elim0)
  obtain ⟨x, hx⟩ := emptyDirections
  obtain ⟨q, hq, _, _⟩ := hh.1 x (subset_convexHull ℝ _ hx)
  have emptyHull :
      classCountHull emptyMargins emptyMargins
        (2 - baseCapacity emptyMargins emptyMargins) = ∅ := by
    unfold classCountHull
    have hset : {q : Fin 0 → ℝ | ∃ p : Fin 0 → ℕ,
        (∀ j, p j ≤ emptyMargins j) ∧
        D5.S3.Combinatorics.Polycubes.MultiGapFill.requiredCapacity emptyMargins emptyMargins
          (2 - baseCapacity emptyMargins emptyMargins) ≤ ∑ j, emptyMargins j * p j ∧
        q = fun j => (p j : ℝ)} = ∅ := by
      ext q
      simp [baseCapacity, D5.S3.Combinatorics.Polycubes.MultiGapFill.requiredCapacity]
    rw [hset, convexHull_empty]
  have hmem : q ∈ classCountHull emptyMargins emptyMargins
      (2 - baseCapacity emptyMargins emptyMargins) := hq
  rw [emptyHull] at hmem
  exact hmem

def hullFamily : Registration hullArena (type_of% @rectangle_count_hull) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_count_hull, one, hull_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ hull_rejected
  dependence := depends

private abbrev rateArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} {L R : Fin d → ℕ} (D : ℕ) (e : Fin k ≃ Axis L R)
    (_ : Monotone (marginGap L R ∘ e))
    (_ : (bilateralAxes L R).card ≤ D)
    (_ : (feasibleVectors L R D).Nonempty),
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k),
      StrictMono g ∧ (∀ j, 0 < m j) ∧
      (∀ j i, marginGap L R (e (b ⟨j, i⟩)) = g j) ∧
      let C := classCountHull m g (2 * (D : ℤ) - baseCapacity L R)
      let cost (q : Fin n → ℝ) := ∑ j, |2 * q j - (m j : ℝ)|
      ∃ q ∈ C, (∀ p ∈ C, cost q ≤ cost p) ∧
        ∃ N : ℕ → ℕ,
          (∀ w, 0 < w → AttainableBy L R w D (N w) ∧
            ∀ t, AttainableBy L R w D t → N w ≤ t) ∧
          Tendsto (fun w : ℕ => (N w : ℝ) / (w : ℝ)) atTop
            (𝓝 ((T.readout () () D : ℝ) - (bilateralAxes L R).card / 2 + cost q / 2))

private theorem rate_rejected : ¬ rateArena.Law one := by
  intro h
  let e : Fin 0 ≃ Axis emptyMargins emptyMargins := Equiv.equivOfIsEmpty _ _
  have hk : (bilateralAxes emptyMargins emptyMargins).card ≤ 0 := by decide
  obtain ⟨n, m, g, b, _, hm, _, q, _, _, N, hN, hlim⟩ :=
    h 0 e (fun i => i.elim0) hk emptyDirections
  have hn : IsEmpty (Fin n) := ⟨fun j => (b ⟨j, ⟨0, hm j⟩⟩).elim0⟩
  have hcost : (∑ j, |2 * q j - (m j : ℝ)|) = 0 := by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  have hk₀ : (bilateralAxes emptyMargins emptyMargins).card = 0 := Nat.eq_zero_of_le_zero hk
  have hlim₁ : Tendsto (fun w : ℕ => (N w : ℝ) / w) atTop (𝓝 1) := by
    have hread : (one.readout () () 0 : ℝ) = 1 := by
      change ((1 : ℕ) : ℝ) = 1
      exact Nat.cast_one
    simpa only [hread, hk₀, hcost, Nat.cast_zero, zero_div, sub_zero, add_zero] using hlim
  obtain ⟨v, _, _, _, M, hM, hlim₀⟩ :=
    optimal_fill_rate emptyMargins emptyMargins 0 hk emptyDirections
  have hv : l1Norm v = 0 := by
    unfold l1Norm
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  have ht : Tendsto (fun w : ℕ => (M w : ℝ) / w) atTop (𝓝 0) := by
    simpa only [hk₀, hv, Nat.cast_zero, zero_div, sub_zero, add_zero] using hlim₀
  have he : (fun w : ℕ => (M w : ℝ) / w) =ᶠ[atTop] (fun w : ℕ => (N w : ℝ) / w) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with w hw
    have hw₀ : 0 < w := hw
    rw [le_antisymm ((hM w hw₀).2.1 _ (hN w hw₀).1) ((hN w hw₀).2 _ (hM w hw₀).1)]
  have hbad : (0 : ℝ) = 1 := tendsto_nhds_unique (ht.congr' he) hlim₁
  exact zero_ne_one hbad

def rateFamily : Registration rateArena (type_of% @compressed_fill_rate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compressed_fill_rate, one, rate_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rate_rejected
  dependence := depends


def hullRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_count_hull) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.ClassCountFillRate.rectangle_count_hull.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ClassCountFillRate.hullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hullArena⟩
  objectArena := .source ⟨hullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hullArena ⟨hullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ClassCountFillRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def rateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compressed_fill_rate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.ClassCountFillRate.compressed_fill_rate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ClassCountFillRate.rateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rateArena⟩
  objectArena := .source ⟨rateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rateArena ⟨rateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ClassCountFillRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "body", "body", "arg", "body", "arg", "arg", "arg", "body", "arg", "arg",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.ClassCountFillRate
