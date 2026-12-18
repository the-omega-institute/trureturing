import D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Mechanism

/-! Source-realized audits of the disc-cover module. The inversion of a disc reads `|ϱ|` in its
hypothesis, and the reading `ϱ` fails at `w = 1`, `ϱ = -2`; the containment criterion is read
twice, through `ϱ` in `0 ≤ ϱ` (the constant reading `0` fails at `z = 1`, `ϱ = -1`, `m = 0`,
`R = 0`) and through `‖z + 1‖` in `ϱ < ‖z + 1‖` (the constant reading `3` fails at `z = 0`,
`ϱ = 2`, `m = 0`, `R = -10`); the ray criterion reads `y` in `y ≠ 0`, and the constant reading `1`
fails at `y = z = 0`, `ϱ = 0`; the disc-cover criterion reads the rational start `q` as it enters
the mirror-line orbit, and the constant reading `1` fails at the multiplier `-2` with the real
embedding, one cell `Set.univ` and the single disc `closedBall 1 1`, where every hypothesis holds.
Two specialisations of the criterion are compiled at the end. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen rhs_ten)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric

universe u v

/-! ### `image_inv_closedBall`: the bound `|ϱ|` in the hypothesis -/

namespace InvBall

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-- The absolute value of the radius. -/
def actual : Realization family :=
  realize family (fun _ _ ϱ => |ϱ|) (fun e => nomatch e)

/-- The radius itself. -/
private def rejected : Realization family :=
  realize family (fun _ _ ϱ => ϱ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ {w : ℂ} {ϱ : ℝ}, X.readout () () ϱ < ‖w‖ →
    (fun u : ℂ => u⁻¹) '' closedBall w ϱ =
      closedBall ((starRingEnd ℂ) w / ((‖w‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)) (ϱ / (‖w‖ ^ 2 - ϱ ^ 2))

/-- At `w = 1`, `ϱ = -2` the left side is empty and the right side contains its centre. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have H := h (w := 1) (ϱ := -2) (by simp only [rejected, realize]; norm_num)
  have hc : (starRingEnd ℂ) 1 / ((‖(1 : ℂ)‖ ^ 2 - (-2) ^ 2 : ℝ) : ℂ) ∈
      closedBall ((starRingEnd ℂ) 1 / ((‖(1 : ℂ)‖ ^ 2 - (-2) ^ 2 : ℝ) : ℂ))
        ((-2) / (‖(1 : ℂ)‖ ^ 2 - (-2) ^ 2)) := mem_closedBall_self (by norm_num)
  rw [← H] at hc
  obtain ⟨x, hx, -⟩ := hc
  rw [mem_closedBall] at hx
  linarith [dist_nonneg (x := x) (y := 1)]

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change |(0 : ℝ)| ≠ |(1 : ℝ)|
  norm_num

def source : Registration arena (type_of% @image_inv_closedBall) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @image_inv_closedBall,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_inv_closedBall) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.image_inv_closedBall.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.InvBall.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InvBall

/-! ### `two_div_add_one_closedBall_subset_iff`: the radius in `0 ≤ ϱ` -/

namespace ContainNonneg

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

/-- The radius. -/
def actual : Realization family :=
  realize family (fun _ _ ϱ => ϱ) (fun e => nomatch e)

/-- The constant `0`, which makes the sign hypothesis trivial. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ {z m : ℂ} {ϱ R : ℝ}, 0 ≤ X.readout () () ϱ → ϱ < ‖z + 1‖ →
    ((∀ s : ℂ, ‖s - z‖ ≤ ϱ → ‖2 / (s + 1) - m‖ ≤ R) ↔
      ‖2 * (starRingEnd ℂ) (z + 1) - m * ((‖z + 1‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ
        ≤ R * (‖z + 1‖ ^ 2 - ϱ ^ 2))

/-- At `z = 1`, `ϱ = -1`, `m = 0`, `R = 0` the left side is vacuous and the right side reads
`2 ≤ 0`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
  have H := (h (z := 1) (m := 0) (ϱ := -1) (R := 0) (by simp only [rejected, realize]; rfl)
    (by rw [h2]; norm_num)).1 (fun s hs => absurd hs (by linarith [norm_nonneg (s - 1)]))
  rw [h2] at H
  norm_num at H

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  norm_num

def source : Registration arena (type_of% @two_div_add_one_closedBall_subset_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @two_div_add_one_closedBall_subset_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_div_add_one_closedBall_subset_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.two_div_add_one_closedBall_subset_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.ContainNonneg.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContainNonneg

/-! ### `two_div_add_one_closedBall_subset_iff`: the distance `‖z + 1‖` to the pole -/

namespace ContainPole

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The distance from the centre to the pole `-1`. -/
def actual : Realization family :=
  realize family (fun _ _ z => ‖z + 1‖) (fun e => nomatch e)

/-- The constant `3`. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (3 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ {z m : ℂ} {ϱ R : ℝ}, 0 ≤ ϱ → ϱ < X.readout () () z →
    ((∀ s : ℂ, ‖s - z‖ ≤ ϱ → ‖2 / (s + 1) - m‖ ≤ R) ↔
      ‖2 * (starRingEnd ℂ) (z + 1) - m * ((‖z + 1‖ ^ 2 - ϱ ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ
        ≤ R * (‖z + 1‖ ^ 2 - ϱ ^ 2))

/-- At `z = 0`, `ϱ = 2`, `m = 0`, `R = -10` the left side fails at the pole `s = -1`, where
`2 / 0 = 0`, and the right side reads `6 ≤ 30`. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have H := (h (z := 0) (m := 0) (ϱ := 2) (R := -10) (by norm_num)
    (by simp only [rejected, realize]; norm_num)).2 (by norm_num)
  have := H (-1) (by norm_num)
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ) + 1‖ ≠ ‖(1 : ℂ) + 1‖
  norm_num

def source : Registration arena (type_of% @two_div_add_one_closedBall_subset_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @two_div_add_one_closedBall_subset_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_div_add_one_closedBall_subset_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.two_div_add_one_closedBall_subset_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.ContainPole.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContainPole

/-! ### `forall_pos_lt_norm_mul_sub_iff`: the direction `y` in `y ≠ 0` -/

namespace RayDisc

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ)

/-- The direction of the ray. -/
def actual : Realization family :=
  realize family (fun _ _ y => y) (fun e => nomatch e)

/-- The constant `1`, which makes the hypothesis trivial. -/
private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℂ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law X := ∀ {y : ℂ}, X.readout () () y ≠ 0 → ∀ (z : ℂ) (ϱ : ℝ),
    (∀ x : ℝ, 0 < x → ϱ < ‖y * (x : ℂ) - z‖) ↔
      (((starRingEnd ℂ) y * z).re ≤ 0 ∧ ϱ ≤ ‖z‖) ∨
        ϱ * ‖y‖ < |((starRingEnd ℂ) y * z).im|

/-- At `y = z = 0`, `ϱ = 0` the left side fails and the first alternative of the right side
holds. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have H := h (y := 0) (by simp only [rejected, realize]; exact one_ne_zero) 0 0
  have hr : (((starRingEnd ℂ) 0 * (0 : ℂ)).re ≤ 0 ∧ (0 : ℝ) ≤ ‖(0 : ℂ)‖) := by simp
  have := H.2 (Or.inl hr) 1 one_pos
  simp at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℂ) ≠ 1
  exact zero_ne_one

def source : Registration arena (type_of% @forall_pos_lt_norm_mul_sub_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @forall_pos_lt_norm_mul_sub_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forall_pos_lt_norm_mul_sub_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.forall_pos_lt_norm_mul_sub_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.RayDisc.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RayDisc

/-! ### `mirrorStep_hits_iff_of_discCover`: the real start -/

namespace Cover

abbrev arena : Arena where
  signature := MirrorConjugateDisc.Ray.family
  Law X := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {α : Type u} {ι : Type v}
    (J : α → Set ℚ⟮lam⟯) (z : α → ι → ℂ) (ϱ : α → ι → ℝ),
    (∃ a, (1 : ℚ⟮lam⟯) ∈ J a ∧ ∀ i, ‖1 - z a i‖ ≤ ϱ a i) →
    (∃ a, (2 : ℚ⟮lam⟯) ∈ J a ∧ ∀ i, ‖2 - z a i‖ ≤ ϱ a i) →
    (∀ a, ∀ t ∈ J a, (∀ i, ‖σ t - z a i‖ ≤ ϱ a i) →
      ∃ b, (AdjoinSimple.gen ℚ lam)⁻¹ * t + 2 ∈ J b ∧ ∀ i, ∃ j,
        ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹ * z a j + 2 - z b i‖
          + ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ * ϱ a j ≤ ϱ b i) →
    (∀ a, ∀ t ∈ J a, (∀ i, ‖σ t - z a i‖ ≤ ϱ a i) →
      ∃ b, 2 / (t + 1) ∈ J b ∧ ∀ i, ∃ j, ϱ a j < ‖z a j + 1‖ ∧
        ‖2 * (starRingEnd ℂ) (z a j + 1)
            - z b i * ((‖z a j + 1‖ ^ 2 - ϱ a j ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ a j
          ≤ ϱ b i * (‖z a j + 1‖ ^ 2 - ϱ a j ^ 2)) →
    (∀ a, ∀ x : ℚ, 0 < x → AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) ∈ J a →
      ∃ j, ϱ a j < ‖σ (AdjoinSimple.gen ℚ lam) * (x : ℂ) - z a j‖) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (X.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `-2`, the real embedding, one cell `Set.univ` and
the single disc `closedBall 1 1` pass every hypothesis (`hh` with equality `1/2 + 1/2 ≤ 1`,
`hc` reading `3 ≤ 3`, the ray `-2 x` staying at distance `2 x + 1 > 1` from `1`), and `10` would
be on the trivial list. -/
theorem rejected_law : ¬ arena.{u, v}.Law MirrorConjugateDisc.Ray.rejected := by
  intro h
  have hy : inclC (-2) (AdjoinSimple.gen ℚ (-2 : ℝ)) = -2 := by
    rw [inclC_gen]; push_cast; rfl
  refine rhs_ten ((h (inclC (-2)) (α := PUnit.{u + 1}) (ι := PUnit.{v + 1})
    (fun _ => Set.univ) (fun _ _ => 1) (fun _ _ => 1)
    ⟨PUnit.unit, Set.mem_univ _, fun _ => by norm_num⟩
    ⟨PUnit.unit, Set.mem_univ _, fun _ => by norm_num⟩ ?_ ?_ ?_ 10).1
    ⟨0, Or.inl (by simp [MirrorConjugateDisc.Ray.rejected, realize])⟩)
  · intro _ _ _ _
    refine ⟨PUnit.unit, Set.mem_univ _, fun _ => ⟨PUnit.unit, ?_⟩⟩
    rw [hy]; norm_num
  · intro _ _ _ _
    refine ⟨PUnit.unit, Set.mem_univ _, fun _ => ⟨PUnit.unit, by norm_num, ?_⟩⟩
    have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    have hc : (starRingEnd ℂ) ((1 : ℂ) + 1) = 2 := by rw [map_add, map_one]; norm_num
    rw [hc, h2]; norm_num
  · intro _ x hx _
    refine ⟨PUnit.unit, ?_⟩
    have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    rw [hy, show (-2 : ℂ) * ((x : ℚ) : ℂ) - 1 = ((-(2 * (x : ℝ) + 1) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith

def source : Registration arena.{u, v} (type_of% @mirrorStep_hits_iff_of_discCover.{u, v}) where
  actual := MirrorConjugateDisc.Ray.actual
  bridge := by simp only [MirrorConjugateDisc.Ray.actual, realize]
  variation := ⟨by simpa only [arena, MirrorConjugateDisc.Ray.actual, realize] using
      @mirrorStep_hits_iff_of_discCover.{u, v},
    MirrorConjugateDisc.Ray.rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    MirrorConjugateDisc.Ray.actual MirrorConjugateDisc.Ray.rejected rejected_law
  dependence := MirrorConjugateDisc.Ray.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_discCover.{u, v}) (Realization MirrorConjugateDisc.Ray.family) Unit
    Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.mirrorStep_hits_iff_of_discCover.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover.Cover.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MirrorConjugateDisc.Ray.family MirrorConjugateDisc.Ray.actual.readout
    MirrorConjugateDisc.Ray.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cover

/-! ### Two specialisations of the disc-cover criterion -/

/-- One disc for the whole ray: with `J := fun _ => Set.univ`, the criterion gives the form in
which every point of the plane is allowed in a cell, `hh` and `hc` are asked cell by cell, and the
ray condition is the right side of `forall_pos_lt_norm_mul_sub_iff` for one disc of each cell;
for `lam ≤ 0` the conclusion is the frozen `mirrorStep_hits_iff`. -/
example {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {α ι : Type*}
    (z : α → ι → ℂ) (ϱ : α → ι → ℝ)
    (h1 : ∃ a, ∀ i, ‖1 - z a i‖ ≤ ϱ a i)
    (h2 : ∃ a, ∀ i, ‖2 - z a i‖ ≤ ϱ a i)
    (hh : ∀ a, ∃ b, ∀ i, ∃ j,
      ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹ * z a j + 2 - z b i‖
        + ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ * ϱ a j ≤ ϱ b i)
    (hc : ∀ a, ∃ b, ∀ i, ∃ j, ϱ a j < ‖z a j + 1‖ ∧
      ‖2 * (starRingEnd ℂ) (z a j + 1)
          - z b i * ((‖z a j + 1‖ ^ 2 - ϱ a j ^ 2 : ℝ) : ℂ)‖ + 2 * ϱ a j
        ≤ ϱ b i * (‖z a j + 1‖ ^ 2 - ϱ a j ^ 2))
    (hray : ∀ a, ∃ j,
      (((starRingEnd ℂ) (σ (AdjoinSimple.gen ℚ lam)) * z a j).re ≤ 0 ∧ ϱ a j ≤ ‖z a j‖) ∨
        ϱ a j * ‖σ (AdjoinSimple.gen ℚ lam)‖
          < |((starRingEnd ℂ) (σ (AdjoinSimple.gen ℚ lam)) * z a j).im|)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | hl
  · exact mirrorStep_hits_iff (Or.inl hl) q
  have hg : σ (AdjoinSimple.gen ℚ lam) ≠ 0 := by
    refine (map_ne_zero σ).2 ?_
    intro h
    have : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = 0 := by rw [h]; rfl
    rw [AdjoinSimple.coe_gen] at this
    linarith
  refine mirrorStep_hits_iff_of_discCover σ (fun _ => Set.univ) z ϱ ?_ ?_ ?_ ?_ ?_ q
  · obtain ⟨a, ha⟩ := h1; exact ⟨a, Set.mem_univ _, ha⟩
  · obtain ⟨a, ha⟩ := h2; exact ⟨a, Set.mem_univ _, ha⟩
  · intro a _ _ _; obtain ⟨b, hb⟩ := hh a; exact ⟨b, Set.mem_univ _, hb⟩
  · intro a _ _ _; obtain ⟨b, hb⟩ := hc a; exact ⟨b, Set.mem_univ _, hb⟩
  · intro a x hx _
    obtain ⟨j, hj⟩ := hray a
    refine ⟨j, ?_⟩
    have := (forall_pos_lt_norm_mul_sub_iff hg (z a j) (ϱ a j)).mpr hj (x : ℝ)
      (by exact_mod_cast hx)
    have hcast : ((x : ℚ) : ℂ) = (((x : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]; exact this

/-- No discs: with `α := Unit`, `ι := Empty` and `J := fun _ => U`, the criterion is the frozen
ray criterion on `L = ℚ⟮lam⟯` with the identity embedding; the theorem's own embedding is the
real one here, and any embedding would do. -/
example {lam : ℝ} {U : Set ℚ⟮lam⟯} (h1U : (1 : ℚ⟮lam⟯) ∈ U) (h2U : (2 : ℚ⟮lam⟯) ∈ U)
    (hh : ∀ s ∈ U, ((RingHom.id ℚ⟮lam⟯) (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U)
    (hray : ∀ x : ℚ, 0 < x →
      (RingHom.id ℚ⟮lam⟯) (AdjoinSimple.gen ℚ lam) * (x : ℚ⟮lam⟯) ∉ U) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 :=
  mirrorStep_hits_iff_of_discCover (Complex.ofRealHom.comp (algebraMap ℚ⟮lam⟯ ℝ))
    (α := Unit) (ι := Empty) (fun _ => U) (fun _ e => e.elim) (fun _ e => e.elim)
    ⟨(), h1U, fun e => e.elim⟩ ⟨(), h2U, fun e => e.elim⟩
    (fun _ t ht _ => ⟨(), hh t ht, fun e => e.elim⟩)
    (fun _ t ht _ => ⟨(), hc t ht, fun e => e.elim⟩)
    (fun _ x hx hm => absurd hm (hray x hx)) q

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorDiscCover
