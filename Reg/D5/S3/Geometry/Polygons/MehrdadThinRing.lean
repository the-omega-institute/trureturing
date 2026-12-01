import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.MehrdadThinRing
import Mathlib.Tactic.IntervalCases
import Reg.Support.SingleDependentReadout

/-! Source-bound registrations for the thin-ring slice theorems. -/

namespace Reg.D5.S3.Geometry.Polygons.MehrdadThinRing

open _root_.MehrdadThinRing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
open scoped BigOperators Pointwise

private def rectangle : Set (ℝ × ℝ) :=
  Set.Icc 0 4 ×ˢ Set.Icc (-4) 4

private theorem rectangle_slice : Slice rectangle 0 4 0 (fun _ => 0) := by
  refine ⟨(convex_Icc 0 4).prod (convex_Icc (-4) 4), ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hv₁ hv₂
    have hv : (-4 : ℝ) ≤ v ∧ (v : ℝ) ≤ 4 := by
      constructor
      · exact_mod_cast (by omega : (-4 : ℤ) ≤ v)
      · exact_mod_cast (by omega : v ≤ (4 : ℤ))
    change ((0 : ℝ) ≤ u ∧ (u : ℝ) ≤ 4) ∧
      ((-4 : ℝ) ≤ v ∧ (v : ℝ) ≤ 4) ↔ (0 : ℤ) ≤ u ∧ u ≤ 4 - 0
    rw [and_iff_left hv]
    norm_cast
  all_goals simp [innerLeft]

private theorem rectangle_support (u v : ℤ) (h : embed (u, v) ∈ rectangle) :
    -4 ≤ u + v := by
  have hu' : (0 : ℝ) ≤ (u : ℝ) := h.1.1
  have hv' : (-4 : ℝ) ≤ (v : ℝ) := h.2.1
  have hu : (0 : ℤ) ≤ u := by exact_mod_cast hu'
  have hv : (-4 : ℤ) ≤ v := by exact_mod_cast hv'
  omega

private theorem rectangle_ring_origin : (0, 0) ∈ ring rectangle 0 := by
  refine ⟨by norm_num [rectangle, embed], ?_⟩
  intro h
  have hq : (-1, 0) ∈ box 1 (0, 0) := by norm_num [box]
  have hn := h (-1, 0) hq
  norm_num [rectangle, embed] at hn

private theorem rectangle_erosion_one : (1, 0) ∈ erosion rectangle 1 := by
  intro q hq
  rcases q with ⟨a, b⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hq
  change ((0 : ℝ) ≤ a ∧ (a : ℝ) ≤ 4) ∧ ((-4 : ℝ) ≤ b ∧ (b : ℝ) ≤ 4)
  have ha : 0 ≤ a ∧ a ≤ 4 := by constructor <;> omega
  have hb : -4 ≤ b ∧ b ≤ 4 := by constructor <;> omega
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private theorem zero_box (p : ℤ × ℤ) : box 0 p = {p} := by
  ext q
  simp [box, le_antisymm_iff, and_comm]

private theorem rectangle_count_origin : (neighbors rectangle 0 (0, 0)).card = 1 := by
  classical
  have h : ({(0, 0)} : Finset (ℤ × ℤ)).filter (· ∈ ring rectangle 0) = {(0, 0)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun hp => ⟨hp, hp ▸ rectangle_ring_origin⟩⟩
  rw [neighbors, zero_box, h, Finset.card_singleton]

private theorem rectangle_count_one : (neighbors rectangle 0 (1, 0)).card = 0 := by
  classical
  have h : (1, 0) ∉ ring rectangle 0 := fun hp => hp.2 rectangle_erosion_one
  simp [neighbors, zero_box, h]

namespace Diagonal

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℤ → ℤ) (fun _ => ℤ) (fun _ => ℤ)

def readout (_ : Unit) (p : signature.Params) (v : signature.State p) : ℤ :=
  innerLeft p.1 p.2 v

def actual : Realization signature := realize signature readout (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Set (ℝ × ℝ)} {n : ℕ} {W y : ℤ} {L : ℤ → ℤ}
    (_ : Slice K n W y L) {h x : ℤ},
    (∀ u v : ℤ, embed (u, v) ∈ K → h ≤ u + v) →
    2 * y ≤ W →
    (((x, y) ∈ ring K n ∧ x ≤ y) ↔
      L y ≤ x ∧ x ≤ min y (R.readout () ⟨n, L⟩ y - 1) ∧ h ≤ 2 * y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law rectangle_slice (h := -4) (x := 0) rectangle_support (by norm_num)).mp
    ⟨rectangle_ring_origin, le_rfl⟩
  norm_num [rejected, realize] at h

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.diagonal_truncation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_truncation, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨⟨0, id⟩, 0, 1, ?_⟩
    norm_num [actual, realize, readout, innerLeft]

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.diagonal_truncation) (Realization signature) Unit Unit := {
  unitName := `MehrdadThinRing.diagonal_truncation.«Reg.D5.S3.Geometry.Polygons.MehrdadThinRing/Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Diagonal.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Diagonal.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.MehrdadThinRing
    definition := none
    coordinates := #[1, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Diagonal

private abbrev countSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Set (ℝ × ℝ), ℕ)
    (fun _ => ℤ × ℤ) (fun _ => ℕ)

def countReadout (_ : Unit) (p : countSignature.Params) (center : countSignature.State p) : ℕ :=
  (neighbors p.1 p.2 center).card

def countActual : Realization countSignature :=
  realize countSignature countReadout (fun e => nomatch e)

private def countRejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem count_dependence : ObservationalDependence countSignature countActual := by
  intro role
  refine ⟨⟨rectangle, 0⟩, (0, 0), (1, 0), ?_⟩
  change (neighbors rectangle 0 (0, 0)).card ≠ (neighbors rectangle 0 (1, 0)).card
  simp [rectangle_count_origin, rectangle_count_one]

namespace Concavity

abbrev arena : Arena where
  signature := countSignature
  Law R := ∀ {K : Set (ℝ × ℝ)} {n : ℕ} {W y : ℤ} {L : ℤ → ℤ}
    (_ : Slice K n W y L),
    ConcaveOn ℝ Set.univ (overlapProfile n L y) ∧
      ∀ x : ℤ, L y ≤ x → x ≤ innerLeft n L y - 1 →
        overlapProfile n L y x = (R.readout () ⟨K, n⟩ (x, y) : ℝ)

private theorem rejected_law : ¬ arena.Law countRejected := by
  intro law
  have h₁ := (overlap_count_concave rectangle_slice).2 0 (by norm_num) (by norm_num [innerLeft])
  have h₂ := (law rectangle_slice).2 0 (by norm_num) (by norm_num [innerLeft])
  rw [rectangle_count_origin] at h₁
  norm_num [countRejected, realize] at h₂
  norm_num at h₁
  exact one_ne_zero (h₁.symm.trans h₂)

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.overlap_count_concave) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@overlap_count_concave, countRejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    countActual countRejected rejected_law
  dependence := count_dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.overlap_count_concave) (Realization countSignature) Unit Unit := {
  unitName := `MehrdadThinRing.overlap_count_concave.«Reg.D5.S3.Geometry.Polygons.MehrdadThinRing/Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Concavity.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Concavity.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize countSignature countReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.MehrdadThinRing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Concavity

namespace Endpoints

abbrev arena : Arena where
  signature := countSignature
  Law R := ∀ {K : Set (ℝ × ℝ)} {n : ℕ} {W y : ℤ} {L : ℤ → ℤ}
    (_ : Slice K n W y L) {x : ℤ}, L y ≤ x → x ≤ innerLeft n L y - 1 →
    min (neighbors K n (L y, y)).card (neighbors K n (innerLeft n L y - 1, y)).card ≤
      R.readout () ⟨K, n⟩ (x, y)

private theorem rejected_law : ¬ arena.Law countRejected := by
  intro law
  have h := law rectangle_slice (x := 0) (by norm_num) (by norm_num [innerLeft])
  change min (neighbors rectangle 0 (0, 0)).card
    (neighbors rectangle 0 (innerLeft 0 (fun _ => 0) 0 - 1, 0)).card ≤ 0 at h
  have he : innerLeft 0 (fun _ => 0) 0 - 1 = 0 := by norm_num [innerLeft]
  rw [he, rectangle_count_origin] at h
  exact (by decide : ¬ min 1 1 ≤ 0) h

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.endpoint_lower_bound) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@endpoint_lower_bound, countRejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    countActual countRejected rejected_law
  dependence := count_dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.endpoint_lower_bound) (Realization countSignature) Unit Unit := {
  unitName := `MehrdadThinRing.endpoint_lower_bound.«Reg.D5.S3.Geometry.Polygons.MehrdadThinRing/Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Endpoints.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Endpoints.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize countSignature countReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.MehrdadThinRing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Endpoints

private abbrev seg (a b : ℝ) := segment ℝ (0 : ℝ × ℝ) (a, b)

private theorem hull2_eq :
    hull 2 = {(0, 5)} + (seg 0 2 + (seg 1 (-2) + (seg 2 (-2) + (seg 2 0 +
      (seg 2 2 + (seg 1 2 + (seg 2 (-1) + seg 2 1))))))) := by
  unfold hull
  dsimp only
  rw [show directions 2 = {(0, 1), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1)}
    by decide]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  change {embed (0, 5)} +
    (segment ℝ (0 : ℝ × ℝ) (embed (0, 2)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (1, -2)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (2, -2)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (2, 0)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (2, 2)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (1, 2)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (2, -1)) +
    (segment ℝ (0 : ℝ × ℝ) (embed (2, 1)))))))))) = _
  norm_num [embed, seg]

private theorem hull2_coefficients (p : ℝ × ℝ) :
    p ∈ hull 2 ↔ ∃ t0 t1 t2 t3 t4 t5 t6 t7, t0 ∈ Set.Icc (0 : ℝ) 1 ∧ t1 ∈ Set.Icc (0 : ℝ) 1 ∧ t2 ∈ Set.Icc (0 : ℝ) 1 ∧ t3 ∈ Set.Icc (0 : ℝ) 1 ∧ t4 ∈ Set.Icc (0 : ℝ) 1 ∧ t5 ∈ Set.Icc (0 : ℝ) 1 ∧ t6 ∈ Set.Icc (0 : ℝ) 1 ∧ t7 ∈ Set.Icc (0 : ℝ) 1 ∧
      (0, 5) + (t0 • ((0, 2) : ℝ × ℝ) + (t1 • ((1, -2) : ℝ × ℝ) + (t2 • ((2, -2) : ℝ × ℝ) + (t3 • ((2, 0) : ℝ × ℝ) + (t4 • ((2, 2) : ℝ × ℝ) + (t5 • ((1, 2) : ℝ × ℝ) + (t6 • ((2, -1) : ℝ × ℝ) + (t7 • ((2, 1) : ℝ × ℝ))))))))) = p := by
  rw [hull2_eq]
  simp only [Set.mem_add, Set.mem_singleton_iff, segment_eq_image, smul_zero,
    zero_add, Set.mem_image]
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨t0, h0, rfl⟩, _, ⟨_, ⟨t1, h1, rfl⟩, _, ⟨_, ⟨t2, h2, rfl⟩, _, ⟨_, ⟨t3, h3, rfl⟩, _, ⟨_, ⟨t4, h4, rfl⟩, _, ⟨_, ⟨t5, h5, rfl⟩, _, ⟨_, ⟨t6, h6, rfl⟩, _, ⟨t7, h7, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hp⟩
    exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, h0, h1, h2, h3, h4, h5, h6, h7, hp⟩
  · rintro ⟨t0, t1, t2, t3, t4, t5, t6, t7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    exact ⟨_, rfl, _, ⟨_, ⟨t0, h0, rfl⟩, _, ⟨_, ⟨t1, h1, rfl⟩, _, ⟨_, ⟨t2, h2, rfl⟩, _, ⟨_, ⟨t3, h3, rfl⟩, _, ⟨_, ⟨t4, h4, rfl⟩, _, ⟨_, ⟨t5, h5, rfl⟩, _, ⟨_, ⟨t6, h6, rfl⟩, _, ⟨t7, h7, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem hull2_bounds {x y : ℝ} (hp : (x, y) ∈ hull 2) :
    0 ≤ x ∧ 0 ≤ y ∧ 4 ≤ x + y ∧ 5 ≤ 2 * x + y ∧ -8 ≤ x - y ∧ -7 ≤ 2 * x - y := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, ⟨h0l, h0r⟩, ⟨h1l, h1r⟩, ⟨h2l, h2r⟩, ⟨h3l, h3r⟩, ⟨h4l, h4r⟩, ⟨h5l, h5r⟩, ⟨h6l, h6r⟩, ⟨h7l, h7r⟩, he⟩ :=
    (hull2_coefficients (x, y)).mp hp
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def left2 (v : ℤ) : ℤ :=
  if v = 1 ∨ v = 11 then 3
  else if v = 2 ∨ v = 10 then 2
  else if v ≤ 4 ∨ 8 ≤ v then 1
  else 0

private theorem hull2_left {v : ℤ} (hv₁ : 1 ≤ v) (hv₂ : v ≤ 11) :
    embed (left2 v, v) ∈ hull 2 := by
  apply (hull2_coefficients _).mpr
  interval_cases v
  case' «1» => refine ⟨0, 1, 1, 0, 0, 0, 0, 0, ?_⟩
  case' «2» => refine ⟨0, 1, 1/2, 0, 0, 0, 0, 0, ?_⟩
  case' «3» => refine ⟨0, 1, 0, 0, 0, 0, 0, 0, ?_⟩
  case' «4» => refine ⟨0, 0, 1/2, 0, 0, 0, 0, 0, ?_⟩
  case' «5» => refine ⟨0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  case' «6» => refine ⟨1/2, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  case' «7» => refine ⟨1, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  case' «8» => refine ⟨1/2, 0, 0, 0, 0, 1, 0, 0, ?_⟩
  case' «9» => refine ⟨1, 0, 0, 0, 0, 1, 0, 0, ?_⟩
  case' «10» => refine ⟨1, 0, 0, 0, 1/2, 1, 0, 0, ?_⟩
  case' «11» => refine ⟨1, 0, 0, 0, 1, 1, 0, 0, ?_⟩
  all_goals
    norm_num [Set.mem_Icc, embed, left2, Prod.add_def, Prod.smul_def, smul_eq_mul]

private theorem hull2_reflect {x y : ℝ} (hp : (x, y) ∈ hull 2) :
    (12 - x, y) ∈ hull 2 := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, h0, h1, h2, h3, h4, h5, h6, h7, he⟩ :=
    (hull2_coefficients _).mp hp
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
  have flip {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine (hull2_coefficients _).mpr ⟨t0, 1 - t5, 1 - t4, 1 - t3, 1 - t2, 1 - t1, 1 - t7,
    1 - t6, h0, flip h5, flip h4, flip h3, flip h2, flip h1, flip h7, flip h6, ?_⟩
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    linarith

private theorem hull2_row (u v : ℤ) (hv₁ : 1 ≤ v) (hv₂ : v ≤ 11) :
    embed (u, v) ∈ hull 2 ↔ left2 v ≤ u ∧ u ≤ 12 - left2 v := by
  constructor
  · intro hp
    have lower {a b : ℤ} (h₁ : 1 ≤ b) (h₂ : b ≤ 11)
        (hm : embed (a, b) ∈ hull 2) : left2 b ≤ a := by
      have hm' : ((a : ℝ), (b : ℝ)) ∈ hull 2 := hm
      obtain ⟨ha, _, h1, h2, h3, h4⟩ := hull2_bounds hm'
      have ha' : (0 : ℤ) ≤ a := by exact_mod_cast ha
      have h1' : (4 : ℤ) ≤ a + b := by exact_mod_cast h1
      have h2' : (5 : ℤ) ≤ 2 * a + b := by exact_mod_cast h2
      have h3' : (-8 : ℤ) ≤ a - b := by exact_mod_cast h3
      have h4' : (-7 : ℤ) ≤ 2 * a - b := by exact_mod_cast h4
      interval_cases b <;> norm_num [left2] <;> omega
    have href : embed (12 - u, v) ∈ hull 2 := by
      simpa [embed] using (hull2_reflect hp : ((12 - (u : ℝ)), (v : ℝ)) ∈ hull 2)
    exact ⟨lower hv₁ hv₂ hp, by have := lower hv₁ hv₂ href; omega⟩
  · rintro ⟨hl, hr⟩
    have hleft := hull2_left hv₁ hv₂
    have hright : embed (12 - left2 v, v) ∈ hull 2 := by
      simpa [embed] using (hull2_reflect hleft : (12 - (left2 v : ℝ), (v : ℝ)) ∈ hull 2)
    have hconv : Convex ℝ (hull 2) := by
      unfold hull
      exact (convex_singleton _).add (convex_sum _ fun _ _ => convex_segment _ _)
    have hspan : (u : ℝ) ∈ segment ℝ (left2 v : ℝ) ((12 - left2 v : ℤ) : ℝ) := by
      rw [segment_eq_Icc (by exact_mod_cast hl.trans hr)]
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    rcases hspan with ⟨a, b, ha, hb, hab, hEq⟩
    have hp := hconv hleft hright ha hb hab
    convert hp using 1
    apply Prod.ext
    · simpa [embed, smul_eq_mul] using hEq.symm
    · simp [embed, smul_eq_mul, ← add_mul, hab]

private theorem hull2_hull_count :
    2 * 2 * 2 + 2 * 2 + 1 ≤ (hullNeighbors (hull 2) 2 (left2 6, 6)).card := by
  classical
  let points := (box 2 (0, 6)).filter fun q => left2 q.2 ≤ q.1
  have hc : points.card = 13 := by decide
  change 13 ≤ (hullNeighbors (hull 2) 2 (0, 6)).card
  rw [← hc]
  apply Finset.card_le_card
  rintro ⟨u, v⟩ hp
  have h := Finset.mem_filter.mp hp
  have hbox := h.1
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hbox
  have hv₁ : 4 ≤ v := by omega
  have hv₂ : v ≤ 8 := by omega
  change (u, v) ∈ (box 2 (0, 6)).filter _
  apply Finset.mem_filter.mpr
  refine ⟨h.1, (hull2_row _ _ (by omega) (by omega)).mpr ⟨h.2, ?_⟩⟩
  interval_cases v <;> norm_num [left2] <;> omega

private theorem hull2_ring : (0, 6) ∈ ring (hull 2) 2 := by
  have h := (hull2_row 0 6 (by decide) (by decide)).mpr (by decide)
  refine ⟨h, fun he => ?_⟩
  have hp := he (-3, 6) (by decide)
  have hx := ((hull2_row (-3) 6 (by decide) (by decide)).mp hp).1
  norm_num [left2] at hx

namespace Sector

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℤ × ℤ) (fun _ => ℕ)

def readout (_ : Unit) (n : signature.Params) (center : signature.State n) : ℕ :=
  (neighbors (hull n) n center).card

def actual : Realization signature := realize signature readout (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {W y h x : ℤ} {L : ℤ → ℤ},
    (∀ u v : ℤ, y - (2 * n + 1 : ℕ) ≤ v → v ≤ y + (2 * n + 1 : ℕ) →
      (embed (u, v) ∈ hull n ↔ L v ≤ u ∧ u ≤ W - L v)) →
    (∀ v ∈ Finset.Icc (y - n) (y + n), 2 * innerLeft n L v ≤ W) →
    (∀ v ∈ Finset.Icc (y - n) (y + n), L v ≤ L y + n + 1) →
    (∀ v ∈ Finset.Icc (y - n) (y + n), innerLeft n L y ≤ innerLeft n L v + n + 1) →
    (∀ v ∈ Finset.Icc (y - n) (y + n), innerLeft n L y - 1 + n + innerLeft n L v ≤ W) →
    2 * n * n + 2 * n + 1 ≤ (hullNeighbors (hull n) n (L y, y)).card →
    (∀ u v : ℤ, embed (u, v) ∈ hull n → h ≤ u + v) →
    2 * y ≤ W → x ≤ y → (x, y) ∈ ring (hull n) n →
    2 * n * n + 2 * n + 1 ≤ R.readout () n (x, y)

private theorem at_hull2 {R : Realization signature} (law : arena.Law R) :
    13 ≤ R.readout () 2 (0, 6) := by
  refine law (n := 2) (W := 12) (y := 6) (h := 0) (x := 0) (L := left2)
    ?_ ?_ ?_ ?_ ?_ hull2_hull_count ?_ (by decide) (by decide) hull2_ring
  · intro u v hv₁ hv₂
    exact hull2_row u v (by simpa using hv₁) (by simpa using hv₂)
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hl : 4 ≤ v := by omega
    have hr : v ≤ 8 := by omega
    interval_cases v <;> decide
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hl : 4 ≤ v := by omega
    have hr : v ≤ 8 := by omega
    interval_cases v <;> decide
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hl : 4 ≤ v := by omega
    have hr : v ≤ 8 := by omega
    interval_cases v <;> decide
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hl : 4 ≤ v := by omega
    have hr : v ≤ 8 := by omega
    interval_cases v <;> decide
  · intro u v hp
    have hp' : ((u : ℝ), (v : ℝ)) ∈ hull 2 := hp
    obtain ⟨hu, hv, _⟩ := hull2_bounds hp'
    exact_mod_cast add_nonneg hu hv

private theorem rejected_law : ¬ arena.Law rejected :=
  fun law => (by decide : ¬ 13 ≤ 0) (at_hull2 law)

private theorem actual_law : arena.Law actual := @sector_core

private theorem far_count : (neighbors (hull 2) 2 (-10, 6)).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ hp
  have ⟨hbox, hring⟩ := Finset.mem_filter.mp hp
  have hp' : ((u : ℝ), (v : ℝ)) ∈ hull 2 := hring.1
  have hu : (0 : ℤ) ≤ u := by exact_mod_cast (hull2_bounds hp').1
  simp only [box, Finset.mem_product, Finset.mem_Icc] at hbox
  omega

def binding : Registration arena (type_of% @_root_.MehrdadThinRing.sector_core) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨2, (0, 6), (-10, 6), ?_⟩
    change (neighbors (hull 2) 2 (0, 6)).card ≠ (neighbors (hull 2) 2 (-10, 6)).card
    rw [far_count]
    have hc : 13 ≤ (neighbors (hull 2) 2 (0, 6)).card := at_hull2 actual_law
    omega

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadThinRing.sector_core) (Realization signature) Unit Unit := {
  unitName := `MehrdadThinRing.sector_core.«Reg.D5.S3.Geometry.Polygons.MehrdadThinRing/Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Sector.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.MehrdadThinRing.Sector.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.MehrdadThinRing
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Sector

end
end Reg.D5.S3.Geometry.Polygons.MehrdadThinRing
