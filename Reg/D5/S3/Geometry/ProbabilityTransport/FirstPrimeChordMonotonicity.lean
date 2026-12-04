import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

/-! A source-bound height readout for the two active first-prime responses. -/

noncomputable section

open Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p t => chordHeight p.1 p.2.1 p.2.2.1 p.2.2.2 t)
    (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b d t x : ℝ}, 0 < a → a < b → 0 < d → 0 < t →
    log 2 < a*t → b*(t+d) < log 3 →
    sinh (a*t-log 2) < x → x < sinh (b*t-log 2) →
    let read := fun v => R.readout () ⟨a,b,d,x⟩ v
    deriv read t < 0

private theorem bridge : (type_of% @derivative_neg) ↔ arena.Law actual := Iff.rfl

private def sampleAbscissa : ℝ :=
  (sinh ((4/5) * 1 - log 2) + sinh ((9/10) * 1 - log 2))/2

private theorem sample_bracket :
    sinh ((4/5) * 1 - log 2) < sampleAbscissa ∧
    sampleAbscissa < sinh ((9/10) * 1 - log 2) := by
  have h := Real.sinh_strictMono (show (4/5 : ℝ)*1-log 2 < (9/10)*1-log 2 by linarith)
  unfold sampleAbscissa
  constructor <;> linarith

private theorem sample_law (R : Realization signature) (h : arena.Law R) :
    deriv (fun v => R.readout () ⟨4/5,9/10,1/10,sampleAbscissa⟩ v) 1 < 0 := by
  exact h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [Real.log_two_lt_d9]) (by linarith only [Real.log_three_gt_d9])
    sample_bracket.1 sample_bracket.2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := sample_law rejected h
  simpa [rejected,realize] using hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  by_contra! h
  let p : signature.Params := ⟨4/5,9/10,1/10,sampleAbscissa⟩
  have eq : (fun t => actual.readout () p t) = fun _ => actual.readout () p 0 := by
    funext t
    have hi : i = () := Subsingleton.elim _ _
    simpa [hi] using h p t 0
  have hs : deriv (fun t => actual.readout () p t) 1 < 0 :=
    sample_law actual (bridge.mp (@derivative_neg))
  rw [eq,deriv_const] at hs
  exact lt_irrefl _ hs

def source : Registration arena (type_of% @derivative_neg) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@derivative_neg), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@derivative_neg) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SweptUpperSupport

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p x => upperSupport p.1 p.2.1 p.2.2.1 p.2.2.2 x)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    a < b → 0 < d → 0 < t₀ → t₀ ≤ t₁ →
    log 2 < a*t₀ → b*(t₁+d)<log 3 →
    a ∈ rates → b ∈ rates → rates ⊆ Set.Icc a b →
    let A := response a d t₀
    let B := response b d t₀
    let C := fun x : ℝ => B.2 + (B.2-A.2)/(B.1-A.1)*(x-B.1)
    let R₀ := fun x : ℝ => B.2/B.1*x
    let L := upperSupport a b d t₀
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    let T := convexHull ℝ (startVertices a b d t₀)
    T ⊆ K ∧ 0 ≤ L 0 ∧ (∀ p ∈ K, p.2 ≤ L p.1) ∧
      ∀ x ∈ Set.Icc A.1 B.1,
        R.readout () ⟨a,b,d,t₀⟩ x = max (C x) (R₀ x) ∧ (x,L x) ∈ T

private theorem bridge : (type_of% @upper_boundary) ↔ arena.Law actual := Iff.rfl

private def parameters : signature.Params := ⟨4/5, 9/10, 1/10, 1⟩

private def slow : ℝ × ℝ := response (4/5) (1/10) 1

private def fast : ℝ × ℝ := response (9/10) (1/10) 1

private theorem first_lt : slow.1 < fast.1 := by
  change sinh ((4/5 : ℝ)*1-log 2) < sinh ((9/10 : ℝ)*1-log 2)
  exact sinh_strictMono (by linarith)

private theorem second_lt : slow.2 < fast.2 := by
  change sinh ((4/5 : ℝ)*(1+1/10)-log 2) < sinh ((9/10 : ℝ)*(1+1/10)-log 2)
  exact sinh_strictMono (by linarith)

private theorem fast_first_pos : 0 < fast.1 := by
  change 0 < sinh ((9/10 : ℝ)*1-log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem fast_second_pos : 0 < fast.2 := by
  change 0 < sinh ((9/10 : ℝ)*(1+1/10)-log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem sample_value (R : Realization signature) (h : arena.Law R) :
    R.readout () parameters fast.1 = fast.2 := by
  have bounds : ({4/5, 9/10} : Set ℝ) ⊆ Set.Icc (4/5) (9/10) := by
    intro s hs
    rcases hs with rfl | rfl <;> norm_num
  have hsample := h (rates := {4/5,9/10}) (a := 4/5) (b := 9/10)
    (d := 1/10) (t₀ := 1) (t₁ := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [Real.log_two_lt_d9])
    (by linarith only [Real.log_three_gt_d9]) (by simp) (by simp) bounds
  have hs := (hsample.2.2.2 fast.1 ⟨first_lt.le, le_rfl⟩).1
  change R.readout () parameters fast.1 =
    max (fast.2+(fast.2-slow.2)/(fast.1-slow.1)*(fast.1-fast.1)) (fast.2/fast.1*fast.1) at hs
  simpa [div_mul_cancel₀ _ fast_first_pos.ne'] using hs

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := sample_value rejected h
  change 0 = fast.2 at bad
  exact fast_second_pos.ne' bad.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨parameters, fast.1, fast.1+1, ?_⟩
  intro eq
  have hi : i = () := Subsingleton.elim _ _
  subst i
  change fast.2 + min ((fast.2-slow.2)/(fast.1-slow.1)) (fast.2/fast.1)*(fast.1-fast.1) =
    fast.2 + min ((fast.2-slow.2)/(fast.1-slow.1)) (fast.2/fast.1)*((fast.1+1)-fast.1) at eq
  have hp : 0 < min ((fast.2-slow.2)/(fast.1-slow.1)) (fast.2/fast.1) :=
    lt_min (div_pos (sub_pos.mpr second_lt) (sub_pos.mpr first_lt))
      (div_pos fast_second_pos fast_first_pos)
  rw [sub_self, add_sub_cancel_left, mul_zero, add_zero, mul_one] at eq
  linarith only [hp, eq]

def source : Registration arena (type_of% @upper_boundary) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@upper_boundary), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@upper_boundary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.SweptUpperSupport.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.SweptUpperSupport.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
    definition := none
    coordinates := #[1, 2, 3, 4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 22
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SweptUpperSupport

namespace SweptLowerRay

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p x => lowerRay p.1 p.2.1 p.2.2 x) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    0 < d → 0 < t₀ → t₀ ≤ t₁ → log 2 < a * t₀ → b * (t₁ + d) ≤ log 3 →
    b ∈ rates → rates ⊆ Set.Icc a b →
    let F := response b d t₁
    let L := lowerRay b d t₁
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    0 < F.1 ∧
      (∀ p ∈ K, p.1 ∈ Set.Icc 0 F.1 ∧ L p.1 ≤ p.2) ∧
      ∀ x ∈ Set.Icc 0 F.1,
        (x, R.readout () ⟨b, d, t₁⟩ x) ∈ segment ℝ 0 F ∧ (x, L x) ∈ K

private theorem bridge : (type_of% @lower_boundary) ↔ arena.Law actual := Iff.rfl

private def parameters : signature.Params := ⟨9/10, 1/10, 1⟩

private def fast : ℝ × ℝ := response (9/10) (1/10) 1

private theorem fast_first_pos : 0 < fast.1 := by
  change 0 < sinh ((9/10 : ℝ) * 1 - log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem fast_second_pos : 0 < fast.2 := by
  change 0 < sinh ((9/10 : ℝ) * (1 + 1/10) - log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem sample_value (R : Realization signature) (h : arena.Law R) :
    R.readout () parameters fast.1 = fast.2 := by
  have bounds : ({9/10} : Set ℝ) ⊆ Set.Icc (9/10) (9/10) :=
    Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩
  have hsample := h (rates := {9/10}) (a := 9/10) (b := 9/10)
    (d := 1/10) (t₀ := 1) (t₁ := 1) (by norm_num) (by norm_num)
    le_rfl (by linarith only [Real.log_two_lt_d9])
    (by linarith only [Real.log_three_gt_d9]) (by simp) bounds
  have hr := (hsample.2.2 fast.1 ⟨fast_first_pos.le, le_rfl⟩).1
  change (fast.1, R.readout () parameters fast.1) ∈ segment ℝ 0 fast at hr
  rw [segment_eq_image_lineMap] at hr
  obtain ⟨θ, _, hθ⟩ := hr
  have hfirst := congrArg Prod.fst hθ
  rw [AffineMap.lineMap_apply_module] at hfirst
  change (1 - θ) * 0 + θ * fast.1 = fast.1 at hfirst
  have hθone : θ = 1 := by
    apply mul_right_cancel₀ fast_first_pos.ne'
    simpa using hfirst
  rw [hθone, AffineMap.lineMap_apply_one] at hθ
  exact (congrArg Prod.snd hθ).symm

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := sample_value rejected h
  change 0 = fast.2 at bad
  exact fast_second_pos.ne' bad.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨parameters, 0, fast.1, ?_⟩
  intro eq
  have hi : i = () := Subsingleton.elim _ _
  subst i
  change fast.2 / fast.1 * 0 = fast.2 / fast.1 * fast.1 at eq
  rw [mul_zero, div_mul_cancel₀ _ fast_first_pos.ne'] at eq
  exact fast_second_pos.ne' eq.symm

def source : Registration arena (type_of% @lower_boundary) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@lower_boundary), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_boundary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.SweptLowerRay.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity.SweptLowerRay.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
    definition := none
    coordinates := #[2, 3, 5]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SweptLowerRay

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
