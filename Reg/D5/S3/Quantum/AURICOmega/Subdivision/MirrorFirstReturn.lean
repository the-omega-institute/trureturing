import D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audits of the first-return module. The lookahead lemma reads the paired start
`(t₀, σ t₀)` in the hypothesis that the paired orbit avoids `(2, 2)` before step `n`; the two
criteria read the rational start `q` as it enters the mirror-line orbit. -/

set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc (inclC inclC_gen rhs_ten)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField

universe u

/-! ### Fields in every universe -/

/-- The inclusion of `ℚ⟮lam⟯` in the real numbers of universe `u`. -/
private def upIncl (lam : ℝ) : ℚ⟮lam⟯ →+* ULift.{u} ℝ :=
  ULift.ringEquiv.symm.toRingHom.comp (ℚ⟮lam⟯).val.toRingHom

private theorem upIncl_down (lam : ℝ) (x : ℚ⟮lam⟯) : (upIncl.{u} lam x).down = (x : ℝ) := rfl

private theorem upIncl_gen (lam : ℝ) : upIncl.{u} lam (AdjoinSimple.gen ℚ lam) = ⟨lam⟩ := by
  apply ULift.ext
  rw [upIncl_down, AdjoinSimple.coe_gen]

/-- The positive reals of universe `u`. -/
private def posSet : Set (ULift.{u} ℝ) := {x | 0 < x.down}

private theorem mem_posSet {x : ULift.{u} ℝ} : x ∈ posSet.{u} ↔ 0 < x.down := Iff.rfl

private theorem one_mem_posSet : (1 : ULift.{u} ℝ) ∈ posSet.{u} := by
  rw [mem_posSet, ULift.one_down]; exact one_pos

private theorem two_mem_posSet : (2 : ULift.{u} ℝ) ∈ posSet.{u} := by
  rw [mem_posSet]; show (0 : ℝ) < 2; exact two_pos

private theorem posSet_c (s : ULift.{u} ℝ) (hs : s ∈ posSet.{u}) : 2 / (s + 1) ∈ posSet.{u} := by
  rw [mem_posSet] at hs ⊢
  rw [ULift.div_down, ULift.add_down, ULift.one_down]
  show (0 : ℝ) < 2 / (s.down + 1)
  positivity

/-- For a positive multiplier `lam`, `h s = lam⁻¹ * s + 2` maps the positive reals into
themselves. -/
private theorem posSet_h {lam : ℝ} (hl : 0 < lam) (s : ULift.{u} ℝ) (hs : s ∈ posSet.{u}) :
    (upIncl.{u} lam (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ posSet.{u} := by
  rw [mem_posSet] at hs ⊢
  rw [upIncl_gen, ULift.add_down, ULift.mul_down, ULift.inv_down]
  show 0 < lam⁻¹ * s.down + 2
  positivity

/-! ### `mirrorStep_iterate_ne_of_pairStep_not_mem`: the paired start -/

namespace Lookahead

/-- Parameters: the multiplier, the field `L` with its structure and the embedding. State: the
start. Observation: the start paired with its image under the embedding. -/
abbrev Params := Σ lam : ℝ, Σ L : Type u, Σ _ : Field L, ℚ⟮lam⟯ →+* L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => ℚ⟮p.1⟯)
    (fun p => ℝ × p.2.1)

/-- The paired start `(t₀, σ t₀)`. -/
def actual : Realization family.{u} :=
  realize family (fun _ p t => letI := p.2.2.1; ((t : ℝ), p.2.2.2 t)) (fun e => nomatch e)

/-- The fixed pair `(1, 1)`, whose paired orbit never meets `(2, 2)`: the hypothesis on the
steps before `n` becomes vacuous. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.2.1; ((1 : ℝ), (1 : p.2.1))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law R := ∀ {lam : ℝ} {L : Type u} [inst : Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → ∀ {t₀ : ℚ⟮lam⟯} {n : ℕ},
    (∀ m < n,
      (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m] (R.readout () ⟨lam, L, inst, σ⟩ t₀) ≠
        (2, 2)) →
    ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n] ((t₀ : ℝ), σ t₀)).2 ∉ U → ∀ (N : ℕ),
    (mirrorStep lam)^[N] (t₀ : ℝ) ≠ 1 ∧ (mirrorStep lam)^[N] (t₀ : ℝ) ≠ 2

/-- Without the hypothesis on the steps before `n`: the multiplier `1/2`, the real numbers,
`U` the positive reals, `t₀ = 2` and `n = 1`. The first paired step sends `(2, 2)` to `(0, 0)`,
and `0` is not positive, while `t₀ = 2` is itself a hit. -/
theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have e2 : ((2 : ℚ⟮(1 / 2 : ℝ)⟯) : ℝ) = 2 := by
    change algebraMap ℚ⟮(1 / 2 : ℝ)⟯ ℝ 2 = 2
    rw [map_ofNat]
  have hpre : ∀ m < 1,
      (pairStep (1 / 2 : ℝ) (upIncl.{u} (1 / 2) (AdjoinSimple.gen ℚ (1 / 2 : ℝ))))^[m]
      (rejected.readout () ⟨1 / 2, ULift.{u} ℝ, inferInstance, upIncl.{u} (1 / 2)⟩ 2) ≠ (2, 2) := by
    intro m hm
    obtain rfl : m = 0 := by omega
    intro he
    have := congrArg Prod.fst he
    simp [rejected, realize] at this
  have hn : ((pairStep (1 / 2 : ℝ) (upIncl.{u} (1 / 2) (AdjoinSimple.gen ℚ (1 / 2 : ℝ))))^[1]
      (((2 : ℚ⟮(1 / 2 : ℝ)⟯) : ℝ), upIncl.{u} (1 / 2) 2)).2 ∉ posSet.{u} := by
    have hlt : ¬ (2 : ℝ) < ((2 : ℚ⟮(1 / 2 : ℝ)⟯) : ℝ) := by rw [e2]; exact lt_irrefl 2
    rw [Function.iterate_one]
    simp only [pairStep, hlt, ↓reduceIte]
    rw [mem_posSet]
    show ¬ 0 < (2 / upIncl.{u} (1 / 2) 2 - 1 : ULift.{u} ℝ).down
    rw [ULift.sub_down, ULift.div_down, ULift.one_down, upIncl_down, e2]
    norm_num
  have := (h (upIncl.{u} (1 / 2)) (U := posSet.{u}) one_mem_posSet two_mem_posSet
    (posSet_h (by norm_num)) posSet_c (t₀ := 2) (n := 1) hpre hn 0).2
  exact this (by rw [Function.iterate_zero, id_eq, e2])

private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨1, ULift.{u} ℝ, inferInstance, upIncl 1⟩, 0, 1, fun h => ?_⟩
  have := congrArg Prod.fst h
  change ((0 : ℚ⟮(1 : ℝ)⟯) : ℝ) = ((1 : ℚ⟮(1 : ℝ)⟯) : ℝ) at this
  exact zero_ne_one this

def source : Registration arena.{u}
    (type_of% @mirrorStep_iterate_ne_of_pairStep_not_mem.{u}) where
  actual := actual.{u}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
      @mirrorStep_iterate_ne_of_pairStep_not_mem.{u},
    rejected.{u}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_ne_of_pairStep_not_mem.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.mirrorStep_iterate_ne_of_pairStep_not_mem.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.Lookahead.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "body", "body", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lookahead

/-! ### The rational start -/

/-- No parameter. State: the rational start. Observation: the start as a real number. -/
abbrev startFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℚ) (fun _ => ℝ)

/-- The rational start as a real number. -/
def startActual : Realization startFamily :=
  realize startFamily (fun _ _ q => (q : ℝ)) (fun e => nomatch e)

/-- The constant start `1`. -/
private def startRejected : Realization startFamily :=
  realize startFamily (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

private theorem startDependence : ObservationalDependence startFamily startActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℚ) : ℝ) ≠ ((1 : ℚ) : ℝ)
  norm_num

/-! ### `mirrorStep_hits_iff_of_pairStep`: the rational start -/

namespace Lookahead.Criterion

abbrev arena : Arena where
  signature := startFamily
  Law R := ∀ {lam : ℝ} {L : Type u} [Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) →
    (∀ x : ℚ, 0 < x → ∃ n : ℕ,
      (∀ m < n, (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : L)) ≠ (2, 2)) ∧
        ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : L))).2 ∉ U) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- With the constant start `1`, the multiplier `0`, the real numbers and `U` the positive reals
pass every hypothesis with `n = 0`: the conjugate `0 * x = 0` of every start `lam * x` is not
positive; and `10` would be on the trivial list. -/
theorem rejected_law : ¬ arena.{u}.Law startRejected := by
  intro h
  have hg : upIncl.{u} 0 (AdjoinSimple.gen ℚ (0 : ℝ)) = 0 := by
    rw [upIncl_gen]; rfl
  have hh : ∀ s ∈ posSet.{u},
      (upIncl.{u} 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹ * s + 2 ∈ posSet.{u} := by
    intro s _
    rw [hg, inv_zero, zero_mul, zero_add]
    exact two_mem_posSet
  refine rhs_ten ((h (upIncl.{u} 0) (U := posSet.{u}) one_mem_posSet two_mem_posSet hh posSet_c
    (fun x _ => ⟨0, fun m hm => absurd hm (Nat.not_lt_zero m), ?_⟩) 10).1
    ⟨0, Or.inl (by simp [startRejected, realize])⟩)
  rw [Function.iterate_zero, id_eq, hg, mem_posSet]
  dsimp only
  rw [zero_mul]
  exact lt_irrefl (0 : ℝ)

def source : Registration arena.{u} (type_of% @mirrorStep_hits_iff_of_pairStep.{u}) where
  actual := startActual
  bridge := by simp only [startActual, realize]
  variation := ⟨by simpa only [arena, startActual, realize] using
      @mirrorStep_hits_iff_of_pairStep.{u},
    startRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law startActual
    startRejected rejected_law
  dependence := startDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_pairStep.{u}) (Realization startFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.mirrorStep_hits_iff_of_pairStep.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.Lookahead.Criterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize startFamily startActual.readout startActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lookahead.Criterion

/-! ### `mirrorStep_hits_iff_of_firstReturn`: the rational start -/

namespace FirstReturn

abbrev arena : Arena where
  signature := startFamily
  Law R := ∀ {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ},
    (1 : ℂ) ∈ U → (2 : ℂ) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → (∀ s ∈ U, 0 ≤ s.re) →
    (∀ x : ℚ, 0 < x → ∃ n : ℕ,
      (∀ m < n, (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : ℂ)) ≠ (2, 2)) ∧
        FirstReturnOutside lam (σ (AdjoinSimple.gen ℚ lam))
          ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n]
            (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : ℂ)))) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

/-- The positive reals in `ℂ`. -/
private def posC : Set ℂ := {s | ∃ r : ℝ, 0 < r ∧ s = r}

/-- With the constant start `1`, the multiplier `0` and `U` the positive reals pass every
hypothesis with `n = 1`: the paired start `(0, 0)` is not `(2, 2)`, the next pair is `(-1, -1)`,
which takes no corner step, and `-1` is at distance `2 > 1` from `1`; and `10` would be on the
trivial list. -/
theorem rejected_law : ¬ arena.Law startRejected := by
  intro h
  have hg : inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)) = 0 := by
    rw [inclC_gen, Complex.ofReal_zero]
  have h1 : (1 : ℂ) ∈ posC := ⟨1, one_pos, by simp⟩
  have h2 : (2 : ℂ) ∈ posC := ⟨2, two_pos, by simp⟩
  have hh : ∀ s ∈ posC, (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)))⁻¹ * s + 2 ∈ posC := by
    intro s _
    rw [hg, inv_zero, zero_mul, zero_add]
    exact h2
  have hc : ∀ s ∈ posC, 2 / (s + 1) ∈ posC := by
    rintro s ⟨r, hr, rfl⟩
    exact ⟨2 / (r + 1), by positivity, by push_cast; rfl⟩
  have hre : ∀ s ∈ posC, 0 ≤ s.re := by
    rintro s ⟨r, hr, rfl⟩
    rw [Complex.ofReal_re]; exact hr.le
  have hstart : ∀ x : ℚ, ((0 : ℝ) * (x : ℝ), inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ)) * (x : ℂ)) =
      ((0 : ℝ), (0 : ℂ)) := by
    intro x; rw [hg, zero_mul, zero_mul]
  have hstep : pairStep (0 : ℝ) (inclC 0 (AdjoinSimple.gen ℚ (0 : ℝ))) ((0 : ℝ), (0 : ℂ)) =
      ((-1 : ℝ), (-1 : ℂ)) := by
    have : ¬ (2 : ℝ) < 0 := by norm_num
    simp only [pairStep, this, ite_false, div_zero, zero_sub]
  refine rhs_ten ((h (inclC 0) (U := posC) h1 h2 hh hc hre
    (fun x _ => ⟨1, fun m hm => ?_, ?_⟩) 10).1
    ⟨0, Or.inl (by simp [startRejected, realize])⟩)
  · obtain rfl : m = 0 := by omega
    rw [Function.iterate_zero, id_eq, hstart]
    intro he
    have := congrArg Prod.fst he
    norm_num at this
  · rw [Function.iterate_one, hstart, hstep]
    intro j hz _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have := hz 0 hj
      norm_num at this

def source : Registration arena (type_of% @mirrorStep_hits_iff_of_firstReturn) where
  actual := startActual
  bridge := by simp only [startActual, realize]
  variation := ⟨by simpa only [arena, startActual, realize] using
      @mirrorStep_hits_iff_of_firstReturn,
    startRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law startActual
    startRejected rejected_law
  dependence := startDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_firstReturn) (Realization startFamily) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.mirrorStep_hits_iff_of_firstReturn.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn.FirstReturn.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize startFamily startActual.readout startActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirstReturn

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn
