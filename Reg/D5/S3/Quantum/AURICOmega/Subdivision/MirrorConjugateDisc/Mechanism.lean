import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Common

/-! Source-realized audits of the mechanism statements of the mirror conjugate disc module: the
real start `q` of the ray form, the image `σ t₀` of the start under the embedding, the image of
the start of a chain, and the reading `mirrorStep lam` in the reduction of the classification. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit IntermediateField Complex Metric Polynomial
open scoped Real

universe u v

/-! ### Fields in every universe -/

/-- The inclusion of `ℚ⟮lam⟯` in the real numbers of universe `u`. -/
private def upIncl (lam : ℝ) : ℚ⟮lam⟯ →+* ULift.{u} ℝ :=
  ULift.ringEquiv.symm.toRingHom.comp (ℚ⟮lam⟯).val.toRingHom

private theorem upIncl_down (lam : ℝ) (x : ℚ⟮lam⟯) : (upIncl.{u} lam x).down = (x : ℝ) := rfl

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

/-! ### `mirrorStep_hits_iff_of_ray`: the real start -/

namespace Ray

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℚ) (fun _ => ℝ)

/-- The rational start as a real number. -/
def actual : Realization family :=
  realize family (fun _ _ q => (q : ℝ)) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {lam : ℝ} {L : Type u} [Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) →
    (∀ x : ℚ, 0 < x → σ (AdjoinSimple.gen ℚ lam) * (x : L) ∉ U) → ∀ (q : ℚ),
    (∃ n : ℕ, (mirrorStep lam)^[n] (R.readout () () q) = 1 ∨
      (mirrorStep lam)^[n] (q : ℝ) = 2) ↔ q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2

theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hg : upIncl.{u} 0 (AdjoinSimple.gen ℚ (0 : ℝ)) = 0 := by
    apply ULift.ext
    rw [upIncl_down, AdjoinSimple.coe_gen]
    rfl
  refine rhs_ten ((h (upIncl.{u} 0) (U := posSet.{u}) one_mem_posSet two_mem_posSet ?_ posSet_c ?_
    10).1 ⟨0, Or.inl (by simp [rejected, realize])⟩)
  · intro s _
    rw [hg, inv_zero, zero_mul, zero_add]
    exact two_mem_posSet
  · intro x _
    rw [hg, zero_mul, mem_posSet]
    exact lt_irrefl 0

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℚ) : ℝ) ≠ ((1 : ℚ) : ℝ)
  norm_num

def source : Registration arena.{u} (type_of% @mirrorStep_hits_iff_of_ray.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_of_ray.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_of_ray.{u}) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_hits_iff_of_ray.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Ray.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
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

end Ray

/-! ### `mirrorStep_iterate_ne_of_not_mem`: the image of the start -/

namespace NotMem

/-- Parameters: the multiplier, the field `L` with its structure and the embedding. State: the
start. Observation: its image under the embedding. -/
abbrev Params := Σ lam : ℝ, Σ L : Type u, Σ _ : Field L, ℚ⟮lam⟯ →+* L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => ℚ⟮p.1⟯) (fun p => p.2.1)

/-- The image of the start. -/
def actual : Realization family.{u} :=
  realize family (fun _ p t => letI := p.2.2.1; p.2.2.2 t) (fun e => nomatch e)

private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.2.1; (0 : p.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u}
  Law R := ∀ {lam : ℝ} {L : Type u} [inst : Field L] (σ : ℚ⟮lam⟯ →+* L) {U : Set L},
    (1 : L) ∈ U → (2 : L) ∈ U → (∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U) →
    (∀ s ∈ U, 2 / (s + 1) ∈ U) → ∀ {t₀ : ℚ⟮lam⟯}, R.readout () ⟨lam, L, inst, σ⟩ t₀ ∉ U →
    ∀ (n : ℕ), (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 2

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hg : upIncl.{u} 1 (AdjoinSimple.gen ℚ (1 : ℝ)) = 1 := by
    apply ULift.ext
    rw [upIncl_down, AdjoinSimple.coe_gen]
    rfl
  have := h (upIncl.{u} 1) (U := posSet.{u}) one_mem_posSet two_mem_posSet ?_ posSet_c
    (t₀ := 1) ?_ 0
  · exact this.1 (by simp)
  · intro s hs
    rw [hg, inv_one, one_mul, mem_posSet, ULift.add_down]
    rw [mem_posSet] at hs
    show 0 < s.down + 2
    linarith
  · show ¬ (0 : ℝ) < 0
    exact lt_irrefl 0

private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨⟨1, ULift.{u} ℝ, inferInstance, upIncl 1⟩, 0, 1, fun h => ?_⟩
  change upIncl.{u} 1 0 = upIncl 1 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

def source : Registration arena.{u} (type_of% @mirrorStep_iterate_ne_of_not_mem.{u}) where
  actual := actual.{u}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_iterate_ne_of_not_mem.{u},
    rejected.{u}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_iterate_ne_of_not_mem.{u}) (Realization family.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_iterate_ne_of_not_mem.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.NotMem.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NotMem

/-! ### `mem_of_reflTransGen`: the image of the start of a chain -/

namespace Chain

set_option linter.checkUnivs false in
/-- Parameters: the two fields with their structures and the homomorphism. State: the start of
the chain. Observation: its image under the homomorphism. -/
abbrev Params := Σ K : Type u, Σ L : Type v, Σ _ : Field K, Σ _ : Field L, K →+* L

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u, v} (fun p => p.1) (fun p => p.2.1)

/-- The image of the start. -/
def actual : Realization family.{u, v} :=
  realize family (fun _ p t => letI := p.2.2.1; letI := p.2.2.2.1; p.2.2.2.2 t)
    (fun e => nomatch e)

private def rejected : Realization family.{u, v} :=
  realize family (fun _ p _ => letI := p.2.2.2.1; (-1 : p.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family.{u, v}
  Law R := ∀ {K : Type u} {L : Type v} [instK : Field K] [instL : Field L], (2 : L) ≠ 0 →
    ∀ (σ : K →+* L) {lam : K}, lam ≠ 0 → ∀ {U : Set L},
    (∀ s ∈ U, (σ lam)⁻¹ * s + 2 ∈ U) → (∀ s ∈ U, 2 / (s + 1) ∈ U) → ∀ {t₀ t : K},
    Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t →
    σ t ∈ U → R.readout () ⟨K, L, instK, instL, σ⟩ t₀ ∈ U

/-- The identity of `ℚ` between two universes. -/
private def liftQ : ULift.{u} ℚ →+* ULift.{v} ℚ :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

private theorem liftQ_down (x : ULift.{u} ℚ) : (liftQ.{u, v} x).down = x.down := rfl

theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u, v} := by
  intro h
  have h2 : (2 : ULift.{v} ℚ) ≠ 0 := fun h0 => by
    have := congrArg ULift.down h0
    norm_num at this
  have := h (K := ULift.{u} ℚ) (L := ULift.{v} ℚ) h2 liftQ (lam := 1) one_ne_zero
    (U := {x | 0 ≤ x.down}) ?_ ?_ (t₀ := 0) (t := 0) Relation.ReflTransGen.refl ?_
  · change (0 : ℚ) ≤ -1 at this
    norm_num at this
  · intro s hs
    change (0 : ℚ) ≤ s.down at hs
    change (0 : ℚ) ≤ ((liftQ.{u, v} 1)⁻¹ * s + 2).down
    rw [map_one, inv_one, one_mul, ULift.add_down]
    change (0 : ℚ) ≤ s.down + 2
    linarith
  · intro s hs
    change (0 : ℚ) ≤ s.down at hs
    change (0 : ℚ) ≤ (2 / (s + 1)).down
    rw [ULift.div_down, ULift.add_down, ULift.one_down]
    change (0 : ℚ) ≤ 2 / (s.down + 1)
    positivity
  · change (0 : ℚ) ≤ (liftQ.{u, v} 0).down
    rw [map_zero]
    exact le_rfl

private theorem dependence : ObservationalDependence family.{u, v} actual.{u, v} := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} ℚ, inferInstance, inferInstance, liftQ⟩, 0, 1, fun h => ?_⟩
  change liftQ.{u, v} 0 = liftQ.{u, v} 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

def source : Registration arena.{u, v} (type_of% @mem_of_reflTransGen.{u, v}) where
  actual := actual.{u, v}
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mem_of_reflTransGen.{u, v},
    rejected.{u, v}, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_of_reflTransGen.{u, v}) (Realization family.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mem_of_reflTransGen.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Chain.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u, v} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Chain

/-! ### `mirrorStep_hits_iff_forall_iff`: the mirror-line reading -/

namespace Reduction

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

/-- The reading `mirrorStep lam` as a function of the multiplier. -/
def actual : Realization family :=
  realize family (fun _ _ lam => mirrorStep lam) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => fun _ : ℝ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ (lam : ℝ),
    (∀ q : ℚ, (∃ n : ℕ, (R.readout () () lam)^[n] (q : ℝ) = 1 ∨
        (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
        q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ↔
      ∀ x : ℚ, 0 < x → ∀ n : ℕ,
        (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 1 ∧ (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 2

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hR := (mirrorStep_hits_iff_forall_iff 0).1
    (fun q => mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q)
  exact rhs_ten (((h 0).2 hR 10).1 ⟨1, Or.inl (by simp [rejected, realize])⟩)

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  change mirrorStep 0 = mirrorStep 1 at h
  have := congrFun h 3
  norm_num [mirrorStep] at this

def source : Registration arena (type_of% @mirrorStep_hits_iff_forall_iff) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @mirrorStep_hits_iff_forall_iff,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mirrorStep_hits_iff_forall_iff) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.mirrorStep_hits_iff_forall_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Reduction.source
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
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reduction

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
