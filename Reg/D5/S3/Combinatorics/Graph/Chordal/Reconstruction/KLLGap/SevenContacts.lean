import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.Chordal.SevenFrame
import Reg.Support.SingleDependentReadout

/-! Registration laws for the strip form and two signed contact deficits. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.Reg.Support.SevenFrame (exists_frame frame_tight)
open KLLChordalGap LeanInformationAudit Finset

noncomputable section

private theorem identity_dependence (n : ℕ) (hn : 0 < n) :
    ObservationalDependence
      (signature Unit (fun _ => Fin n → ℝ) (fun _ => Fin n → ℝ))
      (realize (signature Unit (fun _ => Fin n → ℝ) (fun _ => Fin n → ℝ))
        (fun _ _ x => x) (fun e => nomatch e)) := by
  intro _
  refine ⟨(), 0, fun _ => 1, fun h => ?_⟩
  have he := congrFun h ⟨0, hn⟩
  change (0 : ℝ) = 1 at he
  norm_num at he

namespace Strip

private abbrev Dir := Fin 7 → ℝ
private abbrev sig := signature Unit (fun _ => Dir) (fun _ => Dir)
private def actual : Realization sig := realize sig (fun _ _ x => x) (fun e => nomatch e)
private def bad : Realization sig := realize sig (fun _ _ x => -x) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ (v : Fin 28 → Dir) (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (hframe : ∀ x : Dir, (∑ j, dot x (v j) • v j) = (4 : ℝ) • x)
    {i k : Fin 28} (p q : Dir) (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    (hcompat : p = q ∨ i ≠ k),
    ∃ (c : Fin 28 → ℝ) (a : ℝ),
      (∑ j, |c j|) ≤ 1 ∧ (∀ j, |c j| ≤ 1 / 4) ∧
      (∀ x, (∀ j, |dot (v j) x| ≤ 1) → (∑ j, c j * dot (v j) x) ≤ a) ∧
      a + 1 / 2 ≤ (∑ j, c j * sevenProfile (R.readout () () p) (v j)) ∧
      a + 1 / 2 ≤ (∑ j, c j * sevenProfile q (v j))

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected : ¬ law bad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  obtain ⟨c, a, _, _, hbody, hfirst, hsecond⟩ :=
    h v hv hoff (frame_tight v htight) (i := 0) (k := 0)
      (v 0) (v 0) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have ha : 0 ≤ a := by simpa [dot] using hbody 0 (by simp [dot])
  change a + 1 / 2 ≤ ∑ j, c j * sevenProfile (-v 0) (v j) at hfirst
  simp_rw [fun j => profile_neg (v 0) (v j) (dot_ne_zero v hv hoff 0 j),
    mul_neg, sum_neg_distrib] at hfirst
  linarith only [ha, hfirst, hsecond]

def family : Registration arena (type_of% @seven_strip_form) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_strip_form, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := identity_dependence 7 (by decide)


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@seven_strip_form) (Realization sig) Unit Unit where
  unitName := `KLLChordalGap.seven_strip_form.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts.Strip.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "arg", "arg", "fn", "arg", "arg", "arg", "body", "arg",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strip

private abbrev Row := Fin 28 → ℝ
private abbrev rowSig := signature Unit (fun _ => Row) (fun _ => Row)
private def rowActual : Realization rowSig :=
  realize rowSig (fun _ _ r => r) (fun e => nomatch e)
private def rowBad : Realization rowSig :=
  realize rowSig (fun _ _ r => (4 : ℝ) • r) (fun e => nomatch e)

private theorem profile_square (p w : Fin 7 → ℝ) :
    sevenProfile p w * sevenProfile p w = 1 := by
  have hs := profile_unit p w
  nlinarith only [sq_abs (sevenProfile p w), congrArg (fun x : ℝ => x ^ 2) hs]

private theorem bad_contact (v : Fin 28 → Fin 7 → ℝ) (p q : Fin 7 → ℝ) :
    (∑ j : Fin 28, ((1 - sevenProfile p (v j) * rowBad.readout () ()
      (fun k => sevenProfile p (v k)) j) + (1 - sevenProfile q (v j) * 0))) = -56 := by
  have hf (j : Fin 28) : (1 - sevenProfile p (v j) * (4 * sevenProfile p (v j))) +
      (1 - sevenProfile q (v j) * 0) = -2 := by
    linear_combination -4 * profile_square p (v j)
  change (∑ j : Fin 28, ((1 - sevenProfile p (v j) * (4 * sevenProfile p (v j))) +
    (1 - sevenProfile q (v j) * 0))) = -56
  simp_rw [hf]
  norm_num

namespace Equal

private abbrev law (R : Realization rowSig) : Prop :=
  ∀ (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4 : ℝ) • x)
    (p : Fin 7 → ℝ) {i : Fin 28} (hp : p = v i ∨ p = -v i)
    (r₁ r₂ r₃ : Row) (x : Fin 7 → ℝ)
    (hrows : ∀ j, r₁ j + r₂ j - r₃ j = dot (v j) x)
    (hcap : ∀ j, |r₃ j| ≤ 1) (hx : ∀ j, |dot (v j) x| ≤ 1),
    18 ≤ ∑ j, ((1 - sevenProfile p (v j) * R.readout () () r₁ j) +
      (1 - sevenProfile p (v j) * r₂ j))

private abbrev arena : Arena := ⟨rowSig, law⟩

private theorem rejected : ¬ law rowBad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  let r : Row := fun j => sevenProfile (v 0) (v j)
  have hbad := h v hv hoff (frame_tight v htight) (v 0) (i := 0) (Or.inl rfl)
    r 0 r 0 (by simp [dot]) (fun j => (profile_unit (v 0) (v j)).le) (by simp [dot])
  have he := bad_contact v (v 0) (v 0)
  change (∑ j : Fin 28, ((1 - sevenProfile (v 0) (v j) * rowBad.readout () () r j) +
    (1 - sevenProfile (v 0) (v j) * 0))) = -56 at he
  simp only [Pi.zero_apply] at hbad
  rw [he] at hbad
  norm_num at hbad

def family : Registration arena (type_of% @seven_equal_ear_loss) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@seven_equal_ear_loss, rowBad, rejected⟩
  sensitivity := sensitivity law rowActual rowBad rejected
  dependence := identity_dependence 28 (by decide)


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@seven_equal_ear_loss) (Realization rowSig) Unit Unit where
  unitName := `KLLChordalGap.seven_equal_ear_loss.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts.Equal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSig rowActual.readout rowActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "arg",
        "body", "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equal

namespace Positive

private abbrev law (R : Realization rowSig) : Prop :=
  ∀ (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ j, dot x (v j) • v j) = (4 : ℝ) • x)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k) (hc : dot p q = 1 / 3)
    (r₁ r₂ r₃ : Row) (x : Fin 7 → ℝ)
    (hrows : ∀ j, r₁ j + r₂ j - r₃ j = dot (v j) x)
    (hcap₁ : ∀ j, |r₁ j| ≤ 1) (hcap₂ : ∀ j, |r₂ j| ≤ 1)
    (hcap₃ : ∀ j, |r₃ j| ≤ 1) (hx : ∀ j, |dot (v j) x| ≤ 1),
    8 ≤ ∑ j, ((1 - sevenProfile p (v j) * R.readout () () r₁ j) +
      (1 - sevenProfile q (v j) * r₂ j))

private abbrev arena : Arena := ⟨rowSig, law⟩

private theorem rejected : ¬ law rowBad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  obtain ⟨k, hk, q, hq, hpq⟩ := phase_companion v hoff (v 0) (i := 0) (Or.inl rfl)
  let r : Row := fun j => sevenProfile (v 0) (v j)
  have hc (j : Fin 28) : |r j| ≤ 1 := (profile_unit (v 0) (v j)).le
  have hbad := h v hv hoff (frame_tight v htight) hk (v 0) q (Or.inl rfl) hq hpq
    r 0 r 0 (by simp [dot]) hc (by simp) hc (by simp [dot])
  have he := bad_contact v (v 0) q
  change (∑ j : Fin 28, ((1 - sevenProfile (v 0) (v j) * rowBad.readout () () r j) +
    (1 - sevenProfile q (v j) * 0))) = -56 at he
  simp only [Pi.zero_apply] at hbad
  rw [he] at hbad
  norm_num at hbad

def family : Registration arena (type_of% @seven_positive_contact_loss) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@seven_positive_contact_loss, rowBad, rejected⟩
  sensitivity := sensitivity law rowActual rowBad rejected
  dependence := identity_dependence 28 (by decide)


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@seven_positive_contact_loss) (Realization rowSig) Unit Unit where
  unitName := `KLLChordalGap.seven_positive_contact_loss.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts.Positive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSig rowActual.readout rowActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "body",
        "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Positive

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenContacts
