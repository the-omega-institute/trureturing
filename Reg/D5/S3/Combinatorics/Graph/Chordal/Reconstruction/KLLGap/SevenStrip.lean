import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
import Reg.Support.Chordal.SevenFrame
import Reg.Support.UniverseSingleReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip

open _root_.Reg.Support.SevenFrame (exists_frame frame_tight)
open KLLChordalGap Finset SimpleGraph WeightedCycles

universe u

private abbrev Vertex := ULift.{u} (Fin 3)
private abbrev graph : SimpleGraph Vertex.{u} := ⊤
private def z : Vertex.{u} := ⟨0⟩
private def o : Vertex.{u} := ⟨1⟩
private def t : Vertex.{u} := ⟨2⟩

private theorem hzo : graph.{u}.Adj z o := fun h => by
  have he := congrArg ULift.down h
  exact (by decide : (0 : Fin 3) ≠ 1) he

private theorem hot : graph.{u}.Adj o t := fun h => by
  have he := congrArg ULift.down h
  exact (by decide : (1 : Fin 3) ≠ 2) he

private theorem hzt : graph.{u}.Adj z t := fun h => by
  have he := congrArg ULift.down h
  exact (by decide : (0 : Fin 3) ≠ 2) he

private def first : graph.{u}.Dart := ⟨(z,o),hzo⟩
private def second : graph.{u}.Dart := ⟨(o,t),hot⟩

private noncomputable def level (x : Vertex.{u}) : ℝ := if x = z then 1 else 0

private noncomputable def residual (σ : Fin 28 → ℝ) (j : Fin 28) (e : graph.{u}.Dart) : ℝ :=
  (level e.fst - level e.snd) * σ j

private theorem first_eval (σ : Fin 28 → ℝ) (j : Fin 28) :
    residual.{u} σ j first = σ j := by
  have h : (o : Vertex.{u}) ≠ z := fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg ULift.down h)
  simp [residual, first, level, h]

private theorem second_eval (σ : Fin 28 → ℝ) (j : Fin 28) :
    residual.{u} σ j second = 0 := by
  have h : (o : Vertex.{u}) ≠ z := fun h => (by decide : (1 : Fin 3) ≠ 0) (congrArg ULift.down h)
  have h' : (t : Vertex.{u}) ≠ z := fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg ULift.down h)
  simp [residual, second, level, h, h']

private theorem residual_cap (σ : Fin 28 → ℝ) (hσ : ∀ j, |σ j| ≤ 1)
    (j : Fin 28) (e : graph.{u}.Dart) : |residual σ j e| ≤ 1 := by
  rw [residual,abs_mul]
  have h : |level e.fst - level e.snd| ≤ 1 := by
    unfold level
    split_ifs <;> norm_num
  simpa using mul_le_mul h (hσ j) (abs_nonneg _) zero_le_one

private theorem residual_rows (σ : Fin 28 → ℝ) (v : Fin 28 → Fin 7 → ℝ)
    (a b c : Vertex.{u}) (hab : graph.Adj a b) (hbc : graph.Adj b c) (hac : graph.Adj a c)
    (j : Fin 28) :
    residual σ j ⟨(a,b),hab⟩ + residual σ j ⟨(b,c),hbc⟩ -
      residual σ j ⟨(a,c),hac⟩ = dot (v j) 0 := by
  simp only [residual, dot, Pi.zero_apply, mul_zero, sum_const_zero]
  ring

private theorem test_profile (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3) (j : Fin 28) :
    projectionSign (dot (v 0) (v 0) / 4) * projectionSign (dot (v j) (v 0) / 4) =
      sevenProfile (v 0) (v j) := by
  rw [← oriented_profile v hv hoff]
  have h : orientedLabel v 0 0 = v 0 := by simp [orientedLabel, hv, projectionSign]
  rw [h]

private theorem profile_square (p w : Fin 7 → ℝ) :
    sevenProfile p w * sevenProfile p w = 1 := by
  have hs := profile_unit p w
  nlinarith only [sq_abs (sevenProfile p w), congrArg (fun x : ℝ => x ^ 2) hs]

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev Param := Σ V : Type u, SimpleGraph V
private abbrev Field (s : Param.{u}) := Fin 28 → s.2.Dart → ℝ
private abbrev sig := signature Param.{u} Field Field
private def actual : Realization sig.{u} := realize sig (fun _ _ f => f) (fun e => nomatch e)
private def bad : Realization sig.{u} := realize sig (fun _ _ f j e => 4 * f j e) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Vertex.{u}, graph.{u}⟩, fun _ _ => 0, fun _ _ => 1, fun h => ?_⟩
  have he := congrFun (congrFun h 0) first.{u}
  change (0 : ℝ) = 1 at he
  norm_num at he

private abbrev P (v : Fin 28 → Fin 7 → ℝ) (j l : Fin 28) := dot (v j) (v l) / 4

private theorem first_folded_bad (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3) :
    foldedProfileLoss (P v) (bad.{u}.readout () ⟨Vertex.{u}, graph.{u}⟩
      (residual fun j => sevenProfile (v 0) (v j))) 0 first 0 = -84 := by
  unfold foldedProfileLoss
  have he (j : Fin 28) : 1 - projectionSign (P v 0 0) * projectionSign (P v j 0) *
      bad.{u}.readout () ⟨Vertex.{u}, graph.{u}⟩ (residual fun k => sevenProfile (v 0) (v k)) j first =
      -3 := by
    rw [test_profile v hv hoff j]
    change 1 - sevenProfile (v 0) (v j) * (4 * residual.{u} _ j first) = -3
    rw [first_eval]
    linear_combination -4 * profile_square (v 0) (v j)
  simp_rw [he]
  norm_num

private theorem second_folded_zero (v : Fin 28 → Fin 7 → ℝ) (σ : Fin 28 → ℝ) :
    foldedProfileLoss (P v) (residual.{u} σ) 0 second 0 = 28 := by
  simp [foldedProfileLoss, second_eval]

private theorem second_folded_bad (v : Fin 28 → Fin 7 → ℝ) (σ : Fin 28 → ℝ) :
    foldedProfileLoss (P v)
      (bad.{u}.readout () ⟨Vertex.{u}, graph.{u}⟩ (residual σ)) 0 second 0 = 28 := by
  simp [foldedProfileLoss, bad, realize, second_eval]

namespace Strip

private abbrev law (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (j : Fin 28) (assign : G.Dart → Fin 28) (S : StripPiece G) (hS : S.colored assign),
    (1 / 2 : ℝ) * (S.boundary.length : ℝ) ≤ (S.chords : ℝ) +
      (S.boundary.map fun e => foldedProfileLoss (P v) (R.readout () ⟨V,G⟩ f) j e (assign e)).sum / 4

private abbrev arena : Arena := ⟨sig.{u}, law⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  let σ (j : Fin 28) := sevenProfile (v 0) (v j)
  let S : StripPiece graph.{u} :=
    ⟨⟨(z,t),hzt⟩, [first], [second], none, .ear hzo hot hzt⟩
  have hcolor : S.colored (fun _ => (0 : Fin 28)) := by
    simp [S, StripPiece.colored, uniformList]
  have hbad := h v hv hoff (frame_tight v htight) (residual σ)
    (residual_cap σ (fun j => (profile_unit (v 0) (v j)).le)) (fun _ _ _ => 0)
    (residual_rows σ v) (by simp [dot]) 0 (fun _ => 0) S hcolor
  have hfirst := first_folded_bad.{u} v hv hoff
  have hsecond := second_folded_bad.{u} v σ
  simp only [S, StripPiece.boundary, StripPiece.chords, List.singleton_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Option.isSome_none,
    Bool.toNat_false, Nat.add_zero, List.length_cons, List.length_nil, add_zero] at hbad
  rw [hfirst, hsecond] at hbad
  norm_num at hbad

def family : Registration arena.{u} (type_of% @seven_graph_strip.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_graph_strip.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_graph_strip.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `KLLChordalGap.seven_graph_strip.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip.Strip.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "fn", "arg", "arg", "fn", "arg", "body", "fn",
        "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Strip

namespace Ear

private abbrev law (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (j : Fin 28) (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (l : Fin 28),
    18 ≤ foldedProfileLoss (P v) (R.readout () ⟨V,G⟩ f) j ⟨(a,b),hab⟩ l +
      foldedProfileLoss (P v) f j ⟨(b,c),hbc⟩ l

private abbrev arena : Arena := ⟨sig.{u}, law⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  let σ (j : Fin 28) := sevenProfile (v 0) (v j)
  have hbad := h v hv hoff (frame_tight v htight) (residual σ)
    (residual_cap σ (fun j => (profile_unit (v 0) (v j)).le)) (fun _ _ _ => 0)
    (residual_rows σ v) (by simp [dot]) 0 z o t hzo hot hzt 0
  have hfirst := first_folded_bad.{u} v hv hoff
  have hsecond := second_folded_zero.{u} v σ
  change 18 ≤ foldedProfileLoss (P v)
    (bad.{u}.readout () ⟨Vertex.{u}, graph.{u}⟩ (residual σ)) 0 first 0 +
      foldedProfileLoss (P v) (residual σ) 0 second 0 at hbad
  rw [hfirst, hsecond] at hbad
  norm_num at hbad

def family : Registration arena.{u} (type_of% @seven_graph_ear.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_graph_ear.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_graph_ear.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `KLLChordalGap.seven_graph_ear.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip.Ear.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg", "fn", "fn",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ear

namespace Positive

private abbrev law (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    {i k : Fin 28} (hik : i ≠ k) (p q : Fin 7 → ℝ)
    (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k) (hpq : dot p q = 1 / 3),
    8 ≤ (∑ j : Fin 28, (1 - sevenProfile p (v j) * R.readout () ⟨V,G⟩ f j ⟨(a,b),hab⟩)) +
      (∑ j : Fin 28, (1 - sevenProfile q (v j) * f j ⟨(b,c),hbc⟩))

private abbrev arena : Arena := ⟨sig.{u}, law⟩

private theorem rejected : ¬ law.{u} bad := by
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  obtain ⟨k, hk, q, hq, hpq⟩ := phase_companion v hoff (v 0) (i := 0) (Or.inl rfl)
  let σ (j : Fin 28) := sevenProfile (v 0) (v j)
  have hbad := h v hv hoff (frame_tight v htight) (residual σ)
    (residual_cap σ (fun j => (profile_unit (v 0) (v j)).le)) (fun _ _ _ => 0)
    (residual_rows σ v) (by simp [dot]) z o t hzo hot hzt hk (v 0) q (Or.inl rfl) hq hpq
  change (8 : ℝ) ≤ (∑ j : Fin 28, (1 - sevenProfile (v 0) (v j) *
    (4 * residual.{u} σ j first))) + (∑ j : Fin 28, (1 - sevenProfile q (v j) *
    residual.{u} σ j second)) at hbad
  have hscale (j : Fin 28) : 1 - sevenProfile (v 0) (v j) * (4 * σ j) = -3 := by
    dsimp [σ]
    linear_combination -4 * profile_square (v 0) (v j)
  simp_rw [first_eval, second_eval, hscale] at hbad
  norm_num at hbad

def family : Registration arena.{u} (type_of% @seven_graph_positive_contact.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_graph_positive_contact.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_graph_positive_contact.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `KLLChordalGap.seven_graph_positive_contact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip.Positive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "arg", "body", "arg", "arg",
        "fn", "fn"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Positive

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenStrip
