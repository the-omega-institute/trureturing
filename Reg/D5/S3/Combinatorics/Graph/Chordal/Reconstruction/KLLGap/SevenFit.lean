import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.Chordal.SevenFrame

/-! The max-evaluation fit reads the original gain at its first endpoint. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit KLLChordalGap SimpleGraph
open scoped BigOperators

noncomputable section

universe u v

private abbrev gainSig := signature
  (Σ d : ℕ, Σ V : Type u, V → V → Fin d → ℝ)
  (fun p => p.2.1) (fun p => p.2.1 → Fin p.1 → ℝ)

private def actual : Realization gainSig.{u} :=
  realize gainSig (fun _ p x => p.2.2 x) (fun e => nomatch e)

private def replaced : Realization gainSig.{u} :=
  realize gainSig (fun _ _ _ _ _ => 1) (fun e => nomatch e)

private abbrev law (R : Realization gainSig.{u}) : Prop :=
  ∀ {d : ℕ} {V : Type u} {J : Type v} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {G : SimpleGraph V} [DecidableRel G.Adj]
    (ord : V → ℕ) (_ho : Function.Injective ord)
    (v : J → Fin d → ℝ) (g : V → V → Fin d → ℝ)
    (_hrev : ∀ a b, G.Adj a b → g b a = -g a b),
    let E := {e : G.Dart // ord e.fst < ord e.snd}
    ∃ (u : V → Fin d → ℝ) (c : E → J → ℝ),
      (∑ e, ∑ j, |c e j|) ≤ 1 ∧
      (∀ a : V → Fin d → ℝ, ∑ e, ∑ j, c e j *
        dot (v j) (a e.val.snd - a e.val.fst) = 0) ∧
      (∀ j a b, G.Adj a b → |dot (v j) (R.readout () ⟨d,V,g⟩ a b + u a - u b)| ≤
        ∑ e, ∑ k, c e k * dot (v k) (g e.val.fst e.val.snd))

private abbrev arena : Arena := ⟨gainSig, law.{u,v}⟩

private abbrev Test := ULift.{u} (Fin 2)

private theorem rejected : ¬ law.{u,v} replaced := by
  intro h
  let G : SimpleGraph Test.{u} := ⊤
  have hG : G.Adj ⟨0⟩ ⟨1⟩ := by change (⟨0⟩ : Test.{u}) ≠ ⟨1⟩; decide
  let ord (x : Test.{u}) := x.down.val
  have hOrd : Function.Injective ord := by
    intro a b hab
    exact ULift.ext (Fin.ext hab)
  let J := ULift.{v} Unit
  obtain ⟨p, c, _, _, hp⟩ := h (d := 1) (V := Test.{u}) (J := J) (G := G)
    ord hOrd (fun _ _ => 1) (fun _ _ => 0) (by simp)
  have h₁ := hp ⟨()⟩ _ _ hG
  have h₂ := hp ⟨()⟩ _ _ hG.symm
  change |dot (fun _ : Fin 1 => 1) ((fun _ => 1) + p ⟨0⟩ - p ⟨1⟩)| ≤ _ at h₁
  change |dot (fun _ : Fin 1 => 1) ((fun _ => 1) + p ⟨1⟩ - p ⟨0⟩)| ≤ _ at h₂
  simp only [dot, Fin.sum_univ_one, Pi.zero_apply, Pi.add_apply, Pi.sub_apply,
    mul_zero, one_mul, Finset.sum_const_zero] at h₁ h₂
  have hu := (le_abs_self _).trans h₁
  have hv := (le_abs_self _).trans h₂
  linarith only [hu, hv]

private theorem dependence : ObservationalDependence gainSig.{u} actual := by
  intro _
  let g (x _y : Test.{u}) (_ : Fin 1) : ℝ := x.down.val
  refine ⟨⟨1, Test.{u}, g⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have hh := congrArg (fun f : Test.{u} → Fin 1 → ℝ => f ⟨0⟩ 0) he
  norm_num [actual, realize, g] at hh

def family : Registration arena.{u,v} (type_of% (@exists_frame_fit_dual.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_frame_fit_dual.{u,v}, replaced, rejected⟩
  sensitivity := sensitivity law actual replaced rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@exists_frame_fit_dual.{u,v}) (Realization gainSig.{u}) Unit Unit where
  unitName := `KLLChordalGap.exists_frame_fit_dual.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gainSig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
    definition := none
    coordinates := #[0, 1, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Exact

private abbrev sig := signature
  (Σ V : Type u, V → V → Fin 7 → ℝ) (fun p => p.1) (fun p => p.1 → Fin 7 → ℝ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p a => p.2 a) (fun e => nomatch e)

private def replaced : Realization sig.{u} :=
  realize sig (fun _ p _ b => p.2 b b) (fun e => nomatch e)

private abbrev law (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (_hG : G.IsChordal)
    (v : Fin 28 → Fin 7 → ℝ) (_hunit : ∀ j, dot (v j) (v j) = 1)
    (_hpair : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1 / 3)
    (_hframe : ∀ a b : Fin 7, (∑ j, v j a * v j b) = if a = b then 4 else 0)
    (g : V → V → Fin 7 → ℝ) (_hrev : ∀ a b, G.Adj a b → g b a = -g a b)
    (_hcurl : ∀ j a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      |dot (v j) (g a b + g b c - g a c)| ≤ 1),
    ∃ a : V → Fin 7 → ℝ, ∀ j x y, G.Adj x y →
      |dot (v j) (R.readout () ⟨V,g⟩ x y + a x - a y)| ≤ (5 / 2 : ℝ) * (1 - 1 / 300)

private abbrev arena : Arena := ⟨sig, law.{u}⟩

private theorem rejected : ¬ law.{u} replaced := by
  intro h
  let G : SimpleGraph Test.{u} := ⊤
  have hG : G.Adj ⟨0⟩ ⟨1⟩ := by change (⟨0⟩ : Test.{u}) ≠ ⟨1⟩; decide
  have hch : G.IsChordal := by
    intro a p hp hi
    have hh := hp.isPath_tail.length_lt
    rw [SimpleGraph.Walk.length_tail] at hh
    simp at hh
    omega
  obtain ⟨v, hv, hp, ht⟩ := _root_.Reg.Support.SevenFrame.exists_frame
  let g (a b : Test.{u}) : Fin 7 → ℝ := if a = b then (10 : ℝ) • v 0 else 0
  have hrev (a b : Test.{u}) (hab : G.Adj a b) : g b a = -g a b := by
    have hn : a ≠ b := hab.ne
    simp [g, hn, hn.symm]
  have hcurl (j : Fin 28) (a b c : Test.{u}) (hab : G.Adj a b) (hbc : G.Adj b c)
      (hac : G.Adj a c) : |dot (v j) (g a b + g b c - g a c)| ≤ 1 := by
    simp [g, hab.ne, hbc.ne, hac.ne, dot]
  obtain ⟨p, hfit⟩ := h hch v hv hp ht g hrev hcurl
  have h₁ := hfit 0 _ _ hG
  have h₂ := hfit 0 _ _ hG.symm
  change |dot (v 0) (g ⟨1⟩ ⟨1⟩ + p ⟨0⟩ - p ⟨1⟩)| ≤ _ at h₁
  change |dot (v 0) (g ⟨0⟩ ⟨0⟩ + p ⟨1⟩ - p ⟨0⟩)| ≤ _ at h₂
  have hlin (a b : Fin 7 → ℝ) :
      dot (v 0) ((10 : ℝ) • v 0 + a - b) = 10 + dot (v 0) a - dot (v 0) b := by
    have he : dot (v 0) ((10 : ℝ) • v 0 + a - b) =
        10 * dot (v 0) (v 0) + dot (v 0) a - dot (v 0) b := by
      simp only [dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, hv, mul_one]
  simp only [g, ite_true, hlin] at h₁ h₂
  have hu := (le_abs_self _).trans h₁
  have hw := (le_abs_self _).trans h₂
  norm_num at hu hw
  linarith only [hu, hw]

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  let g (x _y : Test.{u}) (_ : Fin 7) : ℝ := x.down.val
  refine ⟨⟨Test.{u}, g⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  intro he
  have hh := congrArg (fun f : Test.{u} → Fin 7 → ℝ => f ⟨0⟩ 0) he
  norm_num [actual, realize, g] at hh

def family : Registration arena.{u} (type_of% (@exists_seven_frame_chordal_fit.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_seven_frame_chordal_fit.{u}, replaced, rejected⟩
  sensitivity := sensitivity law actual replaced rejected
  dependence := dependence

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@exists_seven_frame_chordal_fit.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `KLLChordalGap.exists_seven_frame_chordal_fit.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit.Exact.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exact

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFit
