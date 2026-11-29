import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.Chordal.SevenFrame
import Reg.Support.UniverseSingleReadout

/-! The outgoing criterion reads the residual of each tested signed label. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.Reg.Support.SevenFrame (exists_frame frame_tight)
open KLLChordalGap LeanInformationAudit Finset SimpleGraph WeightedCycles

noncomputable section

universe u

private abbrev Vertex := ULift.{u} (Fin 2)
private abbrev graph : SimpleGraph Vertex.{u} := ⊤
private def z : Vertex.{u} := ⟨0⟩
private def o : Vertex.{u} := ⟨1⟩

private theorem hzo : graph.{u}.Adj z o := fun h => by
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)

private def edge : graph.{u}.Dart := ⟨(z, o), hzo⟩
private def order (x : Vertex.{u}) : ℕ := x.down

private theorem no_triangle (a b c : Vertex.{u}) (hab : graph.Adj a b) (hbc : graph.Adj b c)
    (hac : graph.Adj a c) : False := by
  have hab' : a.down ≠ b.down := fun hh => hab (ULift.ext hh)
  have hbc' : b.down ≠ c.down := fun hh => hbc (ULift.ext hh)
  have hac' : a.down ≠ c.down := fun hh => hac (ULift.ext hh)
  omega

private theorem peo : graph.{u}.IsPEO order := by
  refine ⟨?_, ?_⟩
  · intro a b he
    exact ULift.ext (Fin.ext he)
  · intro a b _ c _ hbc
    exact hbc

private abbrev Param := Σ V : Type u, SimpleGraph V
private abbrev Field (s : Param.{u}) := Fin 28 → s.2.Dart → ℝ
private abbrev sig := signature Param.{u} Field Field
private def actual : Realization sig.{u} := realize sig (fun _ _ f => f) (fun e => nomatch e)
private def bad : Realization sig.{u} := realize sig (fun _ _ f j e => -f j e) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Vertex.{u}, graph.{u}⟩, fun _ _ => 0, fun _ _ => 1, fun h => ?_⟩
  have he := congrFun (congrFun h 0) edge.{u}
  change (0 : ℝ) = 1 at he
  norm_num at he

private abbrev projection (v : Fin 28 → Fin 7 → ℝ) (j l : Fin 28) :=
  dot (v j) (v l) / 4

private theorem perfect_profile_loss (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    {V : Type u} {G : SimpleGraph V} (f : Fin 28 → G.Dart → ℝ)
    (hskew : ∀ j e, f j e.symm = -f j e) (e : G.Dart) (tag : Fin 28 × Bool)
    (hfit : ∀ j, f j e = sevenProfile (faceSign tag.2 • v tag.1) (v j)) :
    sevenTermLoss (projection v) f e tag.1 tag.2 = 0 := by
  unfold sevenTermLoss
  apply Finset.sum_eq_zero
  intro j _
  rw [foldedDart_value (f j) (hskew j) e (faceSign_abs tag.2)
    (div_ne_zero (dot_ne_zero v hv hoff j tag.1) (by norm_num)), hfit,
    ← signed_profile v hv hoff tag j]
  have hs := profile_unit (faceSign tag.2 • v tag.1) (v j)
  have he : sevenProfile (faceSign tag.2 • v tag.1) (v j) *
      sevenProfile (faceSign tag.2 • v tag.1) (v j) = 1 := by
    nlinarith only [sq_abs (sevenProfile (faceSign tag.2 • v tag.1) (v j)),
      congrArg (fun x : ℝ => x^2) hs]
  rw [he, sub_self, mul_zero]

private abbrev law (R : Realization sig.{u}) : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V} (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i k, i ≠ k → |dot (v i) (v k)| = 1 / 3)
    (hframe : ∀ x : Fin 7 → ℝ, (∑ k, dot x (v k) • v k) = (4 : ℝ) • x)
    (f : Fin 28 → G.Dart → ℝ) (hcap : ∀ k e, |f k e| ≤ 1)
    (hskew : ∀ j e, f j e.symm = -f j e)
    (curl : V → V → V → (Fin 7 → ℝ))
    (hrows : ∀ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) k,
      f k ⟨(a,b),hab⟩ + f k ⟨(b,c),hbc⟩ - f k ⟨(a,c),hac⟩ = dot (v k) (curl a b c))
    (hcurl : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∀ k, |dot (v k) (curl a b c)| ≤ 1)
    (ord : V → ℕ) (ho : G.IsPEO ord) (e e' : G.Dart) (hfst : e.fst = e'.fst)
    (he : ord e.fst < ord e.snd) (he' : ord e'.fst < ord e'.snd)
    (a b : Fin 28 × Bool) (hne : a ≠ b)
    (ha : sevenTermLoss (projection v) (R.readout () ⟨V,G⟩ f) e a.1 a.2 < 1 / 3)
    (hb : sevenTermLoss (projection v) f e' b.1 b.2 < 1 / 3),
    dot (faceSign a.2 • v a.1) (faceSign b.2 • v b.1) = 1 / 3

private abbrev arena : Arena := ⟨sig.{u}, law⟩

private theorem rejected : ¬ law.{u} bad := by
  classical
  intro h
  obtain ⟨v, hv, hoff, htight⟩ := exists_frame
  let σ (j : Fin 28) := sevenProfile (-v 0) (v j)
  let t (a : Vertex.{u}) : ℝ := if a = z then 1 else 0
  let f (j : Fin 28) (d : graph.{u}.Dart) := (t d.fst - t d.snd) * σ j
  have hfedge (j : Fin 28) : f j edge = σ j := by
    have hne : (o : Vertex.{u}) ≠ z := fun he =>
      (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down he)
    simp [f, edge, t, hne]
  have hcap (j : Fin 28) (e : graph.{u}.Dart) : |f j e| ≤ 1 := by
    change |(t e.fst - t e.snd) * σ j| ≤ 1
    rw [abs_mul, (profile_unit (-v 0) (v j)), mul_one]
    unfold t
    split_ifs <;> norm_num
  have hskew (j : Fin 28) (e : graph.{u}.Dart) : f j e.symm = -f j e := by
    dsimp [f, SimpleGraph.Dart.symm]
    ring
  have hskew' (j : Fin 28) (e : graph.{u}.Dart) : -f j e.symm = -(-f j e) := by
    rw [hskew]
  have hb : sevenTermLoss (projection v) f edge 0 true = 0 :=
    perfect_profile_loss v hv hoff f hskew edge (0,true) (by simpa [faceSign] using hfedge)
  have ha : sevenTermLoss (projection v) (fun j e => -f j e) edge 0 false = 0 := by
    apply perfect_profile_loss v hv hoff _ hskew' edge (0,false)
    intro j
    rw [hfedge]
    have hn := dot_ne_zero v hv hoff 0 j
    change -sevenProfile (-v 0) (v j) = sevenProfile (faceSign false • v 0) (v j)
    rw [profile_neg (v 0) (v j) hn]
    simp [faceSign]
  have hrows (a b c : Vertex.{u}) (hab : graph.Adj a b) (hbc : graph.Adj b c) (hac : graph.Adj a c)
      (j : Fin 28) : f j ⟨(a,b),hab⟩ + f j ⟨(b,c),hbc⟩ - f j ⟨(a,c),hac⟩ = dot (v j) 0 :=
    (no_triangle a b c hab hbc hac).elim
  have hlt : order.{u} edge.{u}.fst < order.{u} edge.{u}.snd := by decide
  have hgood₁ : sevenTermLoss (projection v)
      (bad.{u}.readout () ⟨Vertex.{u}, graph.{u}⟩ f) edge 0 false < 1 / 3 := by
    change sevenTermLoss (projection v) (fun j e => -f j e) edge 0 false < 1 / 3
    rw [ha]
    norm_num
  have hbad := h v hv hoff (frame_tight v htight) f hcap hskew (fun _ _ _ => 0) hrows
    (by simp [dot]) order peo edge edge rfl hlt hlt (0,false) (0,true) (by decide)
    hgood₁ (by rw [hb]; norm_num)
  norm_num [faceSign, dot_neg_r, hv] at hbad

def family : Registration arena.{u} (type_of% @seven_good_outgoing.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_good_outgoing.{u}, bad, rejected⟩
  sensitivity := sensitivity law actual bad rejected
  dependence := dependence


def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_good_outgoing.{u}) (Realization sig.{u}) Unit Unit where
  unitName := `KLLChordalGap.seven_good_outgoing.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing.family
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "fn",
        "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenOutgoing
