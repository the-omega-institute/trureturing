/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Two normalized three-star placements obstruct cubic exterior-even supports across the row 2370 masks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCNF

/-! A one-shore obstruction for the two normalized placements of three opposing
Huang stars. Only the core leaves on the opposite shore enter the replay. -/

set_option autoImplicit false
set_option maxRecDepth 40000
set_option linter.style.longLine false
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9ThreePairedStars

open Lean Meta Elab Term
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open Q9SharedContactCNF (Axis Word Variable pos neg)
open Q9SharedContactNormalized (LocalRules)
open Q9TightDistanceTwoCNF (support valuation valuation_occupied upperClause lowerClause parityClause)
open private certificateFingerprint satisfies_one satisfies_and from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

private abbrev occ := Variable.occupied

/-- A representative's three centers on the prospective cubic shore. -/
def centers (k : Fin 2) : Fin 3 → Word :=
  ![![0, 39, 30], ![0, 63, 86]] k

private def coreAxes : Fin 3 → List Axis :=
  ![[0, 3, 6, 7], [1, 4, 6, 8], [2, 5, 7, 8]]

private def centerMask : Fin 3 → Word := ![201, 338, 420]

/-- The four core leaves of each of the three stars on one shore. -/
def coreLeaves (k : Fin 2) (opposite : Bool) : List Word :=
  (List.finRange 3).flatMap fun i =>
    let center := centers k i ^^^ (if opposite then centerMask i else 0)
    (coreAxes i).map fun a => center ^^^ BitVec.ofNat 9 (2 ^ a.val)

/-- The eighteen two-coordinate masks in the union of the three core cliques. -/
def contactMasks : List Word :=
  [9, 18, 36, 65, 66, 72, 80, 129, 132, 136, 160, 192, 258, 260, 272, 288, 320, 384]

/-- Cubicity and exterior evenness on one shore, with the core leaves and
mask restriction of a normalized opposing-star placement. -/
structure Geometry (C D : Finset (Q 9)) (k : Fin 2) : Prop where
  rules : LocalRules C
  ownLeaves : ∀ x ∈ coreLeaves k false, cubeBitVec 9 x ∈ C
  oppositeLeaves : ∀ y ∈ coreLeaves k true, cubeBitVec 9 y ∈ D
  exteriorCenters : ∀ i, cubeBitVec 9 (centers k i) ∉ C
  separation : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y
  masks : ∀ x y : Word, cubeBitVec 9 x ∈ C → cubeBitVec 9 y ∈ D →
    y ∈ coreLeaves k true → hammingDist (cubeBitVec 9 x) (cubeBitVec 9 y) = 2 →
    x ^^^ y ∈ contactMasks

private theorem leafClause {C D : Finset (Q 9)} {k : Fin 2}
    (h : Geometry C D k) (x : Word) (hx : x ∈ coreLeaves k false) :
    (valuation (support C D)).satisfies [pos (occ false x)] := by
  intro hn
  exact hn ((valuation_occupied (support C D) false x).mpr (h.ownLeaves x hx))

private theorem exteriorClause {C D : Finset (Q 9)} {k : Fin 2}
    (h : Geometry C D k) (i : Fin 3) :
    (valuation (support C D)).satisfies [neg (occ false (centers k i))] := by
  intro hx
  exact h.exteriorCenters i ((valuation_occupied (support C D) false _).mp hx)

private theorem oppositeClause {C D : Finset (Q 9)} {k : Fin 2}
    (h : Geometry C D k) (x y : Word) (hy : y ∈ coreLeaves k true)
    (hd : hammingDist (cubeBitVec 9 x) (cubeBitVec 9 y) < 2 ∨
      (hammingDist (cubeBitVec 9 x) (cubeBitVec 9 y) = 2 ∧ x ^^^ y ∉ contactMasks)) :
    (valuation (support C D)).satisfies [neg (occ false x)] := by
  intro hx
  have hxC := (valuation_occupied (support C D) false x).mp hx
  have hyD := h.oppositeLeaves y hy
  rcases hd with hd | ⟨hd, hm⟩
  · exact (not_lt_of_ge (h.separation _ hxC _ hyD)) hd
  · exact hm (h.masks x y hxC hyD hy hd)

private def clauseProof (h : Ident) (k : Nat) (spec : Json) : TermElabM Term := do
  let row ← Lean.ofExcept spec.getArr?
  let kind ← Lean.ofExcept row[0]!.getStr?
  let number (i : Nat) := Lean.ofExcept row[i]!.getNat?
  let lit (i : Nat) : TermElabM NumLit := return Syntax.mkNumLit (toString (← number i))
  let w ← lit 1
  if kind = "leaf" then
    return ← `(leafClause $h $w (by decide))
  if kind = "center" then
    let word ← number 1
    let words := if k == 0 then #[0, 39, 30] else #[0, 63, 86]
    let some i := words.idxOf? word | throwError "Unknown center"
    let i := Syntax.mkNumLit (toString i)
    return ← `(exteriorClause $h $i)
  if kind = "opposite" then
    let y ← lit 2
    return ← `(oppositeClause $h $w $y (by decide) (by decide +kernel))
  if kind = "parity" then
    let i ← lit 2
    let sign ← lit 3
    return ← `(parityClause false (Geometry.rules $h) $w $i $sign)
  if kind = "upper" || kind = "lower" then
    let axes ← Lean.ofExcept row[2]!.getArr?
    let axes ← axes.mapM fun axis => do
      let i := Syntax.mkNumLit (toString (← Lean.ofExcept axis.getNat?))
      `(($i : Axis))
    if kind = "upper" then
      return ← `(upperClause false (Geometry.rules $h) $w [$axes,*] (by decide))
    return ← `(lowerClause false (Geometry.rules $h) $w [$axes,*] (by decide))
  throwError "Unknown three-star clause kind {kind}"

private partial def justify (h : Ident) (k : Nat) (v formula : Expr) (labels : Array Json)
    (start stop : Nat) : TermElabM Expr := do
  let width := stop - start
  if width = 1 then
    let clause := formula.appArg!
    let term ← clauseProof h k labels[start]!
    let expected := mkApp2 (mkConst ``Sat.Valuation.satisfies) v clause
    let proof ← withRef term <| elabTermEnsuringType term expected
    synthesizeSyntheticMVarsNoPostponing
    return mkApp3 (mkConst ``satisfies_one) v clause (← instantiateMVars proof)
  if width = 0 then throwError "Empty three-star formula"
  let a := formula.appFn!.appArg!
  let b := formula.appArg!
  let middle := start + width / 2
  let ha ← justify h k v a labels start middle
  let hb ← justify h k v b labels middle stop
  return mkApp5 (mkConst ``satisfies_and) v a b ha hb

elab "replay_three_paired_stars " name:ident index:num fingerprint:num certificate:term : command => do
  Lean.Elab.Command.liftTermElabM do
    let .lit (.strVal contents) ← elabTermEnsuringType certificate (mkConst ``String)
      | throwError "Expected literal certificate data"
    unless certificateFingerprint contents == fingerprint.getNat.toUInt64 do
      throwErrorAt certificate "Certificate bytes differ from the fingerprint pinned in Lean source"
    let data ← Lean.ofExcept (Json.parse contents)
    let input ← Lean.ofExcept ((data.getObjVal? "cnf").bind Json.getStr?)
    let trace ← Lean.ofExcept ((data.getObjVal? "lrat").bind Json.getStr?)
    let labels ← Lean.ofExcept ((data.getObjVal? "labels").bind Json.getArr?)
    let (_, _, formula, replay) ← Mathlib.Tactic.Sat.fromLRATAux input trace name.getId
    let supportType := mkApp (mkConst ``Finset [Level.zero]) (mkApp (mkConst ``Q) (mkNatLit 9))
    let caseIndex ← elabTermEnsuringType index (mkApp (mkConst ``Fin) (mkNatLit 2))
    synthesizeSyntheticMVarsNoPostponing
    let caseIndex ← instantiateMVars caseIndex
    withLocalDeclD `C supportType fun C =>
    withLocalDeclD `D supportType fun D =>
    withLocalDeclD `h (mkApp3 (mkConst ``Geometry) C D caseIndex) fun h => do
      let v := mkApp (mkConst ``valuation) (mkApp2 (mkConst ``support) C D)
      let follows ← justify (mkIdent `h) index.getNat v formula labels 0 labels.size
      let value ← mkLambdaFVars #[C, D, h] (mkApp2 replay v follows)
      let type ← mkForallFVars #[C, D, h] (mkConst ``False)
      addDecl <| .thmDecl {name := name.getId, levelParams := [], type, value}

set_option maxHeartbeats 0 in
replay_three_paired_stars firstPlacement 0 10957014677974823764
  (include_str "../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars0.result.json")

set_option maxHeartbeats 0 in
replay_three_paired_stars secondPlacement 1 4332099530027988726
  (include_str "../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9ThreePairedStars1.result.json")

/-- Neither normalized three-pair star placement has a cubic shore with exterior
evenness. The contradiction uses the opposite shore only through its core leaves. -/
theorem no_three_paired_stars {C D : Finset (Q 9)} (k : Fin 2) (h : Geometry C D k) : False := by
  fin_cases k
  · exact firstPlacement C D h
  · exact secondPlacement C D h

#print axioms no_three_paired_stars

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9ThreePairedStars
