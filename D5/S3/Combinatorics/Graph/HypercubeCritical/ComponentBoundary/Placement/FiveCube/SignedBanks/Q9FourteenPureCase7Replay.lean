import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9K33ReplayBatches
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

set_option autoImplicit false
set_option maxRecDepth 50000
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase7Replay

open Lean Meta Elab Term
open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open Q9SharedContactCNF (Word Axis Variable pos neg)
open Q9TightDistanceTwoCNF (valuation valuation_occupied)
open Q9SharedContactNormalized (LocalRules)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9FourteenPureUnsignedRows
open private wordBank_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
open private differingAxes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private satisfies_positive_list from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactCNF
open private satisfies_one satisfies_and from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

private def caseSupport : Bool → Finset Mask
  | false => {0, 1, 3, 5, 9, 10, 11, 15}
  | true => {0, 1, 2, 4, 6, 7, 8, 12, 13, 14}

private def prohibited (A : Finset Axis) : Prop :=
  A ⊆ ({0, 1, 2, 3, 4} : Finset Axis) ∨
    ∃ i : Fin 4, A = {0, transverse i} ∨ A = {1, transverse i}

instance (A : Finset Axis) : Decidable (prohibited A) := by unfold prohibited; infer_instance

structure Geometry (S : Bool → Finset (Q 9)) : Prop where
  regular : ∀ c, LocalRules (S c)
  separate : ∀ x ∈ S false, ∀ y ∈ S true, 2 ≤ hammingDist x y
  no_contact : ∀ A, prohibited A → A ∉ minimumDisplacements (S false) (S true) false 2
  banks : ∀ c, chosenSupport (S c) false = (caseSupport c).map cubeMask.toEmbedding

private theorem absent {S : Bool → Finset (Q 9)} (h : Geometry S) (c : Bool) (w : Word)
    (hpar : Q9IsotropicHuang.parity (cubeBitVec 9 w) = false)
    (hout : wordBank w ∉ caseSupport c) :
    (valuation S).satisfies [neg (.occupied c w)] := by
  apply absentBankClause c w hpar
  simpa only [h.banks, mem_map_equiv, Equiv.symm_apply_apply] using hout

private theorem present {S : Bool → Finset (Q 9)} (h : Geometry S) (c : Bool) (p : Mask)
    (ws : List Word) (hp : p ∈ caseSupport c) (hws : (chosenBankWords p) ⊆ ws.toFinset) :
    (valuation S).satisfies (ws.map fun w => pos (.occupied c w)) := by
  have hm : cubeMask p ∈ chosenSupport (S c) false := by simpa [h.banks] using hp
  simp only [chosenSupport, mem_filter, mem_univ, true_and] at hm
  obtain ⟨x, hx⟩ := hm
  obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
  have hbank : w ∈ chosenBankWords p := by
    rw [mem_chosenBankWords]
    obtain ⟨_, hpar, hproj⟩ := Q9TransverseEdgeProfile.mem_bank.mp hx
    exact ⟨hpar, cubeMask.injective ((wordBank_apply w).symm.trans hproj)⟩
  rw [show (ws.map fun w => pos (.occupied c w)) = (ws.map (Variable.occupied c)).map pos by
    simp [List.map_map, Function.comp_def]]
  apply satisfies_positive_list
  intro hall
  exact hall (.occupied c w)
    (List.mem_map.mpr ⟨w, List.mem_toFinset.mp (hws hbank), rfl⟩)
    ((valuation_occupied S c w).mpr (Q9TransverseEdgeProfile.mem_bank.mp hx).1)

private theorem closeReverse {S : Bool → Finset (Q 9)} (h : Geometry S) (u v : Word)
    (hd : hammingDist (cubeBitVec 9 v) (cubeBitVec 9 u) ≤ 1) :
    (valuation S).satisfies [neg (.occupied true u), neg (.occupied false v)] := by
  intro hu hv
  exact closeClause h.separate v u hd hv hu

private theorem badContact {S : Bool → Finset (Q 9)} (h : Geometry S) (u v : Word)
    (hpar : Q9IsotropicHuang.parity (cubeBitVec 9 u) = false)
    (hd : hammingDist (cubeBitVec 9 u) (cubeBitVec 9 v) = 2)
    (hb : prohibited (differingAxes (cubeBitVec 9 u) (cubeBitVec 9 v))) :
    (valuation S).satisfies [neg (.occupied false u), neg (.occupied true v)] :=
  absentDisplacementClause u v hpar hd (h.no_contact _ hb)

private def clauseProof (h : Ident) (spec : Json) : TermElabM Term := do
  let row ← Lean.ofExcept spec.getArr?
  let kind ← Lean.ofExcept row[0]!.getStr?
  let number (i : Nat) := Lean.ofExcept row[i]!.getNat?
  let lit (i : Nat) : TermElabM NumLit := return Syntax.mkNumLit (toString (← number i))
  let c ← if (← number 1) = 0 then `(false) else `(true)
  let w ← lit 2
  if kind = "contact" then
    let u ← lit 1
    return ← `(badContact $h $u $w (by decide +kernel) (by decide +kernel) (by decide +kernel))
  if kind = "close" then
    let v ← lit 3
    if (← number 1) = 0 then
      return ← `(closeClause (Geometry.separate $h) $w $v (by decide +kernel))
    return ← `(closeReverse $h $w $v (by decide +kernel))
  if kind = "absent" then
    return ← `(absent $h $c $w (by decide +kernel) (by decide +kernel))
  if kind = "present" then
    let ws ← Lean.ofExcept row[3]!.getArr?
    let words ← ws.mapM fun item => do
      let j := Syntax.mkNumLit (toString (← Lean.ofExcept item.getNat?))
      `(($j : Word))
    return ← `(present $h $c $w [$words,*] (by decide +kernel) (by decide +kernel))
  let rules ← `(Geometry.regular $h $c)
  if kind = "square" then
    let i ← lit 3
    let j ← lit 4
    return ← `(Q9TightDistanceTwoCNF.squareClause $c $rules $w $i $j (by decide))
  if kind = "parity" then
    let step ← lit 3
    let sign ← lit 4
    return ← `(Q9TightDistanceTwoCNF.parityClause $c $rules $w $step $sign)
  if kind = "upper" || kind = "lower" then
    let axes ← Lean.ofExcept row[3]!.getArr?
    let axes ← axes.mapM fun axis => do
      let i := Syntax.mkNumLit (toString (← Lean.ofExcept axis.getNat?))
      `(($i : Axis))
    if kind = "upper" then
      return ← `(Q9TightDistanceTwoCNF.upperClause $c $rules $w [$axes,*] (by decide))
    return ← `(Q9TightDistanceTwoCNF.lowerClause $c $rules $w [$axes,*] (by decide))
  throwError "Invalid clause kind {kind}"

private partial def justify (h : Ident) (v formula : Expr) (labels : Array Json)
    (start stop : Nat) : TermElabM Expr := do
  let width := stop - start
  if width = 1 then
    unless formula.isAppOfArity ``Sat.Fmla.one 1 do
      throwError "Fourteen-pure labels do not match row {start + 1}"
    let clause := formula.appArg!
    let term ← clauseProof h labels[start]!
    let expected := mkApp2 (mkConst ``Sat.Valuation.satisfies) v clause
    let proof ← withRef term <| withoutErrToSorry do
      let proof ← elabTermEnsuringType term expected
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    return mkApp3 (mkConst ``satisfies_one) v clause proof
  unless width > 1 && formula.isAppOfArity ``Sat.Fmla.and 2 do
    throwError "Fourteen-pure labels do not match rows {start + 1} through {stop}"
  let a := formula.appFn!.appArg!
  let b := formula.appArg!
  let middle := start + width / 2
  let ha ← justify h v a labels start middle
  let hb ← justify h v b labels middle stop
  return mkApp5 (mkConst ``satisfies_and) v a b ha hb

elab "replay_six_axis_fourteenPure " satisfied:ident impossible:ident certificate:term : command => do
  Lean.Elab.Command.liftTermElabM do
    let .lit (.strVal contents) ← elabTermEnsuringType certificate (mkConst ``String)
      | throwError "Expected literal fourteenPure certificate data"
    let data ← Lean.ofExcept (Json.parse contents)
    let input ← Lean.ofExcept ((data.getObjVal? "cnf").bind Json.getStr?)
    let trace ← Lean.ofExcept ((data.getObjVal? "lrat").bind Json.getStr?)
    let labels ← Lean.ofExcept ((data.getObjVal? "labels").bind Json.getArr?)
    let ns ← getCurrNamespace
    let satisfiedName := ns ++ satisfied.getId
    let impossibleName := ns ++ impossible.getId
    let Std.Internal.Parsec.ParseResult.success _ (_, rows) :=
      Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_, input.startPos⟩
      | throwError "Could not parse the fourteenPure CNF"
    unless rows.size == labels.size do
      throwError "Fourteen-pure input and labels have different lengths"
    let formula := Mathlib.Tactic.Sat.buildConj rows 0 rows.size
    let ctxName ← mkAuxDeclName (impossibleName ++ `ctx)
    addDecl <| .defnDecl {
      name := ctxName
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := formula
      hints := .regular 0
      safety := .safe
    }
    let ctx := Lean.mkConst ctxName
    let supportType := mkArrow (mkConst ``Bool)
      (mkApp (mkConst ``Finset [Level.zero]) (mkApp (mkConst ``Q) (mkNatLit 9)))
    withLocalDeclD `S (← supportType) fun S =>
    withLocalDeclD `h (mkApp (mkConst ``Geometry) S) fun h => do
      let vars := #[S, h]
      let v := mkApp (mkConst ``valuation) S
      let follows ← justify (mkIdent `h) v formula labels 0 labels.size
      let type ← mkForallFVars vars (mkApp2 (mkConst ``Sat.Valuation.satisfies_fmla) v ctx)
      let value ← mkLambdaFVars vars follows
      addDecl <| .thmDecl {name := satisfiedName, levelParams := [], type, value}
      let Std.Internal.Parsec.ParseResult.success _ steps :=
        Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, trace.startPos⟩
        | throwError "Could not parse the fourteenPure LRAT certificate"
      let replay ← Q9K33ReplayBatches.replay impossibleName ctx formula rows steps
      let type ← mkForallFVars vars (mkConst ``False)
      let value ← mkLambdaFVars vars (mkApp2 replay v (mkAppN (mkConst satisfiedName) vars))
      addDecl <| .thmDecl {name := impossibleName, levelParams := [], type, value}


set_option maxHeartbeats 0 in
replay_six_axis_fourteenPure case7Input no_case7 (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase7.result.json")

open Classical in
/-- This two-mixed-bank layout is impossible for separated balanced cubics,
independently of their total order. -/
theorem no_adjacent_mixed_case7 {R B : Finset (Q 9)}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements R B false 2,
      ¬ T ⊆ ({0, 1, 2, 3, 4} : Finset Axis))
    (hmiss : ∀ i : Fin 4,
      ({0, transverse i} : Finset Axis) ∉ minimumDisplacements R B false 2 ∧
      ({1, transverse i} : Finset Axis) ∉ minimumDisplacements R B false 2)
    (hR : chosenSupport R false = ({0, 1, 3, 5, 9, 10, 11, 15} : Finset Mask).map
      cubeMask.toEmbedding)
    (hB : chosenSupport B false = ({0, 1, 2, 4, 6, 7, 8, 12, 13, 14} : Finset Mask).map
      cubeMask.toEmbedding) : False := by
  let S : Bool → Finset (Q 9) := fun c => if c then B else R
  refine no_case7 S ⟨?_, hsep, ?_, ?_⟩
  · intro c
    cases c
    · exact cubic_localRules hr hbR
    · exact cubic_localRules hs hbB
  · intro T hT
    rcases hT with hin | ⟨i, hi | hi⟩
    · exact fun hm => hinside T hm hin
    · subst T
      exact (hmiss i).1
    · subst T
      exact (hmiss i).2
  · intro c
    cases c
    · exact hR
    · exact hB

#print axioms no_adjacent_mixed_case7


end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase7Replay
