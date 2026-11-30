import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9K33ReplayBatches
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterClauses

set_option autoImplicit false
set_option maxRecDepth 50000
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase10Replay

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
  | false => {0, 1, 2, 3, 4, 5, 8, 9}
  | true => {0, 1, 6, 7, 10, 11, 12, 13, 14, 15}

private def prohibited (A : Finset Axis) : Prop :=
  A ⊆ ({0, 1, 2, 3, 4} : Finset Axis) ∨
    ∃ i : Fin 4, A = {0, transverse i} ∨ A = {1, transverse i}

instance (A : Finset Axis) : Decidable (prohibited A) := by unfold prohibited; infer_instance

private def baseIndex : Nat := 9216 + 16 * 799

private def inputWords : List Word :=
  [
    0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30,
    33, 34, 36, 39, 40, 43, 45, 46, 48, 51, 53, 54, 57, 58, 60, 63,
    65, 66, 68, 71, 72, 75, 77, 78, 80, 83, 85, 86, 89, 90, 92, 95,
    96, 99, 101, 102, 105, 106, 108, 111, 113, 114, 116, 119, 120, 123, 125, 126,
    129, 130, 132, 135, 136, 139, 141, 142, 144, 147, 149, 150, 153, 154, 156, 159,
    160, 163, 165, 166, 169, 170, 172, 175, 177, 178, 180, 183, 184, 187, 189, 190,
    192, 195, 197, 198, 201, 202, 204, 207, 209, 210, 212, 215, 216, 219, 221, 222,
    225, 226, 228, 231, 232, 235, 237, 238, 240, 243, 245, 246, 249, 250, 252, 255,
    257, 258, 260, 263, 264, 267, 269, 270, 272, 275, 277, 278, 281, 282, 284, 287,
    288, 291, 293, 294, 297, 298, 300, 303, 305, 306, 308, 311, 312, 315, 317, 318,
    320, 323, 325, 326, 329, 330, 332, 335, 337, 338, 340, 343, 344, 347, 349, 350,
    353, 354, 356, 359, 360, 363, 365, 366, 368, 371, 373, 374, 377, 378, 380, 383,
    384, 387, 389, 390, 393, 394, 396, 399, 401, 402, 404, 407, 408, 411, 413, 414,
    417, 418, 420, 423, 424, 427, 429, 430, 432, 435, 437, 438, 441, 442, 444, 447,
    449, 450, 452, 455, 456, 459, 461, 462, 464, 467, 469, 470, 473, 474, 476, 479,
    480, 483, 485, 486, 489, 490, 492, 495, 497, 498, 500, 503, 504, 507, 509, 510
  ]

private def minimumInputs : List Sat.Literal :=
  inputWords.map fun w => pos (.occupied false w)

private def extended (S : Bool → Finset (Q 9)) : Sat.Valuation :=
  FourteenSeqCounter.extend (valuation S) baseIndex minimumInputs 33 256

private theorem minimumInputs_fresh : ∀ l ∈ minimumInputs, FourteenSeqCounter.index l < baseIndex :=
  by decide +kernel

private theorem minimumInputs_length : minimumInputs.length = 256 := by decide +kernel

structure Geometry (S : Bool → Finset (Q 9)) : Prop where
  regular : ∀ c, LocalRules (S c)
  separate : ∀ x ∈ S false, ∀ y ∈ S true, 2 ≤ hammingDist x y
  no_contact : ∀ A, prohibited A → A ∉ minimumDisplacements (S false) (S true) false 2
  banks : ∀ c, chosenSupport (S c) false = (caseSupport c).map cubeMask.toEmbedding
  lower : 33 ≤ FourteenSeqCounter.count (valuation S) minimumInputs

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

private theorem ordinary {S : Bool → Finset (Q 9)} {c : Sat.Clause}
    (hs : (valuation S).satisfies c)
    (hsmall : c.all (fun l => decide (FourteenSeqCounter.index l < baseIndex)) = true) :
    (extended S).satisfies c := by
  change List Sat.Literal at c
  induction c with
  | nil => exact hs
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.mp hsmall
    have he : extended S (FourteenSeqCounter.index x) = valuation S (FourteenSeqCounter.index x) :=
      FourteenSeqCounter.extend_outside (Or.inl (of_decide_eq_true hx))
    intro hf
    apply ih _ hxs
    apply hs
    cases x <;> dsimp only [FourteenSeqCounter.index] at he <;>
      simpa only [Sat.Valuation.neg, he] using hf

private theorem minimumClause {S : Bool → Finset (Q 9)} (h : Geometry S)
    (d : Nat) (step : FourteenSeqCounter.Step)
    (hd : d < 33) (hv : step.valid 256 223 d) :
    (extended S).satisfies (FourteenSeqCounter.stepClause baseIndex
      (minimumInputs.map Sat.Literal.negate) 223 d step) := by
  have hs := FourteenSeqCounter.satisfyingExtension (valuation S) baseIndex minimumInputs 33 256 []
    minimumInputs_fresh (by simp) (fun _ => ⟨h.lower,
      minimumInputs_length ▸ List.countP_le_length⟩)
  have hmem := FourteenSeqCounter.lower_step_mem (base := baseIndex) (lo := 33) (hi := 256)
    (xs := minimumInputs) (d := d) (s := step) (by rw [minimumInputs_length]; decide)
    (by rw [minimumInputs_length]; decide) (by simpa [minimumInputs_length] using hd)
    (by simpa [minimumInputs_length] using hv)
  exact hs.prop _ (by simpa only [minimumInputs_length, show 256 - 33 = 223 from rfl] using hmem)

private def ordinaryProof (h : Ident) (spec : Json) : TermElabM Term := do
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

private def clauseProof (h : Ident) (spec : Json) : TermElabM Term := do
  let row ← Lean.ofExcept spec.getArr?
  let kind ← Lean.ofExcept row[0]!.getStr?
  if kind = "counter" then
    let d := Syntax.mkNumLit (toString (← Lean.ofExcept row[1]!.getNat?))
    let j := Syntax.mkNumLit (toString (← Lean.ofExcept row[3]!.getNat?))
    let step ← match ← Lean.ofExcept row[2]!.getNat? with
      | 0 => `(FourteenSeqCounter.Step.enter)
      | 1 => `(FourteenSeqCounter.Step.carry $j)
      | 2 => `(FourteenSeqCounter.Step.increment $j)
      | _ => `(FourteenSeqCounter.Step.overflow)
    return ← `(minimumClause $h $d $step (by decide +kernel) (by decide +kernel))
  let proof ← ordinaryProof h spec
  return ← `(ordinary $proof (by decide +kernel))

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
      let v := mkApp (mkConst ``extended) S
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
replay_six_axis_fourteenPure case10Input no_case10 (include_str "../../../../../../../../../Evidence/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase10Steps.result.json")


#print axioms no_case10

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase10Replay
