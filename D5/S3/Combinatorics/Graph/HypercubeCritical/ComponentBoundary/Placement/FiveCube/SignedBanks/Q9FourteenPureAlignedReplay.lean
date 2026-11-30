import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9K33ReplayBatches
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenCounterAssignment

set_option autoImplicit false
set_option maxRecDepth 50000
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureAlignedReplay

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
open Q9FourteenCounterAssignment
open private wordBank_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureUnsignedRows
open private differingAxes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private satisfies_positive_list from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactCNF
open private satisfies_one satisfies_and from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactGeometryReplay

private def prohibited (A : Finset Axis) : Prop :=
  A ⊆ ({0, 1, 2, 3, 4} : Finset Axis) ∨
    ∃ i : Fin 4, A = {0, transverse i} ∨ A = {1, transverse i}

instance (A : Finset Axis) : Decidable (prohibited A) := by unfold prohibited; infer_instance

structure Geometry (S : Bool → Finset (Q 9)) (P : Bool → Finset Mask) : Prop where
  regular : ∀ c, LocalRules (S c)
  separate : ∀ x ∈ S false, ∀ y ∈ S true, 2 ≤ hammingDist x y
  no_contact : ∀ A, prohibited A → A ∉ minimumDisplacements (S false) (S true) false 2
  banks : ∀ c, chosenSupport (S c) false = (P c).map cubeMask.toEmbedding
  bounds : Bounds S

private theorem absent {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (c : Bool) (w : Word)
    (hpar : Q9IsotropicHuang.parity (cubeBitVec 9 w) = false)
    (hout : wordBank w ∉ P c) :
    (valuation S).satisfies [neg (.occupied c w)] := by
  apply absentBankClause c w hpar
  simpa only [h.banks, mem_map_equiv, Equiv.symm_apply_apply] using hout

private theorem present {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (c : Bool) (p : Mask)
    (ws : List Word) (hp : p ∈ P c) (hws : (chosenBankWords p) ⊆ ws.toFinset) :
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

private theorem closeReverse {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (u v : Word)
    (hd : hammingDist (cubeBitVec 9 v) (cubeBitVec 9 u) ≤ 1) :
    (valuation S).satisfies [neg (.occupied true u), neg (.occupied false v)] := by
  intro hu hv
  exact closeClause h.separate v u hd hv hu

private theorem badContact {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (u v : Word)
    (hpar : Q9IsotropicHuang.parity (cubeBitVec 9 u) = false)
    (hd : hammingDist (cubeBitVec 9 u) (cubeBitVec 9 v) = 2)
    (hb : prohibited (differingAxes (cubeBitVec 9 u) (cubeBitVec 9 v))) :
    (valuation S).satisfies [neg (.occupied false u), neg (.occupied true v)] :=
  absentDisplacementClause u v hpar hd (h.no_contact _ hb)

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

private def inputLength (g : Group) : Nat :=
  if g.val < 16 then 64 else if g.val < 18 then 256 else 512

private theorem inputLength_eq (g : Group) : (inputs g).length = inputLength g := by
  fin_cases g <;> decide +kernel

private def localLiteral (g : Group) (l : Sat.Literal) : Bool :=
  decide (FourteenSeqCounter.index l < 9216 ∨ owner (FourteenSeqCounter.index l) = some g)

private theorem ordinary {S : Bool → Finset (Q 9)} {c : List Sat.Literal}
    (h : (valuation S).satisfies c)
    (hsmall : c.all (fun l => decide (FourteenSeqCounter.index l < 9216)) = true) :
    (assignment S).satisfies c :=
  Q9FourteenCounterAssignment.ordinary h (fun l hl => of_decide_eq_true (List.all_eq_true.mp hsmall l hl))

private theorem lowerCounter {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (g : Group) (d : Nat) (step : FourteenSeqCounter.Step)
    (hk : 0 < inputLength g - lo g) (hn : inputLength g - lo g + 1 < inputLength g)
    (hd : d < inputLength g - (inputLength g - lo g))
    (hv : step.valid (inputLength g) (inputLength g - lo g) d)
    (hlocal : (FourteenSeqCounter.stepClause (base g) ((inputs g).map Sat.Literal.negate)
      ((inputs g).length - lo g) d step).all (localLiteral g) = true) :
    (assignment S).satisfies (FourteenSeqCounter.stepClause (base g)
      ((inputs g).map Sat.Literal.negate) ((inputs g).length - lo g) d step) := by
  rw [← inputLength_eq g] at hk hn hd hv
  exact counter_clause h.bounds g (FourteenSeqCounter.lower_step_mem hk hn hd hv) (fun l hl => of_decide_eq_true (List.all_eq_true.mp hlocal l hl))

private theorem upperCounter {S : Bool → Finset (Q 9)} {P : Bool → Finset Mask}
    (h : Geometry S P) (g : Group) (d : Nat) (step : FourteenSeqCounter.Step)
    (hk : 0 < hi g) (hn : hi g + 1 < inputLength g)
    (hd : d < inputLength g - hi g)
    (hv : step.valid (inputLength g) (hi g) d)
    (hlocal : (FourteenSeqCounter.stepClause (base g + FourteenSeqCounter.auxSize
      (inputs g).length ((inputs g).length - lo g)) (inputs g) (hi g) d step).all
      (localLiteral g) = true) :
    (assignment S).satisfies (FourteenSeqCounter.stepClause
      (base g + FourteenSeqCounter.auxSize (inputs g).length ((inputs g).length - lo g))
      (inputs g) (hi g) d step) := by
  rw [← inputLength_eq g] at hn hd hv
  exact counter_clause h.bounds g (FourteenSeqCounter.upper_step_mem hk hn hd hv) (fun l hl => of_decide_eq_true (List.all_eq_true.mp hlocal l hl))

private def clauseProof (h : Ident) (spec : Json) : TermElabM Term := do
  let row ← Lean.ofExcept spec.getArr?
  let kind ← Lean.ofExcept row[0]!.getStr?
  if kind = "counter" then
    let g := Syntax.mkNumLit (toString (← Lean.ofExcept row[1]!.getNat?))
    let d := Syntax.mkNumLit (toString (← Lean.ofExcept row[3]!.getNat?))
    let j := Syntax.mkNumLit (toString (← Lean.ofExcept row[5]!.getNat?))
    let step ← match ← Lean.ofExcept row[4]!.getNat? with
      | 0 => `(FourteenSeqCounter.Step.enter)
      | 1 => `(FourteenSeqCounter.Step.carry $j)
      | 2 => `(FourteenSeqCounter.Step.increment $j)
      | _ => `(FourteenSeqCounter.Step.overflow)
    if (← Lean.ofExcept row[2]!.getNat?) = 0 then
      return ← `(lowerCounter $h $g $d $step (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
    return ← `(upperCounter $h $g $d $step (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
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

private partial def justifyBatches (name : Name) (vars : Array Expr) (v formula : Expr)
    (labels : Array Json) (start stop : Nat) : TermElabM Expr := do
  if stop - start ≤ 256 then
    let proof ← justify (mkIdent `h) v formula labels start stop
    let saved ← mkAuxDeclName (name ++ `inputs)
    let type ← mkForallFVars vars (mkApp2 (mkConst ``Sat.Valuation.satisfies_fmla) v formula)
    let value ← mkLambdaFVars vars proof
    addDecl <| .thmDecl {name := saved, levelParams := [], type, value}
    return mkAppN (mkConst saved) vars
  let a := formula.appFn!.appArg!
  let b := formula.appArg!
  let middle := start + (stop - start) / 2
  let ha ← justifyBatches name vars v a labels start middle
  let hb ← justifyBatches name vars v b labels middle stop
  return mkApp5 (mkConst ``satisfies_and) v a b ha hb

elab "replay_fourteen_pure " satisfied:ident impossible:ident layout:term " from " certificate:term : command => do
  Lean.Elab.Command.liftTermElabM do
    let .lit (.strVal contents) ← elabTermEnsuringType certificate (mkConst ``String)
      | throwError "Expected literal fourteenPure certificate data"
    let layoutType ← mkArrow (mkConst ``Bool)
      (mkApp (mkConst ``Finset [Level.zero]) (mkConst ``Mask))
    let P ← elabTermEnsuringType layout layoutType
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
    withLocalDeclD `h (mkApp2 (mkConst ``Geometry) S P) fun h => do
      let vars := #[S, h]
      let v := mkApp (mkConst ``assignment) S
      let follows ← justifyBatches impossibleName vars v formula labels 0 labels.size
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



end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureAlignedReplay
