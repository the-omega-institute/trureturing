/- GID: D5/S3/Weil/Separator/SourceSquareMomentObstruction
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/SourceSquareMomentObstruction
   mirror-E: D5/E/S3/Weil/Separator/SourceSquareMomentObstruction.result--json
   anchors: []
   utility: kind=checker; basis=refutes=gid:D5/S3/Weil/Separator/SourceSquareMomentObstruction.triple_claim; result=D5/S3/Weil/Separator/SourceSquareMomentObstruction.result; claim=D5/S3/Weil/Separator/SourceSquareMomentObstruction.triple_claim
   digest: Five original arcsine square moments exclude three bounded eight-digit sources. -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Lean.Elab.BuiltinTerm
import Lean.Elab.Tactic.Omega
import Lean.Data.Json.Parser
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Grind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace D5.S3.Weil.Separator.SourceSquareMomentObstruction

open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private inductive PExpr (n : ℕ) where
  | c (a : ℕ)
  | x (i : Fin n)
  | add (a b : PExpr n)
  | mul (a b : PExpr n)

private def peval {n : ℕ} (p : PExpr n) (h : Fin n → ℤ) : ℤ :=
  match p with
  | .c a => (a : ℤ)
  | .x i => h i
  | .add a b => peval a h + peval b h
  | .mul a b => peval a h * peval b h

private theorem peval_const {n : ℕ} (a : ℕ) (h : Fin n → ℤ) :
    peval (.c a) h = (a : ℤ) := rfl

private theorem peval_var {n : ℕ} (i : Fin n) (h : Fin n → ℤ) :
    peval (.x i) h = h i := rfl

private theorem peval_add {n : ℕ} (a b : PExpr n) (h : Fin n → ℤ) :
    peval (.add a b) h = peval a h + peval b h := rfl

private theorem peval_mul {n : ℕ} (a b : PExpr n) (h : Fin n → ℤ) :
    peval (.mul a b) h = peval a h * peval b h := rfl

private theorem peval_nonneg {n : ℕ} (p : PExpr n)
    (h : Fin n → ℤ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ peval p h := by
  induction p with
  | c a => rw [peval_const]; exact Int.natCast_nonneg a
  | x i => rw [peval_var]; exact hh i
  | add a b ha hb => rw [peval_add]; exact add_nonneg ha hb
  | mul a b ha hb => rw [peval_mul]; exact mul_nonneg ha hb

private def q (n : ℕ) : ℤ := (Nat.choose (2 * n) n : ℤ) * 4 ^ (18 - n)

private def moment (h b : Fin 8 → ℤ) (r : Fin 5) : ℤ :=
  ∑ j, b j * ∑ l, h l * q (j.val + l.val + r.val)

private def jet0 (b : Fin 8 → ℤ) : ℤ := ∑ j, b j
private def jet1 (b : Fin 8 → ℤ) : ℤ := ∑ j, (j.val : ℤ) * b j
private def jet2 (b : Fin 8 → ℤ) : ℤ := ∑ j, (Nat.choose j.val 2 : ℤ) * b j

private def certificateFingerprint (text : String) : UInt64 :=
  text.toUTF8.foldl (fun digest byte => (digest ^^^ byte.toUInt64) * 1099511628211)
    14695981039346656037

open Lean in
private partial def expressionExpr (arity : Nat) (n : Expr) (indices : Array Expr)
    (data : Json) : CoreM Expr := do
  let entries ← Lean.ofExcept data.getArr?
  if entries.size != 2 && entries.size != 3 then
    throwError "Invalid polynomial node"
  let tag ← Lean.ofExcept entries[0]!.getStr?
  match tag with
  | "c" =>
    let coefficient ← Lean.ofExcept entries[1]!.getNat?
    pure (mkApp2 (mkConst ``PExpr.c) n (mkNatLit coefficient))
  | "x" =>
    let i ← Lean.ofExcept entries[1]!.getNat?
    if arity ≤ i then throwError "Polynomial variable exceeds its arity"
    pure (mkApp2 (mkConst ``PExpr.x) n indices[i]!)
  | "add" =>
    let a ← expressionExpr arity n indices entries[1]!
    let b ← expressionExpr arity n indices entries[2]!
    pure (mkApp3 (mkConst ``PExpr.add) n a b)
  | "mul" =>
    let a ← expressionExpr arity n indices entries[1]!
    let b ← expressionExpr arity n indices entries[2]!
    pure (mkApp3 (mkConst ``PExpr.mul) n a b)
  | _ => throwError "Unknown polynomial node"

open Lean Elab Command Term Meta in
elab "load_positive_polynomials " fingerprint:num certificate:term : command => do
  let records ← liftTermElabM do
    let .lit (.strVal contents) ← elabTermEnsuringType certificate (mkConst ``String)
      | throwError "Expected literal polynomial data"
    unless certificateFingerprint contents == fingerprint.getNat.toUInt64 do
      throwError "Polynomial certificate differs from its source-pinned fingerprint"
    let artifact ← Lean.ofExcept (Json.parse contents)
    let data ← Lean.ofExcept (artifact.getObjVal? "result")
    Lean.ofExcept ((data.getObjVal? "polynomials").bind Json.getArr?)
  let currentNamespace ← getCurrNamespace
  for record in records do
    let nameText ← Lean.ofExcept ((record.getObjVal? "name").bind Json.getStr?)
    try
      let declaration ← liftTermElabM do
        let arity ← Lean.ofExcept ((record.getObjVal? "arity").bind Json.getNat?)
        let data ← Lean.ofExcept (record.getObjVal? "expression")
        let n := mkNatLit arity
        let mut indices : Array Expr := #[]
        for i in [:arity] do
          let index := mkNatLit i
          let proof ← elabTerm
            (← `(show ($(quote i) : Nat) < $(quote arity) from by decide)) none
          indices := indices.push (mkApp3 (mkConst ``Fin.mk) n index proof)
        let value ← expressionExpr arity n indices data
        Term.synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        let userName := currentNamespace ++ Name.mkSimple nameText
        let privateName := mkPrivateName (← getEnv) userName
        pure (Declaration.defnDecl {
          name := privateName
          levelParams := []
          type := mkApp (mkConst ``PExpr) n
          value := value
          hints := .regular 0
          safety := .safe })
      liftCoreM <| withOptions (Lean.Elab.async.set · false) do
        addAndCompile declaration
    catch exception =>
      throwError "Polynomial {nameText}: {exception.toMessageData}"

load_positive_polynomials 3009839181726039755
  (include_str "../../../../Evidence/D5/S3/Weil/Separator/SourceSquareMomentObstruction.result.json")

private theorem peval_zero {n : ℕ} (h : Fin n → ℤ) :
    peval (.c 0) h = 0 := rfl

attribute [local irreducible] peval

private def vD (h : Fin 8 → ℤ) : ℤ := (∑ i, h i ^ 5) + peval vDrem h

private def v0 (h : Fin 8 → ℤ) : ℤ := peval v0P h - peval v0N h

private def v1 (h : Fin 8 → ℤ) : ℤ := peval v1P h - peval v1N h

private def v2 (h : Fin 8 → ℤ) : ℤ := peval v2P h - peval v2N h

private def v3 (h : Fin 8 → ℤ) : ℤ := peval v3P h - peval v3N h

private def v4 (h : Fin 8 → ℤ) : ℤ := peval v4P h - peval v4N h

private def v5 (h : Fin 8 → ℤ) : ℤ := peval v5P h - peval v5N h

private def v6 (h : Fin 8 → ℤ) : ℤ := peval v6P h - peval v6N h

private def v7 (h : Fin 8 → ℤ) : ℤ := peval v7P h - peval v7N h

private theorem vD_pos (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) (hn : h ≠ 0) :
    0 < vD h := by
  have hp : ∃ i, 0 < h i := by
    by_contra hp
    push_neg at hp
    apply hn
    funext i
    exact le_antisymm (hp i) (hh i)
  obtain ⟨i, hi⟩ := hp
  have hs : 0 < ∑ j : Fin 8, h j ^ 5 :=
    Finset.sum_pos' (fun j _ => pow_nonneg (hh j) _) ⟨i, Finset.mem_univ i, pow_pos hi _⟩
  exact lt_of_lt_of_le hs (le_add_of_nonneg_right (peval_nonneg vDrem h hh))

set_option profiler true in
private theorem v_column_0 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (0 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (0 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (0 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (0 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (0 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_1 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (1 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (1 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (1 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (1 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (1 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_2 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (2 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (2 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (2 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (2 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (2 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_3 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 1 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (3 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (3 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (3 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (3 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (3 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev0 : v0 h = av0, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av0 av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_4 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (4 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (4 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (4 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (4 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (4 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_5 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 1 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (5 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (5 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (5 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (5 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (5 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev1 : v1 h = av1, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av1 av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_6 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 0 + v3 h * (∑ l : Fin 8, h l * q (6 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (6 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (6 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (6 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (6 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem v_column_7 (h : Fin 8 → ℤ) :
    vD h * 1 = v0 h * 0 + v1 h * 0 + v2 h * 1 + v3 h * (∑ l : Fin 8, h l * q (7 + l.val + 0)) + v4 h * (∑ l : Fin 8, h l * q (7 + l.val + 1)) + v5 h * (∑ l : Fin 8, h l * q (7 + l.val + 2)) + v6 h * (∑ l : Fin 8, h l * q (7 + l.val + 3)) + v7 h * (∑ l : Fin 8, h l * q (7 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hevD : vD h = avD, hev2 : v2 h = av2, hev3 : v3 h = av3, hev4 : v4 h = av4, hev5 : v5 h = av5, hev6 : v6 h = av6, hev7 : v7 h = av7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst avD av2 av3 av4 av5 av6 av7
  simp only [vD, v0, v1, v2, v3, v4, v5, v6, v7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, v0P, v0N, v1P, v1N, v2P, v2N, v3P, v3N, v4P, v4N, v5P, v5N, v6P, v6N, v7P, v7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

private theorem v_readout (h b : Fin 8 → ℤ) :
    vD h * (jet0 b) = v0 h * (b 3) + v1 h * (b 5) + v2 h * (b 7) + v3 h * moment h b 0 + v4 h * moment h b 1 + v5 h * moment h b 2 + v6 h * moment h b 3 + v7 h * moment h b 4 := by
  have h0 := v_column_0 h
  have h1 := v_column_1 h
  have h2 := v_column_2 h
  have h3 := v_column_3 h
  have h4 := v_column_4 h
  have h5 := v_column_5 h
  have h6 := v_column_6 h
  have h7 := v_column_7 h
  simp only [jet0, jet1, jet2, moment, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Fin.val_last] at *
  norm_num only [Fin.succ, Fin.ofNat, Fin.instOfNat, Nat.choose_zero_right, Nat.choose_self, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial] at *
  linear_combination (norm := grobner) b 0 * h0 + b 1 * h1 + b 2 * h2 + b 3 * h3 + b 4 * h4 + b 5 * h5 + b 6 * h6 + b 7 * h7

private def dD (h : Fin 8 → ℤ) : ℤ := (∑ i, h i ^ 5) + peval dDrem h

private def d0 (h : Fin 8 → ℤ) : ℤ := peval d0P h - peval d0N h

private def d1 (h : Fin 8 → ℤ) : ℤ := peval d1P h - peval d1N h

private def d2 (h : Fin 8 → ℤ) : ℤ := peval d2P h - peval d2N h

private def d3 (h : Fin 8 → ℤ) : ℤ := peval d3P h - peval d3N h

private def d4 (h : Fin 8 → ℤ) : ℤ := peval d4P h - peval d4N h

private def d5 (h : Fin 8 → ℤ) : ℤ := peval d5P h - peval d5N h

private def d6 (h : Fin 8 → ℤ) : ℤ := peval d6P h - peval d6N h

private def d7 (h : Fin 8 → ℤ) : ℤ := peval d7P h - peval d7N h

private theorem dD_pos (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) (hn : h ≠ 0) :
    0 < dD h := by
  have hp : ∃ i, 0 < h i := by
    by_contra hp
    push_neg at hp
    apply hn
    funext i
    exact le_antisymm (hp i) (hh i)
  obtain ⟨i, hi⟩ := hp
  have hs : 0 < ∑ j : Fin 8, h j ^ 5 :=
    Finset.sum_pos' (fun j _ => pow_nonneg (hh j) _) ⟨i, Finset.mem_univ i, pow_pos hi _⟩
  exact lt_of_lt_of_le hs (le_add_of_nonneg_right (peval_nonneg dDrem h hh))

set_option profiler true in
private theorem d_column_0 (h : Fin 8 → ℤ) :
    dD h * 0 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (0 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (0 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (0 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (0 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (0 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_1 (h : Fin 8 → ℤ) :
    dD h * 1 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (1 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (1 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (1 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (1 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (1 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_2 (h : Fin 8 → ℤ) :
    dD h * 2 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (2 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (2 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (2 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (2 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (2 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_3 (h : Fin 8 → ℤ) :
    dD h * 3 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (3 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (3 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (3 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (3 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (3 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_4 (h : Fin 8 → ℤ) :
    dD h * 4 = d0 h * 1 + d1 h * 1 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (4 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (4 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (4 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (4 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (4 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed1 : d1 h = ad1, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad1 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_5 (h : Fin 8 → ℤ) :
    dD h * 5 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (5 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (5 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (5 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (5 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (5 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_6 (h : Fin 8 → ℤ) :
    dD h * 6 = d0 h * 1 + d1 h * 0 + d2 h * 1 + d3 h * (∑ l : Fin 8, h l * q (6 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (6 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (6 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (6 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (6 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed2 : d2 h = ad2, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad2 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem d_column_7 (h : Fin 8 → ℤ) :
    dD h * 7 = d0 h * 1 + d1 h * 0 + d2 h * 0 + d3 h * (∑ l : Fin 8, h l * q (7 + l.val + 0)) + d4 h * (∑ l : Fin 8, h l * q (7 + l.val + 1)) + d5 h * (∑ l : Fin 8, h l * q (7 + l.val + 2)) + d6 h * (∑ l : Fin 8, h l * q (7 + l.val + 3)) + d7 h * (∑ l : Fin 8, h l * q (7 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hedD : dD h = adD, hed0 : d0 h = ad0, hed3 : d3 h = ad3, hed4 : d4 h = ad4, hed5 : d5 h = ad5, hed6 : d6 h = ad6, hed7 : d7 h = ad7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst adD ad0 ad3 ad4 ad5 ad6 ad7
  simp only [dD, d0, d1, d2, d3, d4, d5, d6, d7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, d0P, d0N, d1P, d1N, d2P, d2N, d3P, d3N, d4P, d4N, d5P, d5N, d6P, d6N, d7P, d7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

private theorem d_readout (h b : Fin 8 → ℤ) :
    dD h * (jet1 b) = d0 h * (jet0 b) + d1 h * (b 4) + d2 h * (b 6) + d3 h * moment h b 0 + d4 h * moment h b 1 + d5 h * moment h b 2 + d6 h * moment h b 3 + d7 h * moment h b 4 := by
  have h0 := d_column_0 h
  have h1 := d_column_1 h
  have h2 := d_column_2 h
  have h3 := d_column_3 h
  have h4 := d_column_4 h
  have h5 := d_column_5 h
  have h6 := d_column_6 h
  have h7 := d_column_7 h
  simp only [jet0, jet1, jet2, moment, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Fin.val_last] at *
  norm_num only [Fin.succ, Fin.ofNat, Fin.instOfNat, Nat.choose_zero_right, Nat.choose_self, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial] at *
  linear_combination (norm := grobner) b 0 * h0 + b 1 * h1 + b 2 * h2 + b 3 * h3 + b 4 * h4 + b 5 * h5 + b 6 * h6 + b 7 * h7

private def zD (h : Fin 8 → ℤ) : ℤ := (∑ i, h i ^ 5) + peval zDrem h

private def z0 (h : Fin 8 → ℤ) : ℤ := peval z0P h - peval z0N h

private def z1 (h : Fin 8 → ℤ) : ℤ := peval z1P h - peval z1N h

private def z2 (h : Fin 8 → ℤ) : ℤ := peval z2P h - peval z2N h

private def z3 (h : Fin 8 → ℤ) : ℤ := peval z3P h - peval z3N h

private def z4 (h : Fin 8 → ℤ) : ℤ := peval z4P h - peval z4N h

private def z5 (h : Fin 8 → ℤ) : ℤ := peval z5P h - peval z5N h

private def z6 (h : Fin 8 → ℤ) : ℤ := peval z6P h - peval z6N h

private def z7 (h : Fin 8 → ℤ) : ℤ := peval z7P h - peval z7N h

private theorem zD_pos (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) (hn : h ≠ 0) :
    0 < zD h := by
  have hp : ∃ i, 0 < h i := by
    by_contra hp
    push_neg at hp
    apply hn
    funext i
    exact le_antisymm (hp i) (hh i)
  obtain ⟨i, hi⟩ := hp
  have hs : 0 < ∑ j : Fin 8, h j ^ 5 :=
    Finset.sum_pos' (fun j _ => pow_nonneg (hh j) _) ⟨i, Finset.mem_univ i, pow_pos hi _⟩
  exact lt_of_lt_of_le hs (le_add_of_nonneg_right (peval_nonneg zDrem h hh))

set_option profiler true in
private theorem z_column_0 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 0 + z1 h * 1 + z2 h * 0 + z3 h * (∑ l : Fin 8, h l * q (0 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (0 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (0 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (0 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (0 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez1 : z1 h = az1, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az1 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_1 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 1 + z1 h * 1 + z2 h * 0 + z3 h * (∑ l : Fin 8, h l * q (1 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (1 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (1 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (1 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (1 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_2 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 2 + z1 h * 1 + z2 h * 1 + z3 h * (∑ l : Fin 8, h l * q (2 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (2 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (2 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (2 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (2 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_3 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 3 + z1 h * 1 + z2 h * 3 + z3 h * (∑ l : Fin 8, h l * q (3 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (3 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (3 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (3 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (3 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_4 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 4 + z1 h * 1 + z2 h * 6 + z3 h * (∑ l : Fin 8, h l * q (4 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (4 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (4 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (4 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (4 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_5 (h : Fin 8 → ℤ) :
    zD h * 1 = z0 h * 5 + z1 h * 1 + z2 h * 10 + z3 h * (∑ l : Fin 8, h l * q (5 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (5 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (5 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (5 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (5 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hezD : zD h = azD, hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst azD az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_6 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 6 + z1 h * 1 + z2 h * 15 + z3 h * (∑ l : Fin 8, h l * q (6 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (6 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (6 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (6 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (6 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

set_option profiler true in
private theorem z_column_7 (h : Fin 8 → ℤ) :
    zD h * 0 = z0 h * 7 + z1 h * 1 + z2 h * 21 + z3 h * (∑ l : Fin 8, h l * q (7 + l.val + 0)) + z4 h * (∑ l : Fin 8, h l * q (7 + l.val + 1)) + z5 h * (∑ l : Fin 8, h l * q (7 + l.val + 2)) + z6 h * (∑ l : Fin 8, h l * q (7 + l.val + 3)) + z7 h * (∑ l : Fin 8, h l * q (7 + l.val + 4)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  generalize hez0 : z0 h = az0, hez1 : z1 h = az1, hez2 : z2 h = az2, hez3 : z3 h = az3, hez4 : z4 h = az4, hez5 : z5 h = az5, hez6 : z6 h = az6, hez7 : z7 h = az7
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  subst az0 az1 az2 az3 az4 az5 az6 az7
  simp only [zD, z0, z1, z2, z3, z4, z5, z6, z7, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, zDrem, z0P, z0N, z1P, z1N, z2P, z2N, z3P, z3N, z4P, z4N, z5P, z5N, z6P, z6N, z7P, z7N, peval_const, peval_var, peval_add, peval_mul]
  grobner

private theorem z_readout (h b : Fin 8 → ℤ) :
    zD h * (b 5) = z0 h * (jet1 b) + z1 h * (jet0 b) + z2 h * (jet2 b) + z3 h * moment h b 0 + z4 h * moment h b 1 + z5 h * moment h b 2 + z6 h * moment h b 3 + z7 h * moment h b 4 := by
  have h0 := z_column_0 h
  have h1 := z_column_1 h
  have h2 := z_column_2 h
  have h3 := z_column_3 h
  have h4 := z_column_4 h
  have h5 := z_column_5 h
  have h6 := z_column_6 h
  have h7 := z_column_7 h
  simp only [jet0, jet1, jet2, moment, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Fin.val_last] at *
  norm_num only [Fin.succ, Fin.ofNat, Fin.instOfNat, Nat.choose_zero_right, Nat.choose_self, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial] at *
  linear_combination (norm := grobner) b 0 * h0 + b 1 * h1 + b 2 * h2 + b 3 * h3 + b 4 * h4 + b 5 * h5 + b 6 * h6 + b 7 * h7

private theorem v0_sign (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ v0 h := by
  have hp := peval_nonneg v0P h hh
  change 0 ≤ peval v0P h - peval (.c 0) h
  rw [peval_zero]
  simpa only [sub_zero] using hp

private theorem v1_sign (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) : v1 h ≤ 0 := by
  have hp := peval_nonneg v1N h hh
  change peval (.c 0) h - peval v1N h ≤ 0
  rw [peval_zero]
  linarith

private theorem v2_sign (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ v2 h := by
  have hp := peval_nonneg v2P h hh
  change 0 ≤ peval v2P h - peval (.c 0) h
  rw [peval_zero]
  simpa only [sub_zero] using hp

private theorem d1_sign (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) : 0 ≤ d1 h := by
  have hp := peval_nonneg d1P h hh
  change 0 ≤ peval d1P h - peval (.c 0) h
  rw [peval_zero]
  simpa only [sub_zero] using hp

private theorem d2_sign (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) : d2 h ≤ 0 := by
  have hp := peval_nonneg d2N h hh
  change peval (.c 0) h - peval d2N h ≤ 0
  rw [peval_zero]
  linarith

private theorem second_jet_ratio (h : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) :
    36736 * zD h ≤ 143 * z2 h := by
  have hp := peval_nonneg ratioData h hh
  have hid : 143 * z2 h - 36736 * zD h = peval ratioData h := by
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
    simp only [z2, zD, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
    dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, z2P, z2N, zDrem, ratioData, peval_const, peval_var, peval_add, peval_mul]
    grobner
  linarith

private def vEnv (h u : Fin 8 → ℤ) : Fin 22 → ℤ :=
  ![h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, 255 - u 3, 255 - u 5, 255 - u 7, h 3 - u 3, h 5 - u 5, h 7 - u 7, 510 - h 0, 510 - h 1, 510 - h 2, 510 - h 3, 510 - h 4, 510 - h 5, 510 - h 6, 510 - h 7]

private theorem v_allocation (h u : Fin 8 → ℤ) :
    25952256 * vD h - 26214400 * (v0 h * u 3 + -v1 h * u 5 + v2 h * u 7) =
      peval vSlack (vEnv h u) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [vD, v0, v1, v2, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, vDrem, vSlack, vEnv, v0P, v0N, v1P, v1N, v2P, v2N, peval_const, peval_var, peval_add, peval_mul, Matrix.cons_val_zero, Matrix.cons_val_succ]
  grobner

private theorem v_bound (h u : Fin 8 → ℤ)
    (hh : ∀ i, 0 ≤ h i) (hu : ∀ i, u i ≤ 255)
    (hc : ∀ i, u i ≤ h i) (ht : ∀ i, h i ≤ 510) :
    100 * (v0 h * u 3 + -v1 h * u 5 + v2 h * u 7) ≤ 99 * vD h := by
  have he : ∀ i, 0 ≤ vEnv h u i := by
    intro i
    fin_cases i <;> simp only [vEnv, Matrix.cons_val_zero, Matrix.cons_val_succ]
    all_goals first
    | exact hh _
    | exact sub_nonneg.mpr (hu _)
    | exact sub_nonneg.mpr (hc _)
    | exact sub_nonneg.mpr (ht _)
  have hp := peval_nonneg vSlack (vEnv h u) he
  have hid := v_allocation h u
  linarith

private def dEnv (h u : Fin 8 → ℤ) : Fin 20 → ℤ :=
  ![h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, 255 - u 4, 255 - u 6, h 4 - u 4, h 6 - u 6, 510 - h 0, 510 - h 1, 510 - h 2, 510 - h 3, 510 - h 4, 510 - h 5, 510 - h 6, 510 - h 7]

private theorem d_allocation (h u : Fin 8 → ℤ) :
    101888 * dD h - 51200 * (d1 h * u 4 + -d2 h * u 6) =
      peval dSlack (dEnv h u) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [dD, d1, d2, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.val_last]
  dsimp only [Fin.succ, Fin.ofNat, Fin.instOfNat, dDrem, dSlack, dEnv, d1P, d1N, d2P, d2N, peval_const, peval_var, peval_add, peval_mul, Matrix.cons_val_zero, Matrix.cons_val_succ]
  grobner

private theorem d_bound (h u : Fin 8 → ℤ)
    (hh : ∀ i, 0 ≤ h i) (hu : ∀ i, u i ≤ 255)
    (hc : ∀ i, u i ≤ h i) (ht : ∀ i, h i ≤ 510) :
    100 * (d1 h * u 4 + -d2 h * u 6) ≤ 199 * dD h := by
  have he : ∀ i, 0 ≤ dEnv h u i := by
    intro i
    fin_cases i <;> simp only [dEnv, Matrix.cons_val_zero, Matrix.cons_val_succ]
    all_goals first
    | exact hh _
    | exact sub_nonneg.mpr (hu _)
    | exact sub_nonneg.mpr (hc _)
    | exact sub_nonneg.mpr (ht _)
  have hp := peval_nonneg dSlack (dEnv h u) he
  have hid := d_allocation h u
  linarith

private theorem first_jet (h b : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i)
    (hn : h ≠ 0) (hc : ∀ i, |b i| ≤ h i) (ht : ∀ i, h i ≤ 510)
    (hb : ∀ i, |b i| ≤ 255) (hm : ∀ r, moment h b r = 0) :
    jet0 b = 0 := by
  have hd := vD_pos h hh hn
  have hread := v_readout h b
  simp only [hm, mul_zero, add_zero] at hread
  have hbound := v_bound h (fun i => |b i|) hh hb hc ht
  have hs0 := v0_sign h hh
  have hs1 := v1_sign h hh
  have hs2 := v2_sign h hh
  have habs : |v0 h * b 3 + v1 h * b 5 + v2 h * b 7| ≤
      v0 h * |b 3| + -v1 h * |b 5| + v2 h * |b 7| := by
    calc
      _ ≤ |v0 h * b 3 + v1 h * b 5| + |v2 h * b 7| := abs_add _ _
      _ ≤ (|v0 h * b 3| + |v1 h * b 5|) + |v2 h * b 7| :=
        add_le_add_right (abs_add _ _) _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0,
        abs_of_nonpos hs1, abs_of_nonneg hs2]
  rw [← hread, abs_mul, abs_of_pos hd] at habs
  have hj : |jet0 b| < 1 := by nlinarith
  exact Int.abs_lt_one_iff.mp hj

private theorem derivative_jet (h b : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i)
    (hn : h ≠ 0) (hc : ∀ i, |b i| ≤ h i) (ht : ∀ i, h i ≤ 510)
    (hb : ∀ i, |b i| ≤ 255) (hm : ∀ r, moment h b r = 0)
    (h0 : jet0 b = 0) : |jet1 b| ≤ 1 := by
  have hd := dD_pos h hh hn
  have hread := d_readout h b
  simp only [hm, h0, mul_zero, zero_add, add_zero] at hread
  have hbound := d_bound h (fun i => |b i|) hh hb hc ht
  have hs1 := d1_sign h hh
  have hs2 := d2_sign h hh
  have habs : |d1 h * b 4 + d2 h * b 6| ≤
      d1 h * |b 4| + -d2 h * |b 6| := by
    calc
      _ ≤ |d1 h * b 4| + |d2 h * b 6| := abs_add _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonpos hs2]
  rw [← hread, abs_mul, abs_of_pos hd] at habs
  have hj : |jet1 b| < 2 := by nlinarith
  omega

private theorem second_jet (h b : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i)
    (hn : h ≠ 0) (hb : |b 5| ≤ 255) (hm : ∀ r, moment h b r = 0)
    (h0 : jet0 b = 0) (h1 : jet1 b = 0) : jet2 b = 0 := by
  have hd := zD_pos h hh hn
  have hr := second_jet_ratio h hh
  have ht : 0 < z2 h := by nlinarith
  have hread := z_readout h b
  simp only [hm, h0, h1, mul_zero, zero_add, add_zero] at hread
  have habs := congrArg abs hread
  rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos ht] at habs
  have hj : |jet2 b| < 1 := by nlinarith
  exact Int.abs_lt_one_iff.mp hj

private def gram (l : Fin 8) (c : Fin 5 → ℤ) : ℤ :=
  ∑ r, ∑ j, c r * c j * (q (r.val + j.val + l.val) -
    3 * q (r.val + j.val + l.val + 1) + 3 * q (r.val + j.val + l.val + 2) -
    q (r.val + j.val + l.val + 3))

private def gden : Fin 8 → ℤ :=
  ![105, 1155, 15, 5, 35, 45045, 5005, 85085]

private def gweight : Fin 8 → Fin 5 → ℤ :=
  ![![5505024, 983040, 917504, 4325376, 5963776],
    ![1892352, 2162688, 1441792, 2293760, 15654912],
    ![20480, 16384, 49152, 28672, 57344],
    ![1024, 32768, 35840, 114688, 6144],
    ![3584, 25088, 100352, 6144, 15360],
    ![128128, 3261440, 27648, 709632, 7701408],
    ![5824, 2816, 9984, 123420, 358644],
    ![9520, 4352, 66759, 220704, 2719717]]

private def grows : Fin 8 → Fin 5 → Fin 5 → ℤ :=
  ![![![640, 80, 24, 10, 5], ![0, 224, 112, 60, 35], ![0, 0, 48, 45, 35], ![0, 0, 0, 5, 7], ![0, 0, 0, 0, 1]],
    ![![1280, 384, 160, 80, 45], ![0, 224, 160, 105, 70], ![0, 0, 60, 70, 63], ![0, 0, 0, 11, 18], ![0, 0, 0, 0, 1]],
    ![![768, 320, 160, 90, 55], ![0, 160, 140, 105, 77], ![0, 0, 20, 27, 27], ![0, 0, 0, 6, 11], ![0, 0, 0, 0, 1]],
    ![![1280, 640, 360, 220, 143], ![0, 40, 40, 33, 26], ![0, 0, 8, 12, 13], ![0, 0, 0, 1, 2], ![0, 0, 0, 0, 1]],
    ![![1280, 720, 440, 286, 195], ![0, 80, 88, 78, 65], ![0, 0, 8, 13, 15], ![0, 0, 0, 7, 15], ![0, 0, 0, 0, 1]],
    ![![5760, 3520, 2288, 1560, 1105], ![0, 176, 208, 195, 170], ![0, 0, 364, 630, 765], ![0, 0, 0, 15, 34], ![0, 0, 0, 0, 1]],
    ![![7040, 4576, 3120, 2210, 1615], ![0, 1456, 1820, 1785, 1615], ![0, 0, 140, 255, 323], ![0, 0, 0, 8, 19], ![0, 0, 0, 0, 1]],
    ![![18304, 12480, 8840, 6460, 4845], ![0, 3640, 4760, 4845, 4522], ![0, 0, 160, 304, 399], ![0, 0, 0, 17, 42], ![0, 0, 0, 0, 1]]]

private def gterm (l : Fin 8) (i : Fin 5) (c : Fin 5 → ℤ) : ℤ :=
  ∑ j, grows l i j * c j

private theorem gden_pos (l : Fin 8) : 0 < gden l := by
  fin_cases l <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, gden]

private theorem gweight_pos (l : Fin 8) (i : Fin 5) : 0 < gweight l i := by
  fin_cases l <;> fin_cases i <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, gweight]

private theorem gram_sos (l : Fin 8) (c : Fin 5 → ℤ) :
    gden l * gram l c = ∑ i, gweight l i * (gterm l i c) ^ 2 := by
  fin_cases l <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, gden, gram, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, gterm, grows, gweight, Fin.sum_univ_succ] <;> grobner

private theorem gram_nonneg (l : Fin 8) (c : Fin 5 → ℤ) : 0 ≤ gram l c := by
  have hi := gram_sos l c
  have hs : 0 ≤ ∑ i : Fin 5, gweight l i * (gterm l i c) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (gweight_pos l i).le (sq_nonneg _))
  have hd := gden_pos l
  nlinarith

private theorem gram_kernel (l : Fin 8) (c : Fin 5 → ℤ)
    (hz : gram l c = 0) : c = 0 := by
  have hi := gram_sos l c
  rw [hz, mul_zero] at hi
  have hs (i : Fin 5) : gterm l i c = 0 := by
    have hb := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (gweight_pos l j).le
        (sq_nonneg (gterm l j c))) (Finset.mem_univ i)
    rw [← hi] at hb
    have hw := gweight_pos l i
    have he : gterm l i c ^ 2 = 0 := by nlinarith [sq_nonneg (gterm l i c)]
    exact sq_eq_zero_iff.mp he
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  fin_cases l <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, gterm, grows, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  all_goals
    funext j
    fin_cases j <;> simp only [Pi.zero_apply] <;> linarith

private def quotient (b : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![-b 0, -3 * b 0 - b 1, -6 * b 0 - 3 * b 1 - b 2,
    -10 * b 0 - 6 * b 1 - 3 * b 2 - b 3,
    -15 * b 0 - 10 * b 1 - 6 * b 2 - 3 * b 3 - b 4]

private def lifted (c : Fin 5 → ℤ) : Fin 8 → ℤ :=
  ![-c 0, 3 * c 0 - c 1, -3 * c 0 + 3 * c 1 - c 2,
    c 0 - 3 * c 1 + 3 * c 2 - c 3, c 1 - 3 * c 2 + 3 * c 3 - c 4,
    c 2 - 3 * c 3 + 3 * c 4, c 3 - 3 * c 4, c 4]

private theorem reconstruct (b : Fin 8 → ℤ) (h0 : jet0 b = 0)
    (h1 : jet1 b = 0) (h2 : jet2 b = 0) : b = lifted (quotient b) := by
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, jet0, jet1, jet2, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ] at h0 h1 h2
  funext j
  fin_cases j <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, lifted, quotient] <;> omega

private theorem gram_moment (h : Fin 8 → ℤ) (c : Fin 5 → ℤ) :
    (∑ l, h l * gram l c) = -(∑ r : Fin 5, c r * moment h (lifted c) r) := by
  norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, gram, moment, lifted, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial, Fin.sum_univ_succ]
  grobner

private theorem kernel (h b : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) (hn : h ≠ 0)
    (hm : ∀ r, moment h b r = 0) (h0 : jet0 b = 0)
    (h1 : jet1 b = 0) (h2 : jet2 b = 0) : b = 0 := by
  let c := quotient b
  have hb : b = lifted c := reconstruct b h0 h1 h2
  have hi := gram_moment h c
  have hm' : ∀ r, moment h (lifted c) r = 0 := by simpa [← hb] using hm
  simp only [hm', mul_zero, Finset.sum_const_zero, neg_zero] at hi
  have hp : ∃ i, 0 < h i := by
    by_contra hp
    push_neg at hp
    apply hn
    funext i
    exact le_antisymm (hp i) (hh i)
  obtain ⟨i, hpos⟩ := hp
  have hg : ∀ l, 0 ≤ h l * gram l c := fun l => mul_nonneg (hh l) (gram_nonneg l c)
  have hs := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => hg l) (Finset.mem_univ i)
  rw [hi] at hs
  have hz : gram i c = 0 := by nlinarith [gram_nonneg i c]
  have hc : c = 0 := gram_kernel i c hz
  rw [hb, hc]
  funext j
  fin_cases j <;> simp [lifted]

private theorem no_double_jet (h b : Fin 8 → ℤ) (hh : ∀ i, 0 ≤ h i) (hn : h ≠ 0)
    (hb : |b 5| ≤ 255) (hm : ∀ r, moment h b r = 0)
    (h0 : jet0 b = 0) (h1 : jet1 b = 0) : b = 0 :=
  kernel h b hh hn hm h0 h1 (second_jet h b hh hn hb hm h0 h1)

/-- The five original arcsine square moments, with all ordered coefficient pairs. -/
def squareMoment (x : Fin 8 → ℤ) (r : Fin 5) : ℚ :=
  ∑ i, ∑ j, (x i : ℚ) * (x j : ℚ) *
    ((Nat.choose (2 * (i.val + j.val + r.val)) (i.val + j.val + r.val) : ℚ) /
      4 ^ (i.val + j.val + r.val))

private def scaledSquare (x : Fin 8 → ℤ) (r : Fin 5) : ℤ :=
  ∑ i, ∑ j, x i * x j * q (i.val + j.val + r.val)

private theorem q_normalization (n : ℕ) (hn : n ≤ 18) :
    (q n : ℚ) = 68719476736 * ((Nat.choose (2 * n) n : ℚ) / 4 ^ n) := by
  interval_cases n <;> norm_num [Fin.succ, Fin.ofNat, Fin.instOfNat, q, Nat.choose_eq_zero_of_lt, Nat.choose_eq_factorial_div_factorial]

private theorem scaled_square (x : Fin 8 → ℤ) (r : Fin 5) :
    (scaledSquare x r : ℚ) = 68719476736 * squareMoment x r := by
  simp only [scaledSquare, squareMoment, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [q_normalization _ (by omega)]
  ring

private theorem square_difference (x y : Fin 8 → ℤ) (r : Fin 5) :
    moment (fun i => x i + y i) (fun i => y i - x i) r =
      scaledSquare y r - scaledSquare x r := by
  have hs : (∑ i : Fin 8, ∑ j : Fin 8, y i * x j * q (i.val + j.val + r.val)) =
      ∑ i : Fin 8, ∑ j : Fin 8, x i * y j * q (i.val + j.val + r.val) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm j.val i.val]
    ring
  simp only [moment, scaledSquare, Finset.mul_sum, add_mul, sub_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at *
  linarith

private def Box (x : Fin 8 → ℤ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 255

private theorem source_data (x y : Fin 8 → ℤ) (hx : Box x) (hy : Box y)
    (he : ∀ r, squareMoment x r = squareMoment y r) :
    (∀ i, 0 ≤ x i + y i) ∧ (∀ i, x i + y i ≤ 510) ∧
    (∀ i, |y i - x i| ≤ 255) ∧ (∀ i, |y i - x i| ≤ x i + y i) ∧
    (∀ r, moment (fun i => x i + y i) (fun i => y i - x i) r = 0) := by
  refine ⟨fun i => by have := hx i; have := hy i; omega,
    fun i => by have := hx i; have := hy i; omega,
    fun i => by have := hx i; have := hy i; rw [abs_le]; omega,
    fun i => by have := hx i; have := hy i; rw [abs_le]; omega, ?_⟩
  intro r
  rw [square_difference]
  have h1 := scaled_square x r
  have h2 := scaled_square y r
  have hz : (scaledSquare y r : ℚ) = (scaledSquare x r : ℚ) := by rw [h1, h2, he r]
  exact sub_eq_zero.mpr (Int.cast_injective hz)

private theorem source_nonzero (x y : Fin 8 → ℤ) (hx : Box x) (hy : Box y)
    (hne : x ≠ y) : (fun i => x i + y i) ≠ 0 := by
  intro hz
  apply hne
  funext i
  have hi := congrFun hz i
  have := hx i
  have := hy i
  simp only [Pi.zero_apply] at hi
  omega

private theorem pair_jets (x y : Fin 8 → ℤ) (hx : Box x) (hy : Box y)
    (hne : x ≠ y) (he : ∀ r, squareMoment x r = squareMoment y r) :
    jet0 (fun i => y i - x i) = 0 ∧ |jet1 (fun i => y i - x i)| ≤ 1 := by
  obtain ⟨hh, ht, hb, hc, hm⟩ := source_data x y hx hy he
  have hn := source_nonzero x y hx hy hne
  have h0 := first_jet _ _ hh hn hc ht hb hm
  exact ⟨h0, derivative_jet _ _ hh hn hc ht hb hm h0⟩

private theorem equal_derivative (x y : Fin 8 → ℤ) (hx : Box x) (hy : Box y)
    (he : ∀ r, squareMoment x r = squareMoment y r)
    (h0 : jet0 (fun i => y i - x i) = 0)
    (h1 : jet1 (fun i => y i - x i) = 0) : x = y := by
  by_contra hne
  obtain ⟨hh, ht, hb, hc, hm⟩ := source_data x y hx hy he
  have hn := source_nonzero x y hx hy hne
  have hz := no_double_jet _ _ hh hn (hb 5) hm h0 h1
  apply hne
  funext i
  have hi := congrFun hz i
  simp only [Pi.zero_apply] at hi
  omega

/-- Three pairwise distinct original digit sources with all five square moments equal. -/
def triple_claim : Prop :=
  ∃ x y z : Fin 8 → ℤ, Box x ∧ Box y ∧ Box z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    (∀ r, squareMoment x r = squareMoment y r) ∧
    (∀ r, squareMoment y r = squareMoment z r)

/-- Every common five-square-moment fiber in the original cap255 box has at most two sources. -/
theorem result : ¬ triple_claim := by
  rintro ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hexy, heyz⟩
  have hexz : ∀ r, squareMoment x r = squareMoment z r := fun r => (hexy r).trans (heyz r)
  obtain ⟨hvxy, hdxy⟩ := pair_jets x y hx hy hxy hexy
  obtain ⟨hvyz, hdyz⟩ := pair_jets y z hy hz hyz heyz
  obtain ⟨hvxz, hdxz⟩ := pair_jets x z hx hz hxz hexz
  have hdiff (a b : Fin 8 → ℤ) : jet1 (fun i => b i - a i) = jet1 b - jet1 a := by
    simp [jet1, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff] at hdxy hdyz hdxz
  have hp : jet1 x = jet1 y ∨ jet1 y = jet1 z ∨ jet1 x = jet1 z := by
    rw [abs_le] at hdxy hdyz hdxz
    omega
  rcases hp with hp | hp | hp
  · exact hxy (equal_derivative x y hx hy hexy hvxy (by rw [hdiff, hp, sub_self]))
  · exact hyz (equal_derivative y z hy hz heyz hvyz (by rw [hdiff, hp, sub_self]))
  · exact hxz (equal_derivative x z hx hz hexz hvxz (by rw [hdiff, hp, sub_self]))

#print axioms result

end D5.S3.Weil.Separator.SourceSquareMomentObstruction
