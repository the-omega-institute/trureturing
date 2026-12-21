/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingScan
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Scan for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.EncodedPadding
import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixParser
import D5.S0.Computability.BinaryMachine.StackFrame
import D5.S0.Computability.BinaryMachine.StackCompare

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers set)

abbrev Unary (n : Nat) : Word := List.replicate n true

/-- The scan reserves registers 0–6 for arithmetic and preserves the words in
registers 11 and above. Registers 7–10 hold order, weight, index, and fuel. -/
def scanRegisters (frame : Registers 14)
    (order weight index fuel : Nat) : Registers 14 :=
  fun j => if j.val < 7 then [] else if j.val = 7 then Unary order
    else if j.val = 8 then Unary weight else if j.val = 9 then Unary index
    else if j.val = 10 then Unary fuel else frame j

def arithmeticRegister (j : Fin 7) : Fin 15 :=
  ⟨j.val, by have := j.isLt; omega⟩

private theorem arithmeticRegister_injective :
    Function.Injective (arithmeticRegister) := by
  intro j l h
  exact Fin.ext (congrArg (fun x : Fin 15 => x.val) h)

theorem exec_power_lift (c e n : Nat) (r : Registers 14)
    (h₂ : r 2 = Unary n) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = []) (h₆ : r 6 = []) :
    Exec (StackFrame.lift arithmeticRegister (StackPower.power c e))
      (StackPower.power c e).start r (StackPower.time c e n)
      (true, set r 3 (Unary (c * n^e))) := by
  let i := arithmeticRegister
  let s := StackFrame.pull i r
  have he := StackPower.exec_power c e n s h₂ h₃ h₄ h₅ h₆
  obtain ⟨out, hex, ho, hf⟩ := StackFrame.exec_lift i arithmeticRegister_injective _ he r rfl
  suffices hout : out = set r 3 (Unary (c*n^e)) by simpa only [hout] using hex
  funext j
  by_cases hj : j.val < 7
  · let l : Fin 7 := ⟨j.val, hj⟩
    have hl : i l = j := Fin.ext rfl
    have hiff : l = 3 ↔ j = 3 := by
      rw [← hl, ← show i 3 = 3 from rfl]
      exact arithmeticRegister_injective.eq_iff.symm
    simpa only [StackFrame.pull, StackMachine.set, hl, hiff, s] using congrFun ho l
  · have hne (l : Fin 7) : j ≠ i l := by
      intro h
      exact hj (h ▸ l.isLt)
    have hj₃ : j ≠ 3 := hne 3
    simpa [StackMachine.set, hj₃] using hf j hne

def comparison (left right : Nat) :=
  seq (StackWords.copy (k := 14) 7 2 6) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power left 1)) <|
  seq (StackControl.moveWord 3 0 6) <|
  seq (StackWords.copy (k := 14) 8 2 6) <|
  seq (StackFrame.lift arithmeticRegister (StackPower.power right 2)) <|
  seq (StackControl.moveWord 3 1 6) (StackCompare.check 0 1)

def comparisonEncoding (left right : Nat) :=
  StackWords.copyMapEncoding.sum <|
  (StackPower.encoding left 1).sum <|
  StackControl.moveEncoding.sum <|
  StackWords.copyMapEncoding.sum <|
  (StackPower.encoding right 2).sum <|
  StackControl.moveEncoding.sum (Encoding.fin 3)

def comparisonBound (left right n : Nat) : Nat :=
  StackPower.time left 1 n + StackPower.time right 2 n +
    6 * (left*n) + 4 * (right*n^2) + 11*n + 27

theorem comparisonBound_polynomial (left right : Nat) :
    PolynomialBound (comparisonBound left right) := by
  unfold comparisonBound
  repeat first
    | exact StackPower.polynomialBound_time _ _
    | apply PolynomialBound.add
    | apply PolynomialBound.mul
    | apply PolynomialBound.pow
    | exact PolynomialBound.identity
    | apply PolynomialBound.constant

private theorem power_time_mono (c e : Nat) {m n : Nat} (h : m ≤ n) :
    StackPower.time c e m ≤ StackPower.time c e n := by
  induction e with
  | zero => rfl
  | succ e ih =>
    exact Nat.add_le_add_right (Nat.add_le_add ih
      (Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h e)) (by omega))) 8

private theorem compare_length_le {k : Nat} (left right : Fin (k+1))
    {q r t b out} (h : Exec (StackCompare.check left right) q r t (b, out))
    (j : Fin (k+1)) : (out j).length ≤ (r j).length := by
  generalize hr : (b, out) = result at h
  induction h with
  | @halt q r result hs =>
    fin_cases q <;> simp [StackProgram.step, StackCompare.check] at hs
    all_goals rw [← hr] at hs; cases hs; exact le_rfl
  | @next q r q' r' t result hs he ih =>
    apply (ih hr).trans
    fin_cases q <;> simp [StackProgram.step, StackCompare.check] at hs
    · rw [← hs.2]
      by_cases h : j = left <;> simp [h, StackMachine.set, List.length_tail]
    · rw [← hs.2]
      by_cases h : j = right <;> simp [h, StackMachine.set, List.length_tail]

private theorem exec_comparison (left right order weight index fuel n : Nat)
    (frame : Registers 14) (hn : order ≤ n) (hw : weight ≤ n) :
    ∃ t out, t ≤ comparisonBound left right n ∧
      Exec (comparison left right) (comparison left right).start
        (scanRegisters frame order weight index fuel) t (decide (left*order ≤ right*weight^2), out) ∧
      (∀ j, j.val ≥ 3 → out j = scanRegisters frame order weight index fuel j) ∧
      (out 0).length ≤ left*order ∧ (out 1).length ≤ right*weight^2 ∧ out 2 = Unary weight := by
  let r := scanRegisters frame order weight index fuel
  let s := set r 2 (Unary order)
  let u := set s 3 (Unary (left*order))
  let v := set s 0 (Unary (left*order))
  let w := set v 2 (Unary weight)
  let x := set w 3 (Unary (right*weight^2))
  let y := set w 1 (Unary (right*weight^2))
  have h₁ : Exec (StackWords.copy (k := 14) 7 2 6) (.inl false) r (5*order + 6) (true, s) := by
    simpa [r, scanRegisters, s] using
      StackWords.exec_copy (k := 14) 7 2 6 (by decide) (by decide) (by decide) r rfl
  have h₂ : Exec (StackFrame.lift arithmeticRegister (StackPower.power left 1))
      (StackPower.power left 1).start s (StackPower.time left 1 order) (true, u) := by
    simpa only [pow_one] using exec_power_lift left 1 order s rfl rfl rfl rfl rfl
  have h₃ : Exec (StackControl.moveWord 3 0 6) (StackControl.moveWord (k := 14) 3 0 6).start u
      (4*(left*order) + 6) (true, v) := by
    have hu₀ : u 0 = [] := rfl
    have hu₃ : u 3 = Unary (left*order) := rfl
    have h := StackControl.exec_moveWord (k := 14) 3 0 6 (by decide) (by decide) (by decide) u rfl
    rw [hu₀, hu₃] at h
    have ho : set (set u 3 []) 0 (Unary (left*order)) = v := by
      funext j
      fin_cases j <;> rfl
    rw [ho] at h
    simpa using h
  have h₄ : Exec (StackWords.copy (k := 14) 8 2 6) (.inl false) v (order + 5*weight + 6) (true, w) := by
    have hv₂ : v 2 = Unary order := rfl
    have hv₈ : v 8 = Unary weight := rfl
    simpa [hv₂, hv₈, w] using
      StackWords.exec_copy (k := 14) 8 2 6 (by decide) (by decide) (by decide) v rfl
  have h₅ := exec_power_lift right 2 weight w rfl rfl rfl rfl rfl
  change Exec _ _ _ _ (true, x) at h₅
  have h₆ : Exec (StackControl.moveWord 3 1 6) (StackControl.moveWord (k := 14) 3 1 6).start x
      (4*(right*weight^2) + 6) (true, y) := by
    have hx₁ : x 1 = [] := rfl
    have hx₃ : x 3 = Unary (right*weight^2) := rfl
    have h := StackControl.exec_moveWord (k := 14) 3 1 6 (by decide) (by decide) (by decide) x rfl
    rw [hx₁, hx₃] at h
    have ho : set (set x 3 []) 1 (Unary (right*weight^2)) = y := by
      funext j
      fin_cases j <;> rfl
    rw [ho] at h
    simpa using h
  obtain ⟨t, out, ht, he, hf⟩ := StackCompare.exec_check 0 1 (by decide) y
  have hy₀ : y 0 = Unary (left*order) := rfl
  have hy₁ : y 1 = Unary (right*weight^2) := rfl
  simp only [hy₀, hy₁, List.length_replicate] at ht he
  have hrun := exec_seq _ _ h₁ (exec_seq _ _ h₂ (exec_seq _ _ h₃
    (exec_seq _ _ h₄ (exec_seq _ _ h₅ (exec_seq _ _ h₆ he)))))
  refine ⟨_, out, ?_, hrun, ?_, ?_, ?_, (hf 2 (by decide) (by decide)).trans rfl⟩
  · have hl := power_time_mono left 1 hn
    have hr := power_time_mono right 2 hw
    have hp := Nat.mul_le_mul_left left hn
    have hq := Nat.mul_le_mul_left right (Nat.pow_le_pow_left hw 2)
    unfold comparisonBound
    omega
  · intro j hj
    have hj₀ : j ≠ 0 := by intro h; rw [h] at hj; exact (by decide : ¬ (0 : Fin 15).val ≥ 3) hj
    have hj₁ : j ≠ 1 := by intro h; rw [h] at hj; exact (by decide : ¬ (1 : Fin 15).val ≥ 3) hj
    have hj₂ : j ≠ 2 := by intro h; rw [h] at hj; exact (by decide : ¬ (2 : Fin 15).val ≥ 3) hj
    rw [hf j hj₀ hj₁]
    simp [y, w, v, s, r, hj₀, hj₁, hj₂]
  · simpa only [hy₀, List.length_replicate] using compare_length_le 0 1 he 0
  · simpa only [hy₁, List.length_replicate] using compare_length_le 0 1 he 1

private def clearArithmetic :=
  seq (StackWords.clear (k := 14) 0) (seq (StackWords.clear 1) (StackWords.clear 2))

private def clearArithmeticEncoding := Encoding.bool.sum (Encoding.bool.sum Encoding.bool)

private theorem exec_clearArithmetic (r : Registers 14) :
    Exec clearArithmetic clearArithmetic.start r
      ((r 0).length + (r 1).length + (r 2).length + 6)
      (true, fun j => if j.val < 3 then [] else r j) := by
  let s := set r 0 []
  let u := set s 1 []
  have h := exec_seq _ _ (StackWords.exec_clear 0 r)
    (exec_seq _ _ (StackWords.exec_clear 1 s) (StackWords.exec_clear 2 u))
  have heq : set u 2 [] = fun j => if j.val < 3 then [] else r j := by
    funext j
    fin_cases j <;> rfl
  rw [heq] at h
  have hs : s 1 = r 1 := rfl
  have hu : u 2 = r 2 := rfl
  rw [hs, hu] at h
  have htime : (r 0).length + 2 + ((r 1).length + 2 + ((r 2).length + 2)) =
      (r 0).length + (r 1).length + (r 2).length + 6 := by omega
  rwa [htime] at h

private def skip : Program 14 Bool := ⟨false, fun _ => .halt true⟩

private def advance (grow : Bool) :=
  seq (if grow then StackWords.increment (k := 14) 7 else skip)
    (seq (StackWords.increment 8) (StackWords.increment 9))

private def advanceEncoding := Encoding.bool.sum (Encoding.bool.sum Encoding.bool)

private theorem exec_advance (grow : Bool) (frame : Registers 14)
    (order weight index fuel : Nat) :
    ∃ t ≤ 6, Exec (advance grow) (advance grow).start
      (scanRegisters frame order weight index fuel) t
      (true, scanRegisters frame (order + grow.toNat) (weight+1) (index+1) fuel) := by
  let r := scanRegisters frame order weight index fuel
  cases grow
  · have h0 : Exec skip false r 1 (true, r) := .halt rfl
    have h := exec_seq _ _ h0 (exec_seq _ _ (StackWords.exec_increment 8 r weight rfl)
      (StackWords.exec_increment 9 (set r 8 (Unary (weight+1))) index rfl))
    have ho : set (set r 8 (Unary (weight+1))) 9 (Unary (index+1)) =
        scanRegisters frame (order + false.toNat) (weight+1) (index+1) fuel := by
      funext j
      fin_cases j <;> rfl
    rw [ho] at h
    exact ⟨5, by decide, h⟩
  · have h := exec_seq _ _ (StackWords.exec_increment 7 r order rfl)
      (exec_seq _ _ (StackWords.exec_increment 8 (set r 7 (Unary (order+1))) weight rfl)
        (StackWords.exec_increment 9 (set (set r 7 (Unary (order+1))) 8 (Unary (weight+1))) index rfl))
    have ho : set (set (set r 7 (Unary (order+1))) 8 (Unary (weight+1))) 9 (Unary (index+1)) =
        scanRegisters frame (order + true.toNat) (weight+1) (index+1) fuel := by
      funext j
      fin_cases j <;> rfl
    rw [ho] at h
    exact ⟨6, by decide, h⟩

private def hit := StackControl.widenLeft (B := Sum Bool (Sum Bool Bool)) (stop 14 false)
private def miss (grow : Bool) := StackControl.widenRight (A := Unit) (advance grow)

private def scanStep (left right : Nat) (grow : Bool) :=
  StackControl.choose (comparison left right)
    (seq clearArithmetic hit) (seq clearArithmetic (miss grow))

private def scanStepEncoding (left right : Nat) :=
  StackControl.chooseEncoding (comparisonEncoding left right)
    (clearArithmeticEncoding.sum (Encoding.unit.sum advanceEncoding))

def scanStepBound (left right n : Nat) :=
  comparisonBound left right n + left*n + right*n^2 + n + 12

theorem scanStepBound_polynomial (left right : Nat) :
    PolynomialBound (scanStepBound left right) :=
  ((((comparisonBound_polynomial left right).add
    ((PolynomialBound.constant left).mul PolynomialBound.identity)).add
    ((PolynomialBound.constant right).mul (PolynomialBound.identity.pow 2))).add
    PolynomialBound.identity).add (PolynomialBound.constant 12)

private theorem exec_scanStep (left right order weight index fuel n : Nat) (grow : Bool)
    (frame : Registers 14) (hn : order ≤ n) (hw : weight ≤ n) :
    let r := scanRegisters frame order weight index fuel
    let crossed := left*order ≤ right*weight^2
    ∃ t ≤ scanStepBound left right n,
      Exec (scanStep left right grow) (scanStep left right grow).start r t
        (!decide crossed, if crossed then r else
          scanRegisters frame (order + grow.toNat) (weight+1) (index+1) fuel) := by
  dsimp only
  let r := scanRegisters frame order weight index fuel
  obtain ⟨t, out, ht, he, hf, h₀, h₁, h₂⟩ :=
    exec_comparison left right order weight index fuel n frame hn hw
  have hc := exec_clearArithmetic out
  have ho : (fun j : Fin 15 => if j.val < 3 then [] else out j) = r := by
    funext j
    by_cases hj : j.val < 3
    · simp [r, scanRegisters, hj, show j.val < 7 by omega]
    · simp [r, hj, hf j (by omega)]
  rw [ho] at hc
  have h₂' : (out 2).length = weight := by simp [h₂]
  have hl := Nat.mul_le_mul_left left hn
  have hr := Nat.mul_le_mul_left right (Nat.pow_le_pow_left hw 2)
  by_cases h : left*order ≤ right*weight^2
  · have he' : Exec (comparison left right) (comparison left right).start r t (true, out) :=
      by simpa only [h, decide_true] using he
    have hh := StackControl.exec_widenLeft (B := Sum Bool (Sum Bool Bool)) _
      (exec_stop 14 false r)
    change Exec hit hit.start r 1 (false, r) at hh
    have hy := exec_seq clearArithmetic hit hc hh
    have hx := StackControl.exec_choose _ (seq clearArithmetic hit)
      (seq clearArithmetic (miss grow)) he' hy
    refine ⟨t + ((out 0).length + (out 1).length + (out 2).length + 6 + 1), ?_, ?_⟩
    · unfold scanStepBound
      omega
    · simp only [h, decide_true, Bool.not_true, ite_true]
      exact hx
  · have he' : Exec (comparison left right) (comparison left right).start r t (false, out) :=
      by simpa only [h, decide_false] using he
    obtain ⟨u, hu, hrun⟩ := exec_advance grow frame order weight index fuel
    have hh := StackControl.exec_widenRight (A := Unit) _ hrun
    change Exec (miss grow) (miss grow).start r u (true, _) at hh
    have hy := exec_seq clearArithmetic (miss grow) hc hh
    have hx := StackControl.exec_choose _ (seq clearArithmetic hit)
      (seq clearArithmetic (miss grow)) he' hy
    refine ⟨t + ((out 0).length + (out 1).length + (out 2).length + 6 + u), ?_, ?_⟩
    · unfold scanStepBound
      omega
    · simp only [h, decide_false, Bool.not_false, ite_false]
      exact hx

/-- False signals a hit. True signals exhaustion. -/
def scan (left right : Nat) (grow : Bool) :=
  whileCounter 10 (scanStep left right grow)

def scanEncoding (left right : Nat) := Encoding.bool.sum (scanStepEncoding left right)

def scanStack (left right : Nat) (grow : Bool) :=
  compile (scan left right grow) (scanEncoding left right)

/-- Return the first hit in the half-open interval starting at start. -/
def firstWithin (test : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 => if test start then some start else firstWithin test (start+1) fuel

theorem firstWithin_eq_some {test : Nat → Bool} {start fuel i : Nat} :
    firstWithin test start fuel = some i ↔
      start ≤ i ∧ i < start + fuel ∧ test i = true ∧
        ∀ j, start ≤ j → j < i → test j = false := by
  induction fuel generalizing start with
  | zero =>
    constructor
    · simp [firstWithin]
    · rintro ⟨hl, hh, _, _⟩
      omega
  | succ fuel ih =>
    cases h : test start
    · simp only [firstWithin, h, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        exact ⟨by omega, by omega, h₃, fun j hj hj' => by
          by_cases he : j = start
          · simpa [he] using h
          · exact h₄ j (by omega) hj'⟩
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        have hne : i ≠ start := by intro he; simp [he, h] at h₃
        exact ⟨by omega, by omega, h₃, fun j hj => h₄ j (by omega)⟩
    · simp only [firstWithin, h, ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun j hj hj' => (by omega : False).elim⟩
      · rintro ⟨h₁, _, _, h₄⟩
        by_contra hn
        simpa [h] using h₄ start le_rfl (by omega)

def scanBound (left right n : Nat) :=
  n * (scanStepBound left right n + 1) + 2

theorem scanBound_polynomial (left right : Nat) :
    PolynomialBound (scanBound left right) :=
  (PolynomialBound.identity.mul ((scanStepBound_polynomial left right).add
    (PolynomialBound.constant 1))).add (PolynomialBound.constant 2)

theorem exec_scan_found (left right baseOrder baseWeight : Nat) (grow : Bool)
    (frame : Registers 14) (index fuel n i : Nat)
    (hn : baseOrder + grow.toNat * (index+fuel) ≤ n)
    (hw : baseWeight + index + fuel ≤ n)
    (hfirst : firstWithin
      (fun j => decide (left*(baseOrder + grow.toNat*j) ≤ right*(baseWeight+j)^2))
      index fuel = some i) :
    ∃ t ≤ fuel*(scanStepBound left right n+1)+2,
      Exec (scan left right grow) (scan left right grow).start
        (scanRegisters frame (baseOrder + grow.toNat*index) (baseWeight+index) index fuel) t
        (false, scanRegisters frame (baseOrder + grow.toNat*i) (baseWeight+i) i (fuel-(i-index+1))) := by
  induction fuel generalizing index with
  | zero => simp [firstWithin] at hfirst
  | succ fuel ih =>
    let order := baseOrder + grow.toNat*index
    let weight := baseWeight + index
    let r := scanRegisters frame order weight index (fuel+1)
    have hsplit : r 10 = true :: Unary fuel := List.replicate_succ
    have hpop : set r 10 (Unary fuel) = scanRegisters frame order weight index fuel := by
      funext j
      fin_cases j <;> rfl
    have horder : order ≤ n :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : index ≤ index+(fuel+1))) _).trans hn
    have hweight : weight ≤ n := by dsimp [weight]; omega
    obtain ⟨t, ht, he⟩ := exec_scanStep left right order weight index fuel n grow frame horder hweight
    rw [firstWithin] at hfirst
    change (if decide (left*order ≤ right*weight^2) then _ else _) = some i at hfirst
    by_cases hc : left*order ≤ right*weight^2
    · simp only [hc, decide_true, ite_true, Option.some.injEq] at hfirst
      subst i
      rw [← hpop] at he
      simp only [hc, decide_true, Bool.not_true, ite_true] at he
      have hx := exec_whileCounter_failure 10 _ hsplit he
      refine ⟨t+1, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · simpa only [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel] using
          (show Exec (scan left right grow) (scan left right grow).start r (t+1)
            (false, scanRegisters frame order weight index fuel) from by rwa [hpop] at hx)
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hfirst
      simp only [hc, decide_false, Bool.not_false, ite_false] at he
      have hsum : index+1+fuel = index+(fuel+1) := by omega
      have hg : baseOrder + grow.toNat*(index+1) = order + grow.toNat := by
        simp [order, Nat.mul_add, Nat.add_assoc]
      obtain ⟨u, hu, hr⟩ := ih (index+1) (hsum ▸ hn) (by omega) hfirst
      rw [← hpop, ← hg, Nat.add_assoc] at he
      have hx := exec_whileCounter_next 10 _ hsplit he hr
      have hlow := (firstWithin_eq_some.mp hfirst).1
      have hrem : fuel - (i-(index+1)+1) = fuel+1 - (i-index+1) := by omega
      rw [hrem] at hx
      refine ⟨t+u+1, ?_, hx⟩
      rw [Nat.succ_mul]
      omega

end GraphDomination45946.MachinePadding
