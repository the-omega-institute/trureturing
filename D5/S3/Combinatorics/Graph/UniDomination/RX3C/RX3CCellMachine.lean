/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CCellMachine
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Cell Machine for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CCells
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellBlocks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def parameters (p : Nat) : Word :=
  Unary (gadgetBoundary p) ++ false :: (Unary (gadgetBonusCount p) ++
    false :: Unary (gadgetBase p))

private def clearWork : List CellReg → CellBlock
  | [] => CellBlock.halt true
  | j :: js => clear j >>>₁ clearWork js

private def cleared (js : List CellReg) (r : CellRegisters) : CellRegisters :=
  fun j => if j ∈ js then [] else r j

private theorem run_clearWork (js : List CellReg) (r : CellRegisters) (B : Nat)
    (h : ∀ j ∈ js, (r j).length ≤ B) :
    Run (clearWork js) r true (cleared js r) (js.length*(B+2)+1) := by
  induction js generalizing r with
  | nil =>
    have he : cleared [] r = r := by funext i; simp [cleared]
    simpa [clearWork,he] using run_halt true r
  | cons j js ih =>
    let s := set r j []
    have hs : ∀ i ∈ js, (s i).length ≤ B := by
      intro i hi
      by_cases he : i = j
      · subst i; simp [s]
      · simpa [s,he] using h i (List.mem_cons_of_mem _ hi)
    have he : cleared js s = cleared (j::js) r := by
      funext i
      by_cases he : i = j
      · subst i; simp [cleared,s]
      · simp [cleared,s,he]
    have e := (run_clear j r).then (ih s hs)
    rw [he] at e
    exact e.weaken (by
      have hb := h j List.mem_cons_self
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega)

private def retrieveRow : CellBlock :=
  divmod 1 2 8 9 >>>₁ clear 1 >>>₁ transfer 8 1 >>>₁ clear 2 >>>₁ sourceCell

private theorem run_retrieveRow (r : CellRegisters) (m x t a offset B : Nat)
    (ha : 0 < a) (hx : r 0 = Unary x) (ht : r 1 = Unary t) (hw : r 2 = Unary a)
    (hz : r 8 = Unary offset) (hm : r 13 = Unary m)
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₉ : r 9 = [])
    (hT : t ≤ B) (hA : a ≤ B) (hRow : offset + t/a ≤ B)
    (hIdx : m*(offset+t/a)+x ≤ B) (hData : (r 11).length ≤ B)
    (hF : WorkBound r B) :
    CellOutcome retrieveRow r ((r 11)[m*(offset+t/a)+x]?.getD false) B (70*(B+1)) := by
  let row := offset + t/a
  let s := set (set r 1 (Unary (t%a))) 8 (Unary row)
  let u := set s 1 []
  let v := set (set u 8 []) 1 (Unary row)
  let w := set v 2 []
  have hrem := (Nat.mod_le t a).trans hT
  have e₁ : Run (divmod 1 2 8 9) r true s (18*t+8*a+10) :=
    run_divmod_linear 1 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) r t a offset ha ht hw hz h₉
  have e₂ : Run (clear 1) s true u (t%a+2) := by
    simpa [s,u] using run_clear 1 s
  have e₃ : Run (transfer 8 1) u true v (2*row+2) := by
    simpa [v,Nat.add_zero] using
      run_add 8 1 (by decide) u row 0 (by simp [u,s]) (by simp [u])
  have e₄ : Run (clear 2) v true w (a+2) := by
    simpa [w,v,u,s,hw] using run_clear 2 v
  have hf : WorkFrame r w B :=
    (WorkFrame.refl hF).unary 1 (by decide) _ hrem |>.unary 8 (by decide) _ hRow
      |>.clear 1 (by decide) |>.clear 8 (by decide) |>.unary 1 (by decide) _ hRow
      |>.clear 2 (by decide)
  have g := run_sourceCell w m row x B (by simp [w,v]) (by simpa [w,v,u,s] using hx)
    (by simpa [w,v,u,s] using hm) (by simp [w]) (by simpa [w,v,u,s] using h₄)
    (by simpa [w,v,u,s] using h₅) hRow hIdx (by simpa [w,v,u,s] using hData) hf.1
  have hdata : w 11 = r 11 := by simp [w,v,u,s]
  rw [hdata] at g
  have h₂₃ := CellOutcome.prepend e₄ ((WorkFrame.refl (show WorkBound v B from
    ((WorkFrame.refl hF).unary 1 (by decide) _ hrem |>.unary 8 (by decide) _ hRow
      |>.clear 1 (by decide) |>.clear 8 (by decide) |>.unary 1 (by decide) _ hRow).1)).clear 2
      (by decide)) g
  have hU : WorkBound u B := ((WorkFrame.refl hF).unary 1 (by decide) _ hrem
      |>.unary 8 (by decide) _ hRow |>.clear 1 (by decide)).1
  have hS : WorkBound s B := ((WorkFrame.refl hF).unary 1 (by decide) _ hrem
      |>.unary 8 (by decide) _ hRow).1
  have e := CellOutcome.prepend e₁
    ((WorkFrame.refl hF).unary 1 (by decide) _ hrem |>.unary 8 (by decide) _ hRow)
    (CellOutcome.prepend e₂ ((WorkFrame.refl hS).clear 1 (by decide))
      (CellOutcome.prepend e₃ ((WorkFrame.refl hU).clear 8 (by decide)
        |>.unary 1 (by decide) _ hRow) h₂₃))
  exact e.weaken (show _ ≤ 70*(B+1) by change row ≤ B at hRow; omega)

private def selectGadget : CellBlock :=
  copy 14 2 5 >>>₁ parse 2 3 >>>₁
    choose (compareSub true 1 3 9)
      (parse 2 8 >>>₁ retrieveRow)
      (parse 2 8 >>>₁ clear 8 >>>₁ inc 2 >>>₁ retrieveRow)

private theorem run_selectGadget (r : CellRegisters) (p x t B : Nat) (hp : 8 ≤ p)
    (htn : t < p*p-3*p) (hxn : x < 3*p)
    (hx : r 0 = Unary x) (ht : r 1 = Unary t)
    (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₈ : r 8 = []) (h₉ : r 9 = []) (hm : r 13 = Unary (3*p)) (hparam : r 14 = parameters p)
    (hT : t ≤ B) (hP : (parameters p).length ≤ B) (hM : (3*p)*(3*p) ≤ B)
    (hData : (r 11).length ≤ B) (hF : WorkBound r B) :
    CellOutcome selectGadget r ((r 11)[3*p*gadgetRow p t+x]?.getD false) B (100*(B+1)) := by
  let d := gadgetBoundary p
  let c := gadgetBonusCount p
  let a := gadgetBase p
  let tail := Unary c ++ false :: Unary a
  let s := set r 2 (parameters p)
  let u := set (set s 2 tail) 3 (Unary d)
  have hsize : (parameters p).length = d+c+a+2 := by simp [parameters,d,c,a]; omega
  have htail : tail.length = c+a+1 := by simp [tail]; omega
  have hA : 0 < a := by dsimp [a,gadgetBase]; omega
  have hmB : 3*p ≤ B := by nlinarith
  have hrow := gadgetRow_lt p t hp htn
  have hi : 3*p*gadgetRow p t+x ≤ B := by
    have hmul := Nat.mul_le_mul_left (3*p) (show gadgetRow p t+1 ≤ 3*p by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have e₁ : Run (copy 14 2 5) r true s (5*(parameters p).length+6) := by
    simpa [h₂,hparam,s] using run_copy 14 2 5 (by decide) (by decide) (by decide) r h₅
  have e₂ : Run (parse 2 3) s true u (2*d+4) := by
    simpa [s,u,h₃] using run_parse 2 3 (by decide) s d tail (by simp [s,parameters,tail,d,c,a])
  have hs : WorkFrame r s B := (WorkFrame.refl hF).write 2 (by decide) (parameters p) hP
  have hf : WorkFrame s u B := (WorkFrame.refl hs.1).write 2 (by decide) tail (by omega)
      |>.unary 3 (by decide) _ (by omega)
  have e₃ := run_compareSub true 1 3 9 (by decide) (by decide) (by decide) u t d
    (by simpa [u,s] using ht) (by simp [u]) (by simpa [u,s] using h₉)
  by_cases h : d ≤ t
  · let v := set u 1 (Unary (t-d))
    let w := set (set v 2 (Unary a)) 8 (Unary c)
    have hgd : gadgetRow p t = c+(t-d)/a := by simp [gadgetRow,d,c,a, Nat.not_lt_of_ge h]
    have e₃' : Run (compareSub true 1 3 9) u true v (8*min t d+8) := by simpa [h,v] using e₃
    have e₄ : Run (parse 2 8) v true w (2*c+4) := by
      simpa [w,v,u,s,h₈] using run_parse 2 8 (by decide) v c (Unary a) (by simp [v,u,tail])
    have hg : WorkFrame u w B :=
      ((((WorkFrame.refl hf.1).unary 1 (by decide) _ (by omega)).unary 2 (by decide) _
        (by omega)).unary 8 (by decide) _ (by omega))
    have g := run_retrieveRow w (3*p) x (t-d) a c B hA
      (by simpa [w,v,u,s] using hx) (by simp [w,v]) (by simp [w]) (by simp [w])
      (by simpa [w,v,u,s] using hm) (by simpa [w,v,u,s] using h₄) (by simpa [w,v,u,s] using h₅)
      (by simpa [w,v,u,s] using h₉) (by omega) (by omega) (by omega) (by rwa [hgd] at hi)
      (by simpa [w,v,u,s] using hData) hg.1
    have hd' : w 11 = r 11 := by simp [w,v,u,s]
    rw [hd', ← hgd] at g
    have hv : WorkFrame u v B := (WorkFrame.refl hf.1).unary 1 (by decide) _ (by omega)
    have hw : WorkFrame v w B := (WorkFrame.refl hv.1).unary 2 (by decide) _ (by omega)
      |>.unary 8 (by decide) _ (by omega)
    have out := CellOutcome.onTrue (no := parse 2 8 >>>₁ clear 8 >>>₁ inc 2 >>>₁ retrieveRow)
      e₃' hv (CellOutcome.prepend e₄ hw g)
    exact (CellOutcome.prepend e₁ hs (CellOutcome.prepend e₂ hf out)).weaken (by
      have hm' := Nat.min_le_left t d
      omega)
  · let v := set (set u 2 (Unary a)) 8 (Unary c)
    let w := set v 8 []
    let z := set w 2 (Unary (a+1))
    have hgd : gadgetRow p t = t/(a+1) := by
      have hlt : t < gadgetBoundary p := by exact Nat.lt_of_not_ge h
      simp [gadgetRow, a, hlt]
    have e₃' : Run (compareSub true 1 3 9) u false u (8*min t d+8) := by simpa [h] using e₃
    have e₄ : Run (parse 2 8) u true v (2*c+4) := by
      simpa [v,u,s,h₈] using run_parse 2 8 (by decide) u c (Unary a) (by simp [u,tail])
    have e₅ : Run (clear 8) v true w (c+2) := by simpa [v,w] using run_clear 8 v
    have e₆ : Run (inc 2) w true z 2 := run_inc 2 w a (by simp [w,v])
    have hg : WorkFrame u z B :=
      ((((WorkFrame.refl hf.1).unary 2 (by decide) _ (by omega)).unary 8 (by decide) _
        (by omega)).clear 8 (by decide)).unary 2 (by decide) _ (by omega)
    have g := run_retrieveRow z (3*p) x t (a+1) 0 B (by omega)
      (by simpa [z,w,v,u,s] using hx) (by simpa [z,w,v,u,s] using ht) (by simp [z])
      (by simp [z,w]) (by simpa [z,w,v,u,s] using hm)
      (by simpa [z,w,v,u,s] using h₄) (by simpa [z,w,v,u,s] using h₅)
      (by simpa [z,w,v,u,s] using h₉) hT (by omega) (by omega)
      (by simpa [hgd] using hi) (by simpa [z,w,v,u,s] using hData) hg.1
    have hd' : z 11 = r 11 := by simp [z,w,v,u,s]
    simp only [Nat.zero_add, hd', ← hgd] at g
    have hv : WorkFrame u v B := (WorkFrame.refl hf.1).unary 2 (by decide) _ (by omega)
      |>.unary 8 (by decide) _ (by omega)
    have hw : WorkFrame v w B := (WorkFrame.refl hv.1).clear 8 (by decide)
    have hz : WorkFrame w z B := (WorkFrame.refl hw.1).unary 2 (by decide) _ (by omega)
    have out := CellOutcome.onFalse (yes := parse 2 8 >>>₁ retrieveRow)
      e₃' (.refl hf.1) (CellOutcome.prepend e₄ hv
        (CellOutcome.prepend e₅ hw (CellOutcome.prepend e₆ hz g)))
    exact (CellOutcome.prepend e₁ hs (CellOutcome.prepend e₂ hf out)).weaken (by
      have hm' := Nat.min_le_left t d
      omega)

private def swapCoordinates : CellBlock := transfer 0 2 >>>₁ transfer 1 0 >>>₁ transfer 2 1

private theorem run_swapCoordinates (r : CellRegisters) (a b B : Nat)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (h₂ : r 2 = [])
    (hA : a ≤ B) (hB : b ≤ B) :
    Run swapCoordinates r true (set (set r 0 (Unary a)) 1 (Unary b)) (6*(B+1)) := by
  let s := set (set r 0 []) 2 (Unary b)
  let u := set (set s 1 []) 0 (Unary a)
  let v := set (set r 0 (Unary a)) 1 (Unary b)
  have e₁ : Run (transfer 0 2) r true s (2*b+2) := by
    simpa [s] using run_add 0 2 (by decide) r b 0 hb h₂
  have e₂ : Run (transfer 1 0) s true u (2*a+2) := by
    simpa [u] using run_add 1 0 (by decide) s a 0 (by simpa [s] using ha) (by simp [s])
  have e₃ : Run (transfer 2 1) u true v (2*b+2) := by
    have h : set (set u 2 []) 1 (Unary b) = v := by
      funext x
      fin_cases x <;> simp [u,s,v,h₂]
    simpa only [Nat.add_zero,h] using
      run_add 2 1 (by decide) u b 0 (by simp [u,s]) (by simp [u])
  exact (e₁.then (e₂.then e₃)).weaken (by omega)

private def cliqueCell : CellBlock :=
  choose (compareSub false 1 0 9)
    (choose (compareSub false 0 1 9) (CellBlock.halt false) (CellBlock.halt true))
    (CellBlock.halt true)

private theorem run_cliqueCell (r : CellRegisters) (a b B : Nat) (ha : r 1 = Unary a)
    (hb : r 0 = Unary b) (h₉ : r 9 = []) (hA : a ≤ B) (hB : b ≤ B)
    (hF : WorkBound r B) :
    CellOutcome cliqueCell r (decide (a ≠ b)) B (17*(B+1)) := by
  have e := run_compareSub false 1 0 9 (by decide) (by decide) (by decide) r a b ha hb h₉
  have f := run_compareSub false 0 1 9 (by decide) (by decide) (by decide) r b a hb ha h₉
  have hm₁ : min a b ≤ B := (Nat.min_le_left _ _).trans hA
  have hm₂ : min b a ≤ B := (Nat.min_le_left _ _).trans hB
  by_cases h : b ≤ a
  · have e₁ : Run (compareSub false 1 0 9) r true r (8*min a b+8) := by simpa [h] using e
    by_cases k : a ≤ b
    · have f₁ : Run (compareSub false 0 1 9) r true r (8*min b a+8) := by simpa [k] using f
      have g := CellOutcome.onTrue (no := CellBlock.halt true) f₁ (.refl hF)
        (CellOutcome.halt r false hF)
      have z := CellOutcome.onTrue (no := CellBlock.halt true) e₁ (.refl hF) g
      simpa [cliqueCell, Nat.le_antisymm k h] using z.weaken (show _ ≤ 17*(B+1) by omega)
    · have f₁ : Run (compareSub false 0 1 9) r false r (8*min b a+8) := by simpa [k] using f
      have g := CellOutcome.onFalse (yes := CellBlock.halt false) f₁ (.refl hF)
        (CellOutcome.halt r true hF)
      have z := CellOutcome.onTrue (no := CellBlock.halt true) e₁ (.refl hF) g
      simpa [cliqueCell, (show a ≠ b by omega)] using z.weaken (show _ ≤ 17*(B+1) by omega)
  · have e₀ : Run (compareSub false 1 0 9) r false r (8*min a b+8) := by simpa [h] using e
    have z := CellOutcome.onFalse (yes := choose (compareSub false 0 1 9)
      (CellBlock.halt false) (CellBlock.halt true)) e₀ (.refl hF) (CellOutcome.halt r true hF)
    simpa [cliqueCell, (show a ≠ b by omega)] using z.weaken (show _ ≤ 17*(B+1) by omega)

private def selectColumn (rowGadget : Bool) : CellBlock :=
  choose (compareSub true 0 13 9)
    (if rowGadget then CellBlock.halt false else swapCoordinates >>>₁ selectGadget)
    (if rowGadget then selectGadget else cliqueCell)

private def selectCell : CellBlock :=
  choose (compareSub true 1 13 9) (selectColumn true) (selectColumn false)

private theorem run_selectColumn (r : CellRegisters) (p a b B : Nat) (hp : 8 ≤ p)
    (ha : r 1 = Unary (if 3*p ≤ a then a-3*p else a)) (hb : r 0 = Unary b)
    (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₈ : r 8 = []) (h₉ : r 9 = []) (hm : r 13 = Unary (3*p)) (hparam : r 14 = parameters p)
    (haN : a < p*p) (hbN : b < p*p) (hA : a ≤ B) (hB : b ≤ B)
    (hP : (parameters p).length ≤ B) (hM : (3*p)*(3*p) ≤ B)
    (hData : (r 11).length ≤ B) (hF : WorkBound r B) :
    CellOutcome (selectColumn (decide (3*p ≤ a))) r (rxCell p (r 11) a b) B (115*(B+1)) := by
  have e := run_compareSub true 0 13 9 (by decide) (by decide) (by decide) r b (3*p) hb hm h₉
  have hmin : min b (3*p) ≤ B := (Nat.min_le_left _ _).trans hB
  by_cases hcol : 3*p ≤ b
  · let s := set r 0 (Unary (b-3*p))
    have e₁ : Run (compareSub true 0 13 9) r true s (8*min b (3*p)+8) := by simpa [hcol,s] using e
    have hf := (WorkFrame.refl hF).unary 0 (by decide) (b-3*p) (show b-3*p ≤ B by omega)
    by_cases hrow : 3*p ≤ a
    · have g := CellOutcome.onTrue (no := selectGadget) e₁ hf (CellOutcome.halt s false hf.1)
      simpa [selectColumn, rxCell, hrow, hcol, Nat.not_lt_of_ge hrow, Nat.not_lt_of_ge hcol] using
        g.weaken (show _ ≤ 115*(B+1) by omega)
    · have hlt := Nat.lt_of_not_ge hrow
      let u := set (set s 0 (Unary a)) 1 (Unary (b-3*p))
      have es : Run swapCoordinates s true u (6*(B+1)) :=
        run_swapCoordinates s a (b-3*p) B (by simpa [s,hrow] using ha) (by simp [s])
          (by simpa [s] using h₂) hA (by omega)
      have hg : WorkFrame s u B := (WorkFrame.refl hf.1).unary 0 (by decide) _ hA
        |>.unary 1 (by decide) _ (by omega)
      have g := run_selectGadget u p a (b-3*p) B hp (by omega) hlt (by simp [u]) (by simp [u])
        (by simpa [u,s] using h₂) (by simpa [u,s] using h₃) (by simpa [u,s] using h₄)
        (by simpa [u,s] using h₅) (by simpa [u,s] using h₈) (by simpa [u,s] using h₉)
        (by simpa [u,s] using hm) (by simpa [u,s] using hparam) (by omega) hP hM
        (by simpa [u,s] using hData) hg.1
      have hd : u 11 = r 11 := by simp [u,s]
      rw [hd] at g
      have z := CellOutcome.onTrue (no := cliqueCell) e₁ hf (CellOutcome.prepend es hg g)
      simpa [selectColumn, rxCell, hrow, hlt, hcol, Nat.not_lt_of_ge hcol] using
        z.weaken (show _ ≤ 115*(B+1) by omega)
  · have hlt := Nat.lt_of_not_ge hcol
    have e₀ : Run (compareSub true 0 13 9) r false r (8*min b (3*p)+8) := by simpa [hcol] using e
    by_cases hrow : 3*p ≤ a
    · have g := run_selectGadget r p b (a-3*p) B hp (by omega) hlt hb
        (by simpa [hrow] using ha) h₂ h₃ h₄ h₅ h₈ h₉ hm hparam (by omega) hP hM hData hF
      have z := CellOutcome.onFalse (yes := CellBlock.halt false) e₀ (.refl hF) g
      simpa [selectColumn,rxCell,hrow,hcol,hlt,Nat.not_lt_of_ge hrow] using
        z.weaken (show _ ≤ 115*(B+1) by omega)
    · have g := run_cliqueCell r a b B (by simpa [hrow] using ha) hb h₉ hA hB hF
      have z := CellOutcome.onFalse (yes := swapCoordinates >>>₁ selectGadget) e₀ (.refl hF) g
      simpa [selectColumn,rxCell,hrow,hcol,hlt,Nat.lt_of_not_ge hrow] using
        z.weaken (show _ ≤ 115*(B+1) by omega)

private theorem run_selectCell (r : CellRegisters) (p a b B : Nat) (hp : 8 ≤ p)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b)
    (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₈ : r 8 = []) (h₉ : r 9 = []) (hm : r 13 = Unary (3*p)) (hparam : r 14 = parameters p)
    (haN : a < p*p) (hbN : b < p*p) (hA : a ≤ B) (hB : b ≤ B)
    (hP : (parameters p).length ≤ B) (hM : (3*p)*(3*p) ≤ B)
    (hData : (r 11).length ≤ B) (hF : WorkBound r B) :
    CellOutcome selectCell r (rxCell p (r 11) a b) B (123*(B+1)) := by
  have e := run_compareSub true 1 13 9 (by decide) (by decide) (by decide) r a (3*p) ha hm h₉
  have hmin : min a (3*p) ≤ B := (Nat.min_le_left _ _).trans hA
  by_cases h : 3*p ≤ a
  · let s := set r 1 (Unary (a-3*p))
    have e₁ : Run (compareSub true 1 13 9) r true s (8*min a (3*p)+8) := by simpa [h,s] using e
    have hf := (WorkFrame.refl hF).unary 1 (by decide) (a-3*p) (show a-3*p ≤ B by omega)
    have g := run_selectColumn s p a b B hp (by simp [s,h]) (by simpa [s] using hb)
      (by simpa [s] using h₂) (by simpa [s] using h₃) (by simpa [s] using h₄) (by simpa [s] using h₅)
      (by simpa [s] using h₈) (by simpa [s] using h₉) (by simpa [s] using hm)
      (by simpa [s] using hparam) haN hbN hA hB hP hM (by simpa [s] using hData) hf.1
    have g' : CellOutcome (selectColumn true) s (rxCell p (r 11) a b) B (115*(B+1)) :=
      by simpa [h,s] using g
    exact (CellOutcome.onTrue (no := selectColumn false) e₁ hf g').weaken (by omega)
  · have e₀ : Run (compareSub true 1 13 9) r false r (8*min a (3*p)+8) := by simpa [h] using e
    have g := run_selectColumn r p a b B hp (by simpa [h] using ha) hb h₂ h₃ h₄ h₅ h₈ h₉
      hm hparam haN hbN hA hB hP hM hData hF
    have g' : CellOutcome (selectColumn false) r (rxCell p (r 11) a b) B (115*(B+1)) :=
      by simpa [h] using g
    exact (CellOutcome.onFalse (yes := selectColumn true) e₀ (.refl hF) g').weaken (by omega)

def cellEvaluator : CellBlock :=
  choose (copy 6 0 5 >>>₁ divmod 0 7 1 5 >>>₁ selectCell)
    (clearWork cellWork >>>₁ CellBlock.halt true)
    (clearWork cellWork >>>₁ CellBlock.halt false)

def WorkEmpty (r : CellRegisters) : Prop := ∀ j ∈ cellWork, r j = []

theorem run_cellEvaluator (r : CellRegisters) (p index B : Nat) (hp : 8 ≤ p)
    (hindex : index < (p*p)*(p*p)) (hEmpty : WorkEmpty r)
    (h₆ : r 6 = Unary index) (h₇ : r 7 = Unary (p*p))
    (hm : r 13 = Unary (3*p)) (hparam : r 14 = parameters p)
    (hI : index ≤ B) (hN : p*p ≤ B) (hP : (parameters p).length ≤ B)
    (hM : (3*p)*(3*p) ≤ B) (hData : (r 11).length ≤ B) :
    Run cellEvaluator r (rxFlatCell p (r 11) index) r (175*(B+1)) := by
  let n := p*p
  let a := index/n
  let b := index%n
  let s := set r 0 (Unary index)
  let u := set (set s 0 (Unary b)) 1 (Unary a)
  have h₀ := hEmpty 0 (by decide)
  have h₁ := hEmpty 1 (by decide)
  have h₂ := hEmpty 2 (by decide)
  have h₃ := hEmpty 3 (by decide)
  have h₄ := hEmpty 4 (by decide)
  have h₅ := hEmpty 5 (by decide)
  have h₈ := hEmpty 8 (by decide)
  have h₉ := hEmpty 9 (by decide)
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  have haN : a < n := (Nat.div_lt_iff_lt_mul hn).2 hindex
  have hbN : b < n := Nat.mod_lt _ hn
  have ha : a ≤ B := (Nat.div_le_self _ _).trans hI
  have hb : b ≤ B := (Nat.mod_le _ _).trans hI
  have e₁ : Run (copy 6 0 5) r true s (5*index+6) := by
    simpa [s,h₀,h₆] using run_copy 6 0 5 (by decide) (by decide) (by decide) r h₅
  have e₂ : Run (divmod 0 7 1 5) s true u (18*index+8*n+10) := by
    simpa only [u,a,b,Nat.zero_add] using run_divmod_linear 0 7 1 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s index n 0 hn (by simp [s]) (by simpa [s,n] using h₇)
      (by simpa [s] using h₁) (by simpa [s] using h₅)
  have hwork : WorkBound r B := by
    intro j hj
    simp [hEmpty j hj]
  have hf : WorkFrame r u B := (WorkFrame.refl hwork).unary 0 (by decide) _ hI
    |>.unary 0 (by decide) _ hb |>.unary 1 (by decide) _ ha
  obtain ⟨out, eg, hg⟩ := run_selectCell u p a b B hp (by simp [u]) (by simp [u])
    (by simpa [u,s] using h₂) (by simpa [u,s] using h₃) (by simpa [u,s] using h₄)
    (by simpa [u,s] using h₅) (by simpa [u,s] using h₈) (by simpa [u,s] using h₉)
    (by simpa [u,s] using hm) (by simpa [u,s] using hparam) haN hbN ha hb hP hM
    (by simpa [u,s] using hData) hf.1
  have hdata : u 11 = r 11 := by simp [u,s]
  rw [hdata] at eg
  have hframe := hf.trans hg
  have he : cleared cellWork out = r := by
    funext j
    by_cases hj : j ∈ cellWork
    · simp [cleared,hj,hEmpty j hj]
    · simp [cleared,hj,hframe.2 j hj]
  have ec := run_clearWork cellWork out B hg.1
  rw [he] at ec
  let bit := rxCell p (r 11) a b
  have e₄ : Run (if bit then clearWork cellWork >>>₁ CellBlock.halt true
      else clearWork cellWork >>>₁ CellBlock.halt false) out bit r (8*(B+2)+1+1) := by
    have ef : (cellWork.length) = 8 := rfl
    rw [ef] at ec
    cases bit <;> exact ec.then (run_halt _ r)
  have e := (e₁.then (e₂.then eg)).branch e₄
  exact e.weaken (by change p*p ≤ B at hN; change n ≤ B at hN; omega)

end Foucaud45946.Machine
