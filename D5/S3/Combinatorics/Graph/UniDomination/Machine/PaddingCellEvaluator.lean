/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCellEvaluator
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cell Evaluator for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellBlocks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace GraphDomination45946.MachinePadding
open Complexity StackProgram CellBlock
open Complexity.StackMachine (set)

private def classifyColumn (rowBeyondSource : Bool) : CellBlock :=
  choose (compareSub true 0 13 9)
    (if rowBeyondSource then polarityCellBlock else CellBlock.halt false)
    (if rowBeyondSource then CellBlock.halt false else sourceCell)

def classifyCell : CellBlock :=
  choose (compareSub true 1 13 9) (classifyColumn true) (classifyColumn false)

private theorem run_classifyColumn (r : CellRegisters) (m q a b B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary (if m ≤ a then a-m else a)) (hb : r 0 = Unary b)
    (hm : r 13 = Unary m) (hq' : r 14 = Unary q)
    (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hO : polarityOrder q ≤ B) (hIdx : m*a+b ≤ B) (hData : (r 11).length ≤ B)
    (hF : WorkBound r B) :
    CellOutcome (classifyColumn (decide (m≤a))) r (cellFromCounters m q (r 11) a b) B
      (720*(B+1)) := by
  have e := run_compareSub true 0 13 9 (by decide) (by decide) (by decide) r b m hb hm h₉
  have hmin := Nat.min_le_left b m
  by_cases hb' : m ≤ b
  · let s := set r 0 (Unary (b-m))
    have e₁ : Run (compareSub true 0 13 9) r true s (8*min b m+8) := by simpa [hb',s] using e
    have hf : WorkFrame r s B := (WorkFrame.refl hF).unary 0 (by decide) _ (by omega)
    have hbn : ¬b < m := by omega
    by_cases ha' : m ≤ a
    · have hn : ¬a < m := by omega
      have g := run_polarityCellBlock s (a-m) (b-m) q B hq (by simpa [s,ha'] using ha)
        (by simp [s]) (by simpa [s] using hq') (by simpa [s] using h₂)
        (by simpa [s] using h₃) (by simpa [s] using h₄) (by simpa [s] using h₅)
        (by simpa [s] using h₈) (by simpa [s] using h₉) (by omega) (by omega) hQ hSq hO hf.1
      have hh := CellOutcome.onTrue (no := CellBlock.halt false) e₁ hf g
      have hca : (a-m < polarityOrder q) ↔ a < m+polarityOrder q := by omega
      have hcb : (b-m < polarityOrder q) ↔ b < m+polarityOrder q := by omega
      have hne : (a-m ≠ b-m) ↔ a ≠ b := by omega
      simpa [classifyColumn,cellFromCounters,ha',hb',hbn,hn,hca,hcb,hne] using
        hh.weaken (show _ ≤ 720*(B+1) by omega)
    · have hh := CellOutcome.onTrue (no := sourceCell) e₁ hf (CellOutcome.halt s false hf.1)
      simpa [classifyColumn,cellFromCounters,ha',hb',hbn] using
        hh.weaken (show _ ≤ 720*(B+1) by omega)
  · have hbl : b < m := by omega
    have e₁ : Run (compareSub true 0 13 9) r false r (8*min b m+8) := by simpa [hb'] using e
    by_cases ha' : m ≤ a
    · have hn : ¬a < m := by omega
      have hh := CellOutcome.onFalse (yes := polarityCellBlock) e₁ (.refl hF) (CellOutcome.halt r false hF)
      simpa [classifyColumn,cellFromCounters,ha',hb',hbl,hn] using
        hh.weaken (show _ ≤ 720*(B+1) by omega)
    · have hal : a < m := by omega
      have g := run_sourceCell r m a b B (by simpa [ha'] using ha) hb hm h₂ h₄ h₅ hA hIdx hData hF
      have hh := CellOutcome.onFalse (yes := CellBlock.halt false) e₁ (.refl hF) g
      simpa [classifyColumn,cellFromCounters,ha',hal,hbl] using hh.weaken
        (show _ ≤ 720*(B+1) by omega)

theorem run_classifyCell (r : CellRegisters) (m q a b B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b)
    (hm : r 13 = Unary m) (hq' : r 14 = Unary q)
    (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hO : polarityOrder q ≤ B) (hIdx : m*a+b ≤ B) (hData : (r 11).length ≤ B)
    (hF : WorkBound r B) :
    CellOutcome classifyCell r (cellFromCounters m q (r 11) a b) B (730*(B+1)) := by
  have e := run_compareSub true 1 13 9 (by decide) (by decide) (by decide) r a m ha hm h₉
  have hmin := Nat.min_le_left a m
  by_cases ha' : m ≤ a
  · let s := set r 1 (Unary (a-m))
    have e₁ : Run (compareSub true 1 13 9) r true s (8*min a m+8) := by simpa [ha',s] using e
    have hf : WorkFrame r s B := (WorkFrame.refl hF).unary 1 (by decide) _ (by omega)
    have g := run_classifyColumn s m q a b B hq (by simp [s,ha']) (by simpa [s] using hb)
      (by simpa [s] using hm) (by simpa [s] using hq') (by simpa [s] using h₂)
      (by simpa [s] using h₃) (by simpa [s] using h₄) (by simpa [s] using h₅)
      (by simpa [s] using h₈) (by simpa [s] using h₉)
      hA hB hQ hSq hO hIdx (by simpa [s] using hData) hf.1
    have g' : CellOutcome (classifyColumn true) s (cellFromCounters m q (r 11) a b) B (720*(B+1)) :=
      by simpa [s,ha'] using g
    exact (CellOutcome.onTrue (no := classifyColumn false) e₁ hf g').weaken (by omega)
  · have e₁ : Run (compareSub true 1 13 9) r false r (8*min a m+8) := by simpa [ha'] using e
    have g := run_classifyColumn r m q a b B hq (by simpa [ha'] using ha) hb hm hq' h₂ h₃ h₄ h₅ h₈ h₉
      hA hB hQ hSq hO hIdx hData hF
    have g' : CellOutcome (classifyColumn false) r (cellFromCounters m q (r 11) a b) B (720*(B+1)) :=
      by simpa [ha'] using g
    exact (CellOutcome.onFalse (yes := classifyColumn true) e₁ (.refl hF) g').weaken (by omega)

private def savedIndex (index w t : Nat) : Word :=
  Unary t ++ false :: (Unary w ++ false :: Unary index)

private def saveFrame : CellBlock :=
  copy 6 0 5 >>>₁ push 6 false >>>₁ transfer 8 6 >>>₁ push 6 false >>>₁ transfer 9 6

private def savedFrame (r : CellRegisters) (index w t : Nat) : CellRegisters :=
  set (set (set r 8 []) 9 []) 6 (savedIndex index w t)

private theorem run_saveFrame (r : CellRegisters) (index w t : Nat)
    (h₀ : r 0 = []) (h₅ : r 5 = []) (hi : r 6 = Unary index)
    (hw : r 8 = Unary w) (ht : r 9 = Unary t) :
    Run saveFrame r true (set (savedFrame r index w t) 0 (Unary index))
      (5*index+2*w+2*t+14) := by
  let a := set r 0 (Unary index)
  let b := set a 6 (false :: Unary index)
  let c := set (set a 8 []) 6 (Unary w ++ false :: Unary index)
  let d := set c 6 (false :: (Unary w ++ false :: Unary index))
  let e := set (savedFrame r index w t) 0 (Unary index)
  have e₁ : Run (copy 6 0 5) r true a (5*index+6) := by
    simpa [a,h₀,hi] using run_copy 6 0 5 (by decide) (by decide) (by decide) r h₅
  have e₂ : Run (push 6 false) a true b 2 := by simpa [b,a,hi] using run_push 6 false a
  have h₃ : set (set b 8 []) 6 (Unary w ++ false :: Unary index) = c := by
    funext j; fin_cases j <;> simp [b,c]
  have e₃ : Run (transfer 8 6) b true c (2*w+2) := by
    have hw' : b 8 = Unary w := by simpa [b,a] using hw
    have hb : b 6 = false :: Unary index := by simp [b]
    simpa only [hw',hb,h₃,List.reverse_replicate,List.length_replicate] using run_transfer 8 6 (by decide) b
  have e₄ : Run (push 6 false) c true d 2 := by simpa [d,c] using run_push 6 false c
  have h₅' : set (set d 9 []) 6 (savedIndex index w t) = e := by
    funext j; fin_cases j <;> simp [a,b,c,d,e,savedFrame]
  have e₅ : Run (transfer 9 6) d true e (2*t+2) := by
    have ht' : d 9 = Unary t := by simpa [d,c,a] using ht
    have hd : d 6 = false :: (Unary w ++ false :: Unary index) := by simp [d]
    have hsave : Unary t ++ false :: (Unary w ++ false :: Unary index) = savedIndex index w t := rfl
    simpa only [ht',hd,hsave,h₅',List.reverse_replicate,List.length_replicate] using
      run_transfer 9 6 (by decide) d
  exact (e₁.then (e₂.then (e₃.then (e₄.then e₅)))).weaken (by omega)

private def cleared (js : List CellReg) (r : CellRegisters) : CellRegisters :=
  fun j => if j ∈ js then [] else r j

private def clearAll : List CellReg → CellBlock
  | [] => CellBlock.halt true
  | j :: js => clear j >>>₁ clearAll js

private theorem run_clearAll (js : List CellReg) (r : CellRegisters) (B : Nat)
    (hB : ∀ j ∈ js, (r j).length ≤ B) :
    Run (clearAll js) r true (cleared js r) (js.length*(B+2)+1) := by
  induction js generalizing r with
  | nil =>
    have h : cleared [] r = r := by funext i; simp [cleared]
    simpa [clearAll,h] using run_halt true r
  | cons j js ih =>
    let s := set r j []
    have hs : ∀ i ∈ js, (s i).length ≤ B := by
      intro i hi
      by_cases hij : i = j
      · subst i; simp [s]
      · simpa [s,hij] using hB i (List.mem_cons_of_mem _ hi)
    have he : cleared js s = cleared (j::js) r := by
      funext i
      by_cases h : i = j
      · subst i; simp [cleared,s]
      · simp [cleared,s,h]
    have g := (run_clear j r).then (ih s hs)
    have h := hB j (List.mem_cons_self)
    simpa only [he,clearAll] using g.weaken (show _ ≤ (j::js).length*(B+2)+1 by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega)

private def restoreFrame : CellBlock := clearAll cellWork >>>₁ parse 6 9 >>>₁ parse 6 8

private theorem run_restoreFrame (r out : CellRegisters) (index w t B : Nat)
    (hF : WorkFrame (savedFrame r index w t) out B)
    (h₀ : r 0 = []) (h₁ : r 1 = []) (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (hi : r 6 = Unary index) (hw : r 8 = Unary w) (ht : r 9 = Unary t) :
    Run restoreFrame out true r (8*(B+2)+1+(2*t+4)+(2*w+4)) := by
  let s := savedFrame r index w t
  have hclear : cleared cellWork out = s := by
    funext j
    by_cases hj : j ∈ cellWork
    · have hempty : ∀ k ∈ cellWork, s k = [] := by
        intro k hk
        fin_cases k <;> simp_all [cellWork,s,savedFrame]
      simp [cleared,hj,hempty j hj]
    · simp [cleared,hj,hF.2 j hj,s]
  have e₁ : Run (clearAll cellWork) out true s (8*(B+2)+1) := by
    simpa only [hclear,show cellWork.length = 8 by rfl] using run_clearAll cellWork out B hF.1
  let u := set (set s 6 (Unary w ++ false :: Unary index)) 9 (Unary t)
  have e₂ : Run (parse 6 9) s true u (2*t+4) := by
    have h : s 9 = [] := by simp [s,savedFrame]
    simpa only [h,List.length_nil,Nat.zero_add,u] using
      run_parse 6 9 (by decide) s t (Unary w ++ false :: Unary index) (by simp [s,savedFrame,savedIndex])
  have e₃ : Run (parse 6 8) u true r (2*w+4) := by
    have h : u 8 = [] := by simp [u,s,savedFrame]
    have he : set (set u 6 (Unary index)) 8 (Unary w) = r := by
      funext j; fin_cases j <;> simp [u,s,savedFrame,hi,hw,ht]
    simpa only [h,List.length_nil,Nat.zero_add,he] using
      run_parse 6 8 (by decide) u w (Unary index) (by simp [u])
  exact (e₁.then (e₂.then e₃)).weaken (by omega)

def finiteCellEvaluator : CellBlock :=
  saveFrame >>>₁
  choose (divmod 0 7 1 5 >>>₁ classifyCell)
    (restoreFrame >>>₁ CellBlock.halt true) (restoreFrame >>>₁ CellBlock.halt false)

/-- The abstract register interface for a cell of the counted emitter. -/
theorem run_finiteCellEvaluator (r : CellRegisters) (m q t index w B : Nat)
    (hq : 0 < q) (hi : index < paddedOrder m q t * paddedOrder m q t)
    (h₀ : r 0 = []) (h₁ : r 1 = []) (h₂ : r 2 = []) (h₃ : r 3 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (h₆ : r 6 = Unary index) (h₇ : r 7 = Unary (paddedOrder m q t)) (h₈ : r 8 = Unary w)
    (h₉ : r 9 = Unary t) (hm : r 13 = Unary m) (hq' : r 14 = Unary q)
    (hN : paddedOrder m q t ≤ B) (hI : index ≤ B)
    (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B) (hO : polarityOrder q ≤ B)
    (hIdx : m*(index/paddedOrder m q t)+index%paddedOrder m q t ≤ B)
    (hW : w ≤ B) (hT : t ≤ B) (hData : (r 11).length ≤ B) :
    Run finiteCellEvaluator r (flatCellFromCounters m q t (r 11) index) r (800*(B+1)) := by
  let n := paddedOrder m q t
  let a := index/n
  let b := index%n
  let base := savedFrame r index w t
  let s := set base 0 (Unary index)
  let u := set (set s 0 (Unary b)) 1 (Unary a)
  have hn : 0 < n := by
    by_contra h
    have hn' : n = 0 := by omega
    change index < n*n at hi
    simp [hn'] at hi
  have ha : a ≤ B := (Nat.div_le_self index n).trans hI
  have hb : b ≤ B := (Nat.mod_le index n).trans hI
  have e₁ : Run saveFrame r true s (5*index+2*w+2*t+14) :=
    run_saveFrame r index w t h₀ h₅ h₆ h₈ h₉
  have e₂ : Run (divmod 0 7 1 5) s true u (18*index+8*n+10) := by
    simpa only [u,a,b,Nat.zero_add] using run_divmod_linear 0 7 1 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s index n 0 hn (by simp [s]) (by simpa [s,base,savedFrame,n] using h₇)
      (by simpa [s,base,savedFrame] using h₁) (by simpa [s,base,savedFrame] using h₅)
  have hbase : WorkBound base B := by
    intro j hj
    fin_cases j <;> simp_all [cellWork,base,savedFrame]
  have hf : WorkFrame base u B :=
    (((WorkFrame.refl hbase).unary 0 (by decide) _ hI).unary 0 (by decide) _ hb).unary 1 (by decide) _ ha
  have g := run_classifyCell u m q a b B hq (by simp [u]) (by simp [u])
    (by simpa [u,s,base,savedFrame] using hm) (by simpa [u,s,base,savedFrame] using hq')
    (by simpa [u,s,base,savedFrame] using h₂) (by simpa [u,s,base,savedFrame] using h₃)
    (by simpa [u,s,base,savedFrame] using h₄) (by simpa [u,s,base,savedFrame] using h₅)
    (by simp [u,s,base,savedFrame]) (by simp [u,s,base,savedFrame]) ha hb hQ hSq hO hIdx
    (by simpa [u,s,base,savedFrame] using hData) hf.1
  obtain ⟨out,eg,hg⟩ := g
  have hdata : u 11 = r 11 := by simp [u,s,base,savedFrame]
  let bit := cellFromCounters m q (r 11) a b
  have e₃ : Run (divmod 0 7 1 5 >>>₁ classifyCell) s bit out (18*index+8*n+10+730*(B+1)) :=
    e₂.then (by simpa only [hdata,bit] using eg)
  have e₄ := run_restoreFrame r out index w t B (hf.trans hg) h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₈ h₉
  have e₅ : Run (if bit then restoreFrame >>>₁ CellBlock.halt true else restoreFrame >>>₁ CellBlock.halt false)
      out bit r (8*(B+2)+1+(2*t+4)+(2*w+4)+1) := by
    cases bit <;> exact e₄.then (run_halt _ r)
  have e := e₁.then (e₃.branch e₅)
  simpa only [finiteCellEvaluator,flatCellFromCounters,ite_eq_left hi,bit,a,b,n] using
    e.weaken (show _ ≤ 800*(B+1) by change n ≤ B at hN; omega)

end GraphDomination45946.MachinePadding
