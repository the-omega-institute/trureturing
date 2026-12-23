/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCellBlocks
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cell Blocks for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingCellPolarity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace GraphDomination45946.MachinePadding
open Complexity StackProgram CellBlock
open Complexity.StackMachine (set)

def cellWork : List CellReg := [0,1,2,3,4,5,8,9]

def WorkBound (r : CellRegisters) (B : Nat) : Prop :=
  ∀ j ∈ cellWork, (r j).length ≤ B

def WorkFrame (r s : CellRegisters) (B : Nat) : Prop :=
  WorkBound s B ∧ ∀ j ∉ cellWork, s j = r j

theorem WorkFrame.refl {r : CellRegisters} {B : Nat} (h : WorkBound r B) :
    WorkFrame r r B := ⟨h, fun _ _ => rfl⟩

theorem WorkFrame.trans {r s t : CellRegisters} {B : Nat}
    (e : WorkFrame r s B) (f : WorkFrame s t B) : WorkFrame r t B :=
  ⟨f.1, fun j hj => (f.2 j hj).trans (e.2 j hj)⟩

theorem WorkFrame.write {r s : CellRegisters} {B : Nat} (h : WorkFrame r s B)
    (j : CellReg) (hj : j ∈ cellWork) (w : Word) (hw : w.length ≤ B) :
    WorkFrame r (set s j w) B := by
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases he : i = j
    · subst i; simpa using hw
    · simpa [he] using h.1 i hi
  · intro i hi
    have he : i ≠ j := fun e => hi (e.symm ▸ hj)
    simpa [he] using h.2 i hi

theorem WorkFrame.unary {r s : CellRegisters} {B : Nat} (h : WorkFrame r s B)
    (j : CellReg) (hj : j ∈ cellWork) (v : Nat) (hv : v ≤ B) :
    WorkFrame r (set s j (Unary v)) B :=
  h.write j hj _ (by simpa using hv)

theorem WorkFrame.clear {r s : CellRegisters} {B : Nat} (h : WorkFrame r s B)
    (j : CellReg) (hj : j ∈ cellWork) : WorkFrame r (set s j []) B :=
  h.write j hj _ (by simp)

def CellOutcome (p : CellBlock) (r : CellRegisters) (b : Bool) (B C : Nat) : Prop :=
  ∃ out, Run p r b out C ∧ WorkFrame r out B

namespace CellOutcome

theorem weaken {p : CellBlock} {r : CellRegisters} {b : Bool} {B C D : Nat}
    (h : CellOutcome p r b B C) (hCD : C ≤ D) : CellOutcome p r b B D := by
  obtain ⟨out,e,f⟩ := h
  exact ⟨out,e.weaken hCD,f⟩

theorem prepend {a p : CellBlock} {r s : CellRegisters} {b : Bool} {B C D : Nat}
    (h : Run a r true s C) (hF : WorkFrame r s B) (g : CellOutcome p s b B D) :
    CellOutcome (a >>>₁ p) r b B (C+D) := by
  obtain ⟨out,e,f⟩ := g
  exact ⟨out,h.then e,hF.trans f⟩

theorem onTrue {a yes no : CellBlock} {r s : CellRegisters} {b : Bool} {B C D : Nat}
    (h : Run a r true s C) (hF : WorkFrame r s B) (g : CellOutcome yes s b B D) :
    CellOutcome (choose a yes no) r b B (C+D) := by
  obtain ⟨out,e,f⟩ := g
  exact ⟨out,h.onTrue e,hF.trans f⟩

theorem onFalse {a yes no : CellBlock} {r s : CellRegisters} {b : Bool} {B C D : Nat}
    (h : Run a r false s C) (hF : WorkFrame r s B) (g : CellOutcome no s b B D) :
    CellOutcome (choose a yes no) r b B (C+D) := by
  obtain ⟨out,e,f⟩ := g
  exact ⟨out,h.onFalse e,hF.trans f⟩

theorem halt (r : CellRegisters) (b : Bool) {B : Nat} (h : WorkBound r B) :
    CellOutcome (CellBlock.halt b) r b B 1 := ⟨r,run_halt b r,.refl h⟩

end CellOutcome

/-- Read the source matrix at m*row+column using the existing offset lookup. -/
def sourceCell : CellBlock :=
  mulAdd 13 1 4 2 5 >>>₁ transfer 0 4 >>>₁ lookup

theorem run_sourceCell (r : CellRegisters) (m a b B : Nat)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hm : r 13 = Unary m)
    (h₂ : r 2 = []) (h₄ : r 4 = []) (h₅ : r 5 = [])
    (hA : a ≤ B) (hIdx : m*a+b ≤ B) (hData : (r 11).length ≤ B)
    (hF : WorkBound r B) :
    CellOutcome sourceCell r ((r 11)[m*a+b]?.getD false) B (30*(B+1)) := by
  let s := set (set r 1 []) 4 (Unary (a*m))
  let u := set (set s 0 []) 4 (Unary (m*a+b))
  have e := run_mulAdd 13 1 4 2 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r a m 0 ha hm h₄ h₂ h₅
  have e₁ : Run (mulAdd 13 1 4 2 5) r true s (a*(7*m+9)+2) := by
    simpa [s] using e
  have e₂ : Run (transfer 0 4) s true u (2*b+2) := by
    simpa [u, Nat.add_comm, Nat.mul_comm] using
      run_add 0 4 (by decide) s b (a*m) (by simpa [s] using hb) (by simp [s])
  have e₃ : Run lookup u ((r 11)[m*a+b]?.getD false) u (6*(r 11).length+7*(m*a+b)+15) := by
    simpa [u,s] using run_lookup u (m*a+b) (by simp [u]) (by simp [u,s]) (by simp [u])
  have hAM : a*m ≤ B := by rw [Nat.mul_comm]; omega
  refine ⟨u, (e₁.then (e₂.then e₃)).weaken ?_, ?_⟩
  · rw [show a*(7*m+9) = 7*(a*m)+9*a by ring]
    rw [Nat.mul_comm a m]
    omega
  · exact (((WorkFrame.refl hF).clear 1 (by decide)).unary 4 (by decide) _ hAM).clear
      0 (by decide) |>.unary 4 (by decide) _ hIdx

/-- Decide the dot product modulo q after excluding the diagonal. -/
def dotResidue : CellBlock := dotCounter >>>₁ divmod 3 14 4 9 >>>₁ empty 3

theorem run_dotResidue (r : CellRegisters) (a b q B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = Unary (q*q)) (h₃ : r 3 = [])
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hF : WorkBound r B) :
    CellOutcome dotResidue r (decide (pointDotAt q a b % q = 0)) B (630*(B+1)) := by
  let v := pointDotAt q a b
  let s := set r 3 (Unary v)
  let u := set (set s 3 (Unary (v%q))) 4 (Unary (v/q))
  have hSq' : (q+1)^2 ≤ B := by omega
  have e₁ : Run dotCounter r true s (600*(B+1)) :=
    run_dotCounter r a b q B hq ha hb hq' h₂ h₃ h₄ h₅ h₈ h₉ hA hB hQ hSq'
  have e₂ : Run (divmod 3 14 4 9) s true u (18*v+8*q+10) := by
    simpa only [u,Nat.zero_add] using run_divmod_linear 3 14 4 9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s v q 0 hq (by simp [s]) (by simpa [s] using hq') (by simpa [s] using h₄)
      (by simpa [s] using h₉)
  have e₃ : Run (empty 3) u (decide (v%q=0)) u 2 := by
    simpa [u,List.replicate_eq_nil_iff] using run_empty 3 u
  have hV : v ≤ B := (pointDotAt_le q a b).trans hSq
  have hmod := Nat.mod_le v q
  have hdiv := Nat.div_le_self v q
  refine ⟨u, (e₁.then (e₂.then e₃)).weaken (by omega), ?_⟩
  exact (((WorkFrame.refl hF).unary 3 (by decide) _ hV).unary 3 (by decide) _
    (hmod.trans hV)).unary 4 (by decide) _ (hdiv.trans hV)

def offDiagonal : CellBlock :=
  choose (compareSub false 1 0 9)
    (choose (compareSub false 0 1 9) (CellBlock.halt false) dotResidue)
    dotResidue

theorem run_offDiagonal (r : CellRegisters) (a b q B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = Unary (q*q)) (h₃ : r 3 = [])
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hF : WorkBound r B) :
    CellOutcome offDiagonal r
      (decide (a ≠ b) && decide (pointDotAt q a b % q = 0)) B (650*(B+1)) := by
  have e := run_dotResidue r a b q B hq ha hb hq' h₂ h₃ h₄ h₅ h₈ h₉ hA hB hQ hSq hF
  have e₁ : Run (compareSub false 1 0 9) r (decide (b≤a)) r (8*min a b+8) := by
    simpa using run_compareSub false 1 0 9 (by decide) (by decide) (by decide) r a b ha hb h₉
  have e₂ : Run (compareSub false 0 1 9) r (decide (a≤b)) r (8*min b a+8) := by
    simpa using run_compareSub false 0 1 9 (by decide) (by decide) (by decide) r b a hb ha h₉
  have h₁ := Nat.min_le_left a b
  have h₂' := Nat.min_le_left b a
  by_cases hab : b ≤ a
  · simp only [hab,decide_true] at e₁
    by_cases hba : a ≤ b
    · simp only [hba,decide_true] at e₂
      have h : a=b := by omega
      have g := CellOutcome.onTrue (no := dotResidue) e₂ (.refl hF) (CellOutcome.halt r false hF)
      have g' := CellOutcome.onTrue (no := dotResidue) e₁ (.refl hF) g
      simpa [offDiagonal,h] using g'.weaken (show _ ≤ 650*(B+1) by omega)
    · simp only [hba,decide_false] at e₂
      have h : a ≠ b := by omega
      have g := CellOutcome.onFalse (yes := CellBlock.halt false) e₂ (.refl hF) e
      have g' := CellOutcome.onTrue (no := dotResidue) e₁ (.refl hF) g
      simpa [offDiagonal,h] using g'.weaken (show _ ≤ 650*(B+1) by omega)
  · simp only [hab,decide_false] at e₁
    have h : a ≠ b := by omega
    have g := CellOutcome.onFalse (yes := choose (compareSub false 0 1 9) (CellBlock.halt false) dotResidue)
      e₁ (.refl hF) e
    simpa [offDiagonal,h] using g.weaken (show _ ≤ 650*(B+1) by omega)

/-- Prepare q squared in register 2 and the polarity block length in 4. -/
def polarityLimit : CellBlock :=
  copy 14 2 9 >>>₁ mulAdd 14 2 3 8 9 >>>₁ transfer 3 2 >>>₁
  copy 2 4 9 >>>₁ copy 14 5 9 >>>₁ transfer 5 4 >>>₁ inc 4

theorem run_polarityLimit (r : CellRegisters) (q B : Nat)
    (hq : r 14 = Unary q) (h₂ : r 2 = []) (h₃ : r 3 = [])
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hO : polarityOrder q ≤ B) :
    Run polarityLimit r true
      (set (set r 2 (Unary (q*q))) 4 (Unary (polarityOrder q))) (40*(B+1)) := by
  let s := set r 2 (Unary q)
  let u := set (set s 2 []) 3 (Unary (q*q))
  let v := set r 2 (Unary (q*q))
  let w := set v 4 (Unary (q*q))
  let x := set w 5 (Unary q)
  let y := set v 4 (Unary (q+q*q))
  have e₁ : Run (copy 14 2 9) r true s (5*q+6) := by
    simpa [s,hq,h₂] using run_copy 14 2 9 (by decide) (by decide) (by decide) r h₉
  have e₂ : Run (mulAdd 14 2 3 8 9) s true u (q*(7*q+9)+2) := by
    simpa [u] using run_mulAdd 14 2 3 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s q q 0 (by simp [s]) (by simpa [s] using hq) (by simpa [s] using h₃)
      (by simpa [s] using h₈) (by simpa [s] using h₉)
  have hu : set (set u 3 []) 2 (Unary (q*q+0)) = v := by
    funext j; fin_cases j <;> simp [u,s,v,h₃]
  have e₃ : Run (transfer 3 2) u true v (2*(q*q)+2) := by
    simpa only [hu] using run_add 3 2 (by decide) u (q*q) 0 (by simp [u]) (by simp [u])
  have e₄ : Run (copy 2 4 9) v true w (5*(q*q)+6) := by
    simpa [v,w,h₄] using run_copy 2 4 9 (by decide) (by decide) (by decide) v
      (by simpa [v] using h₉)
  have e₅ : Run (copy 14 5 9) w true x (5*q+6) := by
    simpa [v,w,x,hq,h₅] using run_copy 14 5 9 (by decide) (by decide) (by decide) w
      (by simpa [w,v] using h₉)
  have hx : set (set x 5 []) 4 (Unary (q+q*q)) = y := by
    funext j; fin_cases j <;> simp [x,w,v,y,h₅]
  have e₆ : Run (transfer 5 4) x true y (2*q+2) := by
    simpa only [hx] using run_add 5 4 (by decide) x q (q*q) (by simp [x]) (by simp [x,w])
  have e₇ := run_inc 4 y (q+q*q) (by simp [y])
  have hO' : q*q+q+1 ≤ B := by simpa [polarityOrder,pow_two] using hO
  have e := e₁.then (e₂.then (e₃.then (e₄.then (e₅.then (e₆.then e₇)))))
  have hcost : 5*q+6+(q*(7*q+9)+2+(2*(q*q)+2+(5*(q*q)+6+(5*q+6+(2*q+2+2))))) ≤ 40*(B+1) := by
    rw [show q*(7*q+9) = 7*(q*q)+9*q by ring]
    omega
  simpa [polarityLimit,y,v,polarityOrder,pow_two,Nat.add_comm q (q*q)] using e.weaken hcost

private def withinPolarity : CellBlock :=
  let finish := clear 4 >>>₁ offDiagonal
  choose (compareSub false 1 4 9) (CellBlock.halt false)
    (choose (compareSub false 0 4 9) (CellBlock.halt false) finish)

private theorem run_withinPolarity (r : CellRegisters) (a b q B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = Unary (q*q)) (h₃ : r 3 = [])
    (h₄ : r 4 = Unary (polarityOrder q)) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hO : polarityOrder q ≤ B) (hF : WorkBound r B) :
    CellOutcome withinPolarity r
      (if a < polarityOrder q ∧ b < polarityOrder q then
        decide (a ≠ b) && decide (pointDotAt q a b % q = 0) else false) B (670*(B+1)) := by
  let O := polarityOrder q
  have e₁ : Run (compareSub false 1 4 9) r (decide (O≤a)) r (8*min a O+8) := by
    simpa using run_compareSub false 1 4 9 (by decide) (by decide) (by decide) r a O ha h₄ h₉
  have e₂ : Run (compareSub false 0 4 9) r (decide (O≤b)) r (8*min b O+8) := by
    simpa using run_compareSub false 0 4 9 (by decide) (by decide) (by decide) r b O hb h₄ h₉
  have hminA := Nat.min_le_left a O
  have hminB := Nat.min_le_left b O
  have e₀ := CellOutcome.halt r false hF
  by_cases hA' : O ≤ a
  · simp only [hA',decide_true] at e₁
    have h : ¬a < polarityOrder q := by omega
    have e := CellOutcome.onTrue
      (no := choose (compareSub false 0 4 9) (CellBlock.halt false) (clear 4 >>>₁ offDiagonal))
      e₁ (.refl hF) e₀
    simpa [withinPolarity,h] using e.weaken (show _ ≤ 670*(B+1) by omega)
  · have ha' : a < polarityOrder q := by omega
    simp only [hA',decide_false] at e₁
    by_cases hB' : O ≤ b
    · have h : ¬b < polarityOrder q := by omega
      simp only [hB',decide_true] at e₂
      have e := CellOutcome.onTrue (no := clear 4 >>>₁ offDiagonal) e₂ (.refl hF) e₀
      have f := CellOutcome.onFalse (yes := CellBlock.halt false) e₁ (.refl hF) e
      simpa [withinPolarity,h] using f.weaken (show _ ≤ 670*(B+1) by omega)
    · have hb' : b < polarityOrder q := by omega
      simp only [hB',decide_false] at e₂
      let s := set r 4 []
      have hc : Run (clear 4) r true s (O+2) := by simpa [h₄,s,O] using run_clear 4 r
      have hf : WorkFrame r s B := (WorkFrame.refl hF).clear 4 (by decide)
      have e := run_offDiagonal s a b q B hq (by simpa [s] using ha)
        (by simpa [s] using hb) (by simpa [s] using hq') (by simpa [s] using h₂)
        (by simpa [s] using h₃) (by simp [s]) (by simpa [s] using h₅)
        (by simpa [s] using h₈) (by simpa [s] using h₉) hA hB hQ hSq hf.1
      have f := CellOutcome.onFalse (yes := CellBlock.halt false) e₂ (.refl hF)
        (CellOutcome.prepend hc hf e)
      have g := CellOutcome.onFalse (yes := CellBlock.halt false) e₁ (.refl hF) f
      simpa [withinPolarity,ha',hb'] using g.weaken (show _ ≤ 670*(B+1) by omega)

def polarityCellBlock : CellBlock := polarityLimit >>>₁ withinPolarity

theorem run_polarityCellBlock (r : CellRegisters) (a b q B : Nat) (hq : 0 < q)
    (ha : r 1 = Unary a) (hb : r 0 = Unary b) (hq' : r 14 = Unary q)
    (h₂ : r 2 = []) (h₃ : r 3 = [])
    (h₄ : r 4 = []) (h₅ : r 5 = []) (h₈ : r 8 = []) (h₉ : r 9 = [])
    (hA : a ≤ B) (hB : b ≤ B) (hQ : q+1 ≤ B) (hSq : 3*(q+1)^2 ≤ B)
    (hO : polarityOrder q ≤ B) (hF : WorkBound r B) :
    CellOutcome polarityCellBlock r
      (if a < polarityOrder q ∧ b < polarityOrder q then
        decide (a ≠ b) && decide (pointDotAt q a b % q = 0) else false) B (710*(B+1)) := by
  let s := set (set r 2 (Unary (q*q))) 4 (Unary (polarityOrder q))
  have e := run_polarityLimit r q B hq' h₂ h₃ h₄ h₅ h₈ h₉ hO
  have hq₂ : q*q ≤ B := by
    have h : q*q+q+1 ≤ B := by simpa [polarityOrder,pow_two] using hO
    omega
  have hf : WorkFrame r s B :=
    ((WorkFrame.refl hF).unary 2 (by decide) _ hq₂).unary 4 (by decide) _ hO
  have g := run_withinPolarity s a b q B hq (by simpa [s] using ha)
    (by simpa [s] using hb) (by simpa [s] using hq') (by simp [s])
    (by simpa [s] using h₃) (by simp [s]) (by simpa [s] using h₅)
    (by simpa [s] using h₈) (by simpa [s] using h₉) hA hB hQ hSq hO hf.1
  exact (CellOutcome.prepend e hf g).weaken (by omega)

end GraphDomination45946.MachinePadding
