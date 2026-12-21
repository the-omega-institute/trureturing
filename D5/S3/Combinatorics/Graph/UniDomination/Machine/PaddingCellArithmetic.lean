/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCellArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cell Arithmetic for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingSourceLookup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace GraphDomination45946.MachinePadding
open Complexity StackProgram
open Complexity.StackMachine (Registers set branch)

abbrev CellRegisters := Registers 14
abbrev CellReg := Fin 15

/-- An instruction block with an explicit encoding of its finite control. -/
structure CellBlock where
  {Label : Type}
  program : Program 14 Label
  encoding : Encoding Label

namespace CellBlock

def seq (a b : CellBlock) : CellBlock :=
  ⟨StackProgram.seq a.program b.program, a.encoding.sum b.encoding⟩

def choose (a b c : CellBlock) : CellBlock :=
  ⟨StackControl.choose a.program
      (StackControl.widenLeft (B := c.Label) b.program)
      (StackControl.widenRight (A := b.Label) c.program),
    StackControl.chooseEncoding a.encoding (b.encoding.sum c.encoding)⟩

def loop (a : CellBlock) : CellBlock := ⟨StackProgram.loop a.program, a.encoding⟩

def counter (j : CellReg) (a : CellBlock) : CellBlock :=
  ⟨whileCounter j a.program, Encoding.bool.sum a.encoding⟩

def halt (b : Bool) : CellBlock := ⟨stop 14 b, Encoding.unit⟩
def push (j : CellReg) (b : Bool) : CellBlock := ⟨StackProgram.push j b, Encoding.bool⟩
def inc (j : CellReg) : CellBlock := push j true
def clear (j : CellReg) : CellBlock := ⟨StackWords.clear j, Encoding.bool⟩
def transfer (i j : CellReg) : CellBlock := ⟨StackWords.transfer i j, Encoding.fin 3⟩
def copy (i j s : CellReg) : CellBlock := ⟨StackWords.copy i j s, StackWords.copyMapEncoding⟩
def scatter (s i j : CellReg) : CellBlock := ⟨StackWords.scatter s i j false true, Encoding.fin 5⟩
def parse (i j : CellReg) : CellBlock := ⟨StackParse.readUnary i j, StackParse.readUnaryEncoding⟩
def lookup : CellBlock := ⟨sourceLookup, sourceLookupEncoding⟩

infixr:65 " >>>₁ " => CellBlock.seq

def Run (p : CellBlock) (r : CellRegisters) (b : Bool) (out : CellRegisters) (B : Nat) : Prop :=
  ∃ t ≤ B, Exec p.program p.program.start r t (b,out)

theorem Run.weaken {p : CellBlock} {r out : CellRegisters} {b : Bool} {B C : Nat}
    (h : Run p r b out B) (hBC : B ≤ C) : Run p r b out C := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht.trans hBC, e⟩

theorem Run.then {a b : CellBlock} {r s out : CellRegisters} {k : Bool} {A B : Nat}
    (h : Run a r true s A) (g : Run b s k out B) :
    Run (a >>>₁ b) r k out (A+B) := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨y, hy, f⟩ := g
  exact ⟨x+y, Nat.add_le_add hx hy, exec_seq _ _ e f⟩

theorem Run.branch {a yes no : CellBlock} {r s out : CellRegisters}
    {b c : Bool} {A B : Nat} (h : Run a r b s A)
    (g : Run (if b then yes else no) s c out B) :
    Run (choose a yes no) r c out (A+B) := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨y, hy, f⟩ := g
  refine ⟨x+y, Nat.add_le_add hx hy, ?_⟩
  cases b
  · exact StackControl.exec_choose a.program (StackControl.widenLeft yes.program)
      (StackControl.widenRight no.program) e (StackControl.exec_widenRight no.program f)
  · exact StackControl.exec_choose a.program (StackControl.widenLeft yes.program)
      (StackControl.widenRight no.program) e (StackControl.exec_widenLeft yes.program f)

theorem Run.onTrue {a yes no : CellBlock} {r s out : CellRegisters} {c : Bool} {A B : Nat}
    (h : Run a r true s A) (g : Run yes s c out B) :
    Run (choose a yes no) r c out (A+B) := h.branch g

theorem Run.onFalse {a yes no : CellBlock} {r s out : CellRegisters} {c : Bool} {A B : Nat}
    (h : Run a r false s A) (g : Run no s c out B) :
    Run (choose a yes no) r c out (A+B) := h.branch g

theorem Run.loopDone {a : CellBlock} {r s : CellRegisters} {A : Nat}
    (h : Run a r false s A) : Run a.loop r true s A := by
  obtain ⟨x, hx, e⟩ := h
  exact ⟨x, hx, exec_loop_exit _ e⟩

theorem Run.loopNext {a : CellBlock} {r s out : CellRegisters} {A B : Nat}
    (h : Run a r true s A) (g : Run a.loop s true out B) :
    Run a.loop r true out (A+B) := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨y, hy, f⟩ := g
  exact ⟨x+y, Nat.add_le_add hx hy, exec_loop_next _ e f⟩

theorem run_halt (b : Bool) (r : CellRegisters) : Run (halt b) r b r 1 :=
  ⟨1, le_rfl, exec_stop _ _ _⟩

theorem run_push (j : CellReg) (b : Bool) (r : CellRegisters) :
    Run (push j b) r true (set r j (b :: r j)) 2 :=
  ⟨2, le_rfl, exec_push _ _ _⟩

theorem run_inc (j : CellReg) (r : CellRegisters) (n : Nat) (h : r j = Unary n) :
    Run (inc j) r true (set r j (Unary (n+1))) 2 :=
  ⟨2, le_rfl, StackWords.exec_increment _ _ _ h⟩

theorem run_clear (j : CellReg) (r : CellRegisters) :
    Run (clear j) r true (set r j []) ((r j).length+2) :=
  ⟨_, le_rfl, StackWords.exec_clear _ _⟩

theorem run_copy (i j s : CellReg) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (r : CellRegisters) (hs : r s = []) :
    Run (copy i j s) r true (set r j (r i)) ((r j).length+5*(r i).length+6) :=
  ⟨_, le_rfl, StackWords.exec_copy i j s hij his hjs r hs⟩

theorem run_transfer (i j : CellReg) (hij : i ≠ j) (r : CellRegisters) :
    Run (transfer i j) r true (set (set r i []) j ((r i).reverse ++ r j))
      (2*(r i).length+2) :=
  ⟨_, le_rfl, StackWords.exec_transfer i j hij r⟩

theorem run_add (i j : CellReg) (hij : i ≠ j) (r : CellRegisters) (x y : Nat)
    (hi : r i = Unary x) (hj : r j = Unary y) :
    Run (transfer i j) r true (set (set r i []) j (Unary (x+y))) (2*x+2) := by
  simpa [hi, hj, List.replicate_append_replicate] using run_transfer i j hij r

theorem run_parse (i j : CellReg) (hij : i ≠ j) (r : CellRegisters) (n : Nat) (tail : Word)
    (h : r i = Unary n ++ false :: tail) :
    Run (parse i j) r true (set (set r i tail) j (Unary n)) ((r j).length+2*n+4) :=
  ⟨_, le_rfl, StackParse.exec_readUnary_encoded i j hij n tail r (by
    simpa [StackParse.writeNat_eq] using h)⟩

theorem run_lookup (r : CellRegisters) (i : Nat) (h₀ : r 0 = [])
    (h₁ : r 1 = []) (h₄ : r 4 = Unary i) :
    Run lookup r ((r 11)[i]?.getD false) r (6*(r 11).length+7*i+15) :=
  exec_sourceLookup r i h₀ h₁ h₄

private def emptyProgram (j : CellReg) : Program 14 (Fin 3) where
  start := 0
  code q := if q = 0 then .peek j 1 2 2 else .halt (q = 1)

def empty (j : CellReg) : CellBlock := ⟨emptyProgram j, Encoding.fin 2⟩

theorem run_empty (j : CellReg) (r : CellRegisters) :
    Run (empty j) r (decide (r j = [])) r 2 := by
  refine ⟨2, le_rfl, ?_⟩
  change Exec (emptyProgram j) 0 r 2 (decide (r j = []),r)
  cases h : r j with
  | nil => exact .next (q' := 1) (r' := r) (by simp [StackProgram.step,emptyProgram,h,branch]) (.halt (by simp [StackProgram.step,emptyProgram,h]))
  | cons b tail =>
    cases b <;> exact .next (q' := 2) (r' := r) (by simp [StackProgram.step,emptyProgram,h,branch]) (.halt (by simp [StackProgram.step,emptyProgram,h]))

theorem set_comm {r : CellRegisters} {a b : CellReg} {u v : Word} (h : a ≠ b) :
    set (set r a u) b v = set (set r b v) a u := by
  funext j
  by_cases ha : j = a
  · subst j; simp [h]
  · by_cases hb : j = b
    · subst j; simp [ha]
    · simp [ha,hb]

private def zipProgram (x y s : CellReg) : Program 14 (Fin 6) where
  start := 0
  code q := if q = 0 then .peek y 5 1 1
    else if q = 1 then .pop x 5 2 2
    else if q = 2 then .pop y 5 3 3
    else if q = 3 then .push s true 4
    else .halt (q = 4)

private def zipStep (x y s : CellReg) : CellBlock := ⟨zipProgram x y s, Encoding.fin 5⟩

private theorem zip_yzero (x y s : CellReg) (r : CellRegisters) (h : r y = []) :
    Run (zipStep x y s) r false r 3 := by
  refine ⟨2, by decide, ?_⟩
  change Exec (zipProgram x y s) 0 r 2 (false,r)
  exact .next (q' := 5) (r' := r) (by simp [StackProgram.step,zipProgram,zipStep,h,branch])
    (.halt (by simp [StackProgram.step,zipProgram,zipStep]))

private theorem zip_xzero (x y s : CellReg) (r : CellRegisters) (b : Nat)
    (hx : r x = []) (hy : r y = Unary (b+1)) :
    Run (zipStep x y s) r false r 3 := by
  have he : set r x [] = r := by rw [← hx, StackWords.set_unchanged]
  refine ⟨3, le_rfl, ?_⟩
  change Exec (zipProgram x y s) 0 r 3 (false,r)
  exact .next (q' := 1) (r' := r) (by simp [StackProgram.step,zipProgram,zipStep,hy,branch,List.replicate_succ])
    (.next (q' := 5) (r' := r) (by simp [StackProgram.step,zipProgram,zipStep,hx,branch,he])
      (.halt (by simp [StackProgram.step,zipProgram,zipStep])))

private theorem zip_succ (x y s : CellReg) (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s)
    (r : CellRegisters) (a b c : Nat)
    (hx : r x = Unary (a+1)) (hy : r y = Unary (b+1)) (hs : r s = Unary c) :
    Run (zipStep x y s) r true
      (set (set (set r x (Unary a)) y (Unary b)) s (Unary (c+1))) 5 := by
  refine ⟨5, le_rfl, ?_⟩
  change Exec (zipProgram x y s) 0 r 5 (true,_)
  exact .next (q' := 1) (r' := r) (by simp [StackProgram.step,zipProgram,zipStep,hy,branch,List.replicate_succ])
    (.next (q' := 2) (r' := set r x (Unary a))
      (by simp [StackProgram.step,zipProgram,zipStep,hx,branch,List.replicate_succ])
      (.next (q' := 3) (r' := set (set r x (Unary a)) y (Unary b))
        (by simp [StackProgram.step,zipProgram,zipStep,hy,branch,Ne.symm hxy,List.replicate_succ])
        (.next (q' := 4) (r' := set (set (set r x (Unary a)) y (Unary b)) s (Unary (c+1))) (by simp [StackProgram.step,zipProgram,zipStep,hs,Ne.symm hxs,Ne.symm hys,List.replicate_succ])
          (.halt (by simp [StackProgram.step,zipProgram,zipStep])))))

private theorem run_zip (x y s : CellReg) (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s)
    (r : CellRegisters) (a b c : Nat)
    (hx : r x = Unary a) (hy : r y = Unary b) (hs : r s = Unary c) :
    let k := min a b
    Run (zipStep x y s).loop r true
      (set (set (set r x (Unary (a-k))) y (Unary (b-k))) s (Unary (c+k))) (5*k+3) := by
  induction a generalizing b c r with
  | zero =>
    have e := if h : b = 0 then zip_yzero x y s r (by simpa [h] using hy)
      else zip_xzero x y s r (b-1) hx (by simpa [show b-1+1 = b by omega] using hy)
    simpa [← hx, ← hy, ← hs] using e.loopDone
  | succ a ih =>
    cases b with
    | zero =>
      have e := (zip_yzero x y s r hy).loopDone
      simpa [← hx, ← hy, ← hs] using e
    | succ b =>
      let r' := set (set (set r x (Unary a)) y (Unary b)) s (Unary (c+1))
      have e := zip_succ x y s hxy hxs hys r a b c hx hy hs
      have f := ih r' b (c+1) (by simp [r',hxy,hxs]) (by simp [r',hys]) (by simp [r'])
      have hout : ∀ u v w : Word,
          set (set (set r' x u) y v) s w = set (set (set r x u) y v) s w := by
        intro u v w
        funext j
        by_cases h₁ : j = s
        · subst j; simp
        · by_cases h₂ : j = y
          · subst j; simp [h₁]
          · by_cases h₃ : j = x
            · subst j; simp [h₁,h₂]
            · simp [r',h₁,h₂,h₃]
      have g := e.loopNext f
      dsimp only at g ⊢
      rw [hout] at g
      rw [Nat.succ_min_succ]
      have ha : a+1-(min a b+1) = a-min a b := by omega
      have hb : b+1-(min a b+1) = b-min a b := by omega
      have hc : c+(min a b+1) = c+1+min a b := by omega
      rw [ha,hb,hc]
      exact g.weaken (by omega)

/-- Compare two unary registers, optionally retaining the subtraction on success. -/
def compareSub (consume : Bool) (x y s : CellReg) : CellBlock :=
  (zipStep x y s).loop >>>₁
    choose (empty y)
      (if consume then transfer s y else scatter s x y)
      (scatter s x y >>>₁ halt false)

theorem run_compareSub (consume : Bool) (x y s : CellReg)
    (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s)
    (r : CellRegisters) (a b : Nat) (hx : r x = Unary a) (hy : r y = Unary b)
    (hs : r s = []) :
    Run (compareSub consume x y s) r (decide (b ≤ a))
      (if consume && decide (b ≤ a) then set r x (Unary (a-b)) else r) (8*min a b+8) := by
  let k := min a b
  let r' := set (set (set r x (Unary (a-k))) y (Unary (b-k))) s (Unary k)
  have he : Run (zipStep x y s).loop r true r' (5*k+3) := by
    simpa [k,r'] using run_zip x y s hxy hxs hys r a b 0 hx hy hs
  have hxs' : r' x = Unary (a-k) := by simp [r',hxy,hxs]
  have hys' : r' y = Unary (b-k) := by simp [r',hys]
  have hss' : r' s = Unary k := by simp [r']
  have restore :
      Run (scatter s x y) r' true r (3*k+2) := by
    have hxsum : k+(a-k) = a := Nat.add_sub_of_le (Nat.min_le_left _ _)
    have hysum : k+(b-k) = b := Nat.add_sub_of_le (Nat.min_le_right _ _)
    have hm : List.map (StackWords.mapBit false true) (Unary k) = Unary k := by
      simp [List.map_replicate,StackWords.mapBit]
    have hout : set (set (set r' s []) x (Unary a)) y (Unary b) = r := by
      funext j
      by_cases h₁ : j = y
      · subst j; simp [hy]
      · by_cases h₂ : j = x
        · subst j; simp [h₁,hx]
        · by_cases h₃ : j = s
          · subst j; simp [h₁,h₂,hs]
          · simp [r',h₁,h₂,h₃]
    refine ⟨_, le_rfl, ?_⟩
    simpa [scatter,StackWords.scatter,hxs',hys',hss',hm,hxsum,hysum,List.replicate_append_replicate,hout] using
      StackWords.exec_scatter s x y (Ne.symm hxs) (Ne.symm hys) hxy false true r'
  by_cases h : b ≤ a
  · have hk : k = b := Nat.min_eq_right h
    have ht : Run (empty y) r' true r' 2 := by simpa [hys',hk] using run_empty y r'
    cases consume
    · have e := he.then (ht.onTrue (no := scatter s x y >>>₁ halt false) restore)
      exact (by simpa [compareSub,h,k] using e.weaken (show _ ≤ 8*k+8 by omega))
    · have hr : Run (transfer s y) r' true (set r x (Unary (a-b))) (2*k+2) := by
        have hout : set (set r' s []) y (Unary b) = set r x (Unary (a-b)) := by
          funext j
          by_cases h₁ : j = y
          · subst j; simp [Ne.symm hxy,hy]
          · by_cases h₂ : j = s
            · subst j; simp [h₁, Ne.symm hxs, hs]
            · simp [r',h₁,h₂,hk]
        simpa [hk,hout] using run_add s y (Ne.symm hys) r' k (b-k) hss' hys'
      have e := he.then (ht.onTrue (no := scatter s x y >>>₁ halt false) hr)
      exact (by simpa [compareSub,h,k] using e.weaken (show _ ≤ 8*k+8 by omega))
  · have hk : k = a := Nat.min_eq_left (by omega)
    have hn : b-k ≠ 0 := by omega
    have ht : Run (empty y) r' false r' 2 := by
      simpa [hys',List.replicate_eq_nil_iff,hn] using run_empty y r'
    have e := ht.onFalse (yes := if consume then transfer s y else scatter s x y)
      (restore.then (run_halt false r))
    simpa [compareSub,h,k] using (he.then e).weaken (show _ ≤ 8*k+8 by omega)

def divmod (x y z s : CellReg) : CellBlock :=
  (choose (compareSub true x y s) (inc z) (halt false)).loop

theorem run_divmod (x y z s : CellReg) (hxy : x ≠ y) (hxz : x ≠ z) (hxs : x ≠ s)
    (hyz : y ≠ z) (hys : y ≠ s) (hzs : z ≠ s)
    (r : CellRegisters) (a b c : Nat) (hb : 0 < b)
    (hx : r x = Unary a) (hy : r y = Unary b) (hz : r z = Unary c) (hs : r s = []) :
    Run (divmod x y z s) r true (set (set r x (Unary (a%b))) z (Unary (c+a/b)))
      ((a/b+1)*(8*b+10)) := by
  induction a using Nat.strong_induction_on generalizing r c with
  | h a ih =>
    have he := run_compareSub true x y s hxy hxs hys r a b hx hy hs
    by_cases h : b ≤ a
    · let r' := set (set r x (Unary (a-b))) z (Unary (c+1))
      have ht : Run (compareSub true x y s) r true (set r x (Unary (a-b))) (8*b+8) := by
        simpa [h,Nat.min_eq_right h] using he
      have hi := run_inc z (set r x (Unary (a-b))) c (by simpa [Ne.symm hxz] using hz)
      have hg := ht.onTrue (no := halt false) hi
      have hf := ih (a-b) (by omega) r' (c+1)
        (by simp [r',hxz]) (by simpa [r',hyz,Ne.symm hxy] using hy)
        (by simp [r']) (by simpa [r',Ne.symm hxz,Ne.symm hxs,Ne.symm hzs] using hs)
      have hd : a/b = (a-b)/b+1 := Nat.div_eq_sub_div hb h
      have hm : a%b = (a-b)%b := Nat.mod_eq_sub_mod h
      have ht' : 8*b+8+2+((a-b)/b+1)*(8*b+10) = (a/b+1)*(8*b+10) := by
        rw [hd]; simp only [Nat.add_mul, Nat.one_mul]; omega
      have ho : set (set r' x (Unary ((a-b)%b))) z (Unary (c+1+(a-b)/b)) =
          set (set r x (Unary (a%b))) z (Unary (c+a/b)) := by
        rw [hm,hd,show c+1+(a-b)/b = c+((a-b)/b+1) by omega]
        funext j
        by_cases h₁ : j = z
        · subst j; simp
        · by_cases h₂ : j = x
          · subst j; simp [h₁]
          · simp [r',h₁,h₂]
      have hh := hg.loopNext hf
      simpa only [divmod,ht',ho] using hh
    · have ha : a < b := by omega
      have ht : Run (compareSub true x y s) r false r (8*a+8) := by
        simpa [h,Nat.min_eq_left (Nat.le_of_lt ha)] using he
      have ho : set (set r x (Unary (a%b))) z (Unary (c+a/b)) = r := by
        rw [Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha,Nat.add_zero,← hx,← hz]
        simp
      rw [ho, Nat.div_eq_of_lt ha]
      exact (ht.onFalse (yes := inc z) (run_halt false r)).loopDone.weaken (by omega)

/-- Repeated unary addition, consuming the count and accumulating in dst. -/
def mulAdd (base count dst tmp scratch : CellReg) : CellBlock :=
  counter count (copy base tmp scratch >>>₁ transfer tmp dst)

theorem run_mulAdd (base count dst tmp scratch : CellReg)
    (hbc : base ≠ count) (hbd : base ≠ dst) (hbt : base ≠ tmp) (hbs : base ≠ scratch)
    (hcd : count ≠ dst) (hct : count ≠ tmp) (hcs : count ≠ scratch)
    (hdt : dst ≠ tmp) (hds : dst ≠ scratch) (hts : tmp ≠ scratch)
    (r : CellRegisters) (a b c : Nat) (ha : r count = Unary a) (hb : r base = Unary b)
    (hc : r dst = Unary c) (ht : r tmp = []) (hs : r scratch = []) :
    Run (mulAdd base count dst tmp scratch) r true
      (set (set r count []) dst (Unary (c+a*b))) (a*(7*b+9)+2) := by
  induction a generalizing r c with
  | zero =>
    change r count = [] at ha
    rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add,← ha,StackWords.set_unchanged,
      ← hc,StackWords.set_unchanged]
    exact ⟨2, le_rfl, exec_whileCounter_done _ _ _ ha⟩
  | succ a ih =>
    let r₀ := set r count (Unary a)
    let r₁ := set (set r₀ tmp []) dst (Unary (b+c))
    have hcopy : Run (copy base tmp scratch) r₀ true (set r₀ tmp (Unary b)) (5*b+6) := by
      simpa [r₀,hbc,Ne.symm hct,hb,ht] using
        run_copy base tmp scratch hbt hbs hts r₀ (by simpa [r₀,Ne.symm hcs] using hs)
    have hadd := run_add tmp dst (Ne.symm hdt) (set r₀ tmp (Unary b)) b c
      (by simp) (by simp [r₀,hdt,Ne.symm hcd,hc])
    have hbody : Run (copy base tmp scratch >>>₁ transfer tmp dst) r₀ true r₁
        (5*b+6+(2*b+2)) := by simpa [r₁] using hcopy.then hadd
    have hr₁ : r₁ = set r₀ dst (Unary (b+c)) := by
      have h : r₀ tmp = [] := by simpa [r₀,Ne.symm hct] using ht
      simp [r₁, ← h]
    have hcount : r₁ count = Unary a := by simp [r₁,r₀,hcd,hct]
    have htmp : r₁ tmp = [] := by simp [r₁,Ne.symm hdt]
    have hbase : r₁ base = Unary b := by simpa [r₁,r₀,hbc,hbt,hbd] using hb
    have hscratch : r₁ scratch = [] := by
      simpa [r₁,r₀,Ne.symm hcs,Ne.symm hts,Ne.symm hds] using hs
    have hrest := ih r₁ (b+c) hcount hbase (by simp [r₁]) htmp hscratch
    obtain ⟨u,hu,he⟩ := hbody
    obtain ⟨v,hv,hf⟩ := hrest
    have hout : set (set r₁ count []) dst (Unary (b+c+a*b)) =
        set (set r count []) dst (Unary (c+(a+1)*b)) := by
      have hn : b+c+a*b = c+(a+1)*b := by rw [Nat.add_mul]; omega
      simp only [hn]
      funext j
      by_cases h₁ : j = dst
      · subst j; simp
      · by_cases h₂ : j = count
        · subst j; simp [h₁]
        · simp [hr₁,r₀,h₁,h₂]
    refine ⟨u+v+1, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [hout] at hf
      exact exec_whileCounter_next _ _ (by simpa [List.replicate_succ] using ha) he hf

end CellBlock
end GraphDomination45946.MachinePadding
