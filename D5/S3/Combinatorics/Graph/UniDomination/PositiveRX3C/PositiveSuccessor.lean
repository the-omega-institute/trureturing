/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveSuccessor
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Successor for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddresses

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula)
open Block

def tagged (a : Option Nat) : Word := Unary (a.elim 0 (· + 1))

def update (test : Bool) (i : Nat) (old : Option Nat) : Option Nat :=
  if test then some i else old

def candidate (j : Reg) : Block := copy 5 j 23 >>>₂ push j true

theorem run_candidate (r : State) (j : Reg) (h5j : 5 ≠ j) (hj : j ≠ 23)
    (i : Nat) (h5 : r 5 = Unary i) (hs : r 23 = []) :
    Run (candidate j) r true (set r j (tagged (some i))) ((r j).length+5*i+8) := by
  let s := set r j (Unary i)
  have e := run_copy r 5 j 23 h5j (by decide) hj hs
  rw [h5,List.length_replicate] at e
  have f := run_push s j true
  have hf : set s j (true :: s j) = set r j (tagged (some i)) := by
    simp [s,tagged,List.replicate_succ]
  rw [hf] at f
  exact (e.then f).weaken (by omega)

def orderTest : Block := compare args![1,5,24,30,31]

def recordMatch : Block :=
  candidate 3 >>>₂ choose orderTest (halt true) (candidate 4)

def labelTest : Block := equalTest args![19,2,24,30,31] args![2,19,24,30,31]

def scanStep : Block :=
  copy 5 15 23 >>>₂ normalizeLabel >>>₂
    choose labelTest recordMatch (halt true) >>>₂ clear 19

def scanState (r : State) (i : Nat) (first later : Option Nat) : State :=
  set (set (set r 5 (Unary i)) 3 (tagged first)) 4 (tagged later)

theorem labelAt_bound (g : Formula) (b i : Nat)
    (hg : g.length ≤ b) (hb : PositiveExactOne.Below g (b+1))
    (hi : i < slotCount g) : labelAt g b i ≤ 10*(b+1) := by
  let s : Fin (((g.length+1)*5)*3) := ⟨i, by unfold slotCount at hi; omega⟩
  have he := label_read g b hb s
  have hn := (Positive.normalizedLabelNumber g.length (b+1)
    (Positive.slotLabel (Positive.normalize (indexed g b)) s)).isLt
  rw [he] at hn
  change labelAt g b i < _ at hn
  omega

def stepCost (b : Nat) := labelCost b + 700*(b+1)

theorem stepCost_polynomial : PolynomialBound stepCost :=
  labelCost_polynomial.add ((PolynomialBound.constant 700).mul
    (PolynomialBound.identity.add (PolynomialBound.constant 1)))

theorem run_scanStep (r : State) (g : Formula) (bound src i : Nat)
    (first later : Option Nat)
    (hf : LabelFrame r g bound) (hb : PositiveExactOne.Below g (bound+1))
    (hg : g.length ≤ bound) (_hsrc : src < slotCount g) (hi : i < slotCount g)
    (hs : r 1 = Unary src) (ht : r 2 = Unary (labelAt g bound src))
    (h15 : r 15 = []) (h19 : r 19 = []) (h₁ : (tagged first).length ≤ slotCount g)
    (h₂ : (tagged later).length ≤ slotCount g) :
    Run scanStep (scanState r i first later) true
      (scanState r i (update (matchLabel g bound src i) i first)
        (update (matchLater g bound src i) i later)) (stepCost bound) := by
  let a := scanState r i first later
  let p := set a 15 (Unary i)
  let s := set (set a 15 []) 19 (Unary (labelAt g bound i))
  have hcopy : Run (copy 5 15 23) a true p ((a 15).length+5*i+6) := by
    simpa [a,p,scanState] using run_copy a 5 15 23 (by decide) (by decide) (by decide)
      (by simp [a,scanState,hf.scratch23])
  have hp : LabelFrame p g bound := by
    constructor <;> simp [p,a,scanState,hf.data,hf.clauses,hf.upper,hf.bodyBound,
      hf.scratch16,hf.scratch17,hf.scratch18,hf.scratch20,hf.scratch21,hf.scratch22,
      hf.scratch23,hf.scratch24,hf.scratch25]
  have en : Run normalizeLabel p true s (labelCost bound) := by
    have e := run_normalizeLabel p g bound i hp (by simp [p]) hi (by simp [p,a,scanState,h19])
    simpa [p,s] using e
  let x := labelAt g bound i
  let y := labelAt g bound src
  have hxb := labelAt_bound g bound i hg hb hi
  have et : Run labelTest s (decide (x = y)) s (16*min x y+17) := by
    exact run_equalTest args![19,2,24,30,31] args![2,19,24,30,31] s x y
      (by change s 19 = _; simp [s,x]) (by change s 2 = _; simp [s,a,scanState,y,ht])
      (by change s 24 = _; simp [s,a,scanState,hf.scratch24]) rfl rfl rfl
  have hv := Nat.min_le_left x y
  have hiB : i < 15*(bound+1) := by unfold slotCount at hi; omega
  have hbudget : slotCount g ≤ 15*(bound+1) := by unfold slotCount; omega
  have hcl : ∀ f l,
      set (set (set (scanState r i f l) 15 []) 19 (Unary x)) 19 [] =
        set (scanState r i f l) 15 [] := by
    intro f l
    have hh : (set (scanState r i f l) 15 []) 19 = [] := by simp [scanState,h19]
    rw [StackWords.set_overwrite]
    exact hh ▸ StackWords.set_unchanged _ _
  by_cases he : x = y
  · have hmatch : matchLabel g bound src i = true := by simpa [matchLabel,x,y] using he
    rw [decide_eq_true he] at et
    let u := set s 3 (tagged (some i))
    have e₁ := run_candidate s 3 (by decide) (by decide) i (by simp [s,a,scanState])
      (by simp [s,a,scanState,hf.scratch23])
    change Run _ _ true u _ at e₁
    have e₂ : Run orderTest u (decide (i ≤ src)) u (8*min src i+8) := by
      exact run_compare args![1,5,24,30,31] u src i (by change u 1 = _; simp [u,s,a,scanState,hs])
        (by change u 5 = _; simp [u,s,a,scanState])
        (by change u 24 = _; simp [u,s,a,scanState,hf.scratch24])
    have hmin := Nat.min_le_right src i
    have hu : u = set (set (scanState r i (some i) later) 15 []) 19 (Unary x) := by
      funext j
      by_cases h3 : j = 3 <;> by_cases h4 : j = 4 <;> by_cases h15 : j = 15 <;>
        by_cases h19' : j = 19 <;> simp [u,s,a,scanState,x,h3,h4,h15,h19',StackMachine.set]
    by_cases hn : i ≤ src
    · have hmatch' : matchLater g bound src i = false := by
        simp [matchLater,hmatch,show ¬ src < i by omega]
      rw [decide_eq_true hn] at e₂
      have er := e₁.then (e₂.onTrue (b := candidate 4) (run_halt u true))
      have e₃ := run_clear u 19

      have eo : set (scanState r i (some i) later) 15 [] = scanState r i (some i) later := by
        have he : (scanState r i (some i) later) 15 = [] := by simp [scanState,h15]
        exact he ▸ StackWords.set_unchanged _ _
      have hout : set u 19 [] = scanState r i (some i) later :=
        (congrArg (fun r => set r 19 []) hu).trans ((hcl _ _).trans eo)
      rw [hout] at e₃
      simp only [hmatch,hmatch',update,ite_true,Bool.false_eq_true,ite_false]
      have e := hcopy.then (en.then ((et.onTrue (b := halt true) er).then e₃))
      have hm₁ : (s 3).length ≤ slotCount g := by simpa [s,a,scanState] using h₁
      have hm₂ : (a 15).length = 0 := by simp [a,scanState,h15]
      have hm₃ : (u 19).length = x := by simp [u,s,x]
      rw [hm₂] at e
      refine (show Run scanStep a true _ _ from e).weaken ?_
      unfold stepCost
      rw [hm₃]
      omega
    · have hmatch' : matchLater g bound src i = true := by
        simp [matchLater,hmatch,show src < i by omega]
      rw [decide_eq_false hn] at e₂
      let v := set u 4 (tagged (some i))
      have e₃ := run_candidate u 4 (by decide) (by decide) i (by simp [u,s,a,scanState])
        (by simp [u,s,a,scanState,hf.scratch23])
      change Run _ _ true v _ at e₃
      have ev : v = set (set (scanState r i (some i) (some i)) 15 []) 19 (Unary x) := by
        funext j
        by_cases h4 : j = 4 <;> simp [v,hu,scanState,h4,StackMachine.set]
      have e₄ := run_clear v 19

      have eo : set (scanState r i (some i) (some i)) 15 [] = scanState r i (some i) (some i) := by
        have he : (scanState r i (some i) (some i)) 15 = [] := by simp [scanState,h15]
        exact he ▸ StackWords.set_unchanged _ _
      have hout : set v 19 [] = scanState r i (some i) (some i) :=
        (congrArg (fun r => set r 19 []) ev).trans ((hcl _ _).trans eo)
      rw [hout] at e₄
      simp only [hmatch,hmatch',update,ite_true]
      have er := e₁.then (e₂.onFalse (a := halt true) e₃)
      have e := hcopy.then (en.then ((et.onTrue (b := halt true) er).then e₄))
      have hm₁ : (s 3).length ≤ slotCount g := by simpa [s,a,scanState] using h₁
      have hm₂ : (a 15).length = 0 := by simp [a,scanState,h15]
      have hm₃ : (v 19).length = x := by simp [v,u,s,x]
      have hm₄ : (u 4).length ≤ slotCount g := by simpa [u,s,a,scanState] using h₂
      rw [hm₂] at e
      refine (show Run scanStep a true _ _ from e).weaken ?_
      unfold stepCost
      rw [hm₃]
      omega
  · have hmatch : matchLabel g bound src i = false := by simpa [matchLabel,x,y] using he
    have hmatch' : matchLater g bound src i = false := by simp [matchLater,hmatch]
    rw [decide_eq_false he] at et
    have e₁ := et.onFalse (a := recordMatch) (run_halt s true)
    have e₂ := run_clear s 19
    have eh : set s 19 [] = a := by
      have hr₁ : a 15 = [] := by simp [a,scanState,h15]
      have hr₂ : a 19 = [] := by simp [a,scanState,h19]
      change set (set (set a 15 []) 19 (Unary _)) 19 [] = a
      have e₁ : set a 15 [] = a := hr₁ ▸ StackWords.set_unchanged _ _
      have e₂ : set a 19 [] = a := hr₂ ▸ StackWords.set_unchanged _ _
      rw [StackWords.set_overwrite,e₁,e₂]
    rw [eh] at e₂
    simp only [hmatch,hmatch',update,Bool.false_eq_true,ite_false]
    have e := hcopy.then (en.then (e₁.then e₂))
    have hm₂ : (a 15).length = 0 := by simp [a,scanState,h15]
    have hm₃ : (s 19).length = x := by simp [s,x]
    rw [hm₂] at e
    refine (show Run scanStep a true _ _ from e).weaken ?_
    unfold stepCost
    rw [hm₃]
    omega

theorem tagged_update_bound (test : Bool) (i n : Nat) (old : Option Nat)
    (hi : i < n) (ho : (tagged old).length ≤ n) :
    (tagged (update test i old)).length ≤ n := by
  cases test <;> simp_all [tagged,update]

theorem least_update (test : Nat → Bool) (i : Nat) (old : Option Nat) :
    (least test i).or (update (test i) i old) = (least test (i+1)).or old := by
  rw [least]
  cases ht : test i <;> cases hl : least test i <;> simp [ht,hl,update]

def scan : Block := counter 5 scanStep

theorem run_scan (r : State) (g : Formula) (bound src count : Nat) (first later : Option Nat)
    (hf : LabelFrame r g bound) (hb : PositiveExactOne.Below g (bound+1))
    (hg : g.length ≤ bound) (hsrc : src < slotCount g) (hi : count ≤ slotCount g)
    (hs : r 1 = Unary src) (ht : r 2 = Unary (labelAt g bound src))
    (h15 : r 15 = []) (h19 : r 19 = []) (h₁ : (tagged first).length ≤ slotCount g)
    (h₂ : (tagged later).length ≤ slotCount g) :
    Run scan (scanState r count first later) true
      (scanState r 0 ((least (matchLabel g bound src) count).or first)
        ((least (matchLater g bound src) count).or later))
      (count*(stepCost bound+1)+2) := by
  induction count generalizing first later with
  | zero =>
    simpa [scan,least] using run_counter_done 5 scanStep (scanState r 0 first later) rfl
  | succ i ih =>
    let a := scanState r (i+1) first later
    have ha : a 5 = true :: Unary i := by simp [a,scanState,List.replicate_succ]
    have he : set a 5 (Unary i) = scanState r i first later := by
      funext j
      by_cases ha : j = 3 <;> by_cases hb : j = 4 <;> by_cases hc : j = 5 <;>
        simp_all [a,scanState,StackMachine.set]
    have hib : i < slotCount g := by omega
    have e := run_scanStep r g bound src i first later hf hb hg hsrc hib hs ht h15 h19 h₁ h₂
    rw [← he] at e
    have f := ih (update (matchLabel g bound src i) i first)
      (update (matchLater g bound src i) i later) (by omega)
      (tagged_update_bound _ _ _ _ hib h₁) (tagged_update_bound _ _ _ _ hib h₂)
    simp only [least_update] at f
    have en := e.counter_next ha f
    exact en.weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)

def chooseCandidate : Block :=
  choose (empty 4) (halt true) (copy 4 3 23) >>>₂ drop 3 >>>₂ clear 4 >>>₂ clear 2

theorem run_chooseCandidate (r : State) (a b : Option Nat) (bound : Nat)
    (h3 : r 3 = tagged a) (h4 : r 4 = tagged b) (hs : r 23 = [])
    (ha : (tagged a).length ≤ bound) (hb : (tagged b).length ≤ bound)
    (h2 : (r 2).length ≤ 10*bound) :
    Run chooseCandidate r true
      (set (set (set r 3 (Unary ((b.or a).getD 0))) 4 []) 2 []) (17*bound+20) := by
  have hDrop (x : Option Nat) : (tagged x).tail = Unary (x.getD 0) := by
    cases x <;> simp [tagged,List.replicate_succ]
  let y := set r 3 (tagged (b.or a))
  have ey : Run (choose (empty 4) (halt true) (copy 4 3 23)) r true y (6*bound+8) := by
    have e := run_empty r 4
    cases b with
    | none =>
      have h : r 4 = [] := h4
      rw [decide_eq_true h] at e
      have eq : y = r := by simp [y,← h3]
      rw [eq]
      exact (e.onTrue (b := copy 4 3 23) (run_halt r true)).weaken (by omega)
    | some n =>
      have h : r 4 ≠ [] := by simp [h4,tagged]
      rw [decide_eq_false h] at e
      have ex : Run (copy 4 3 23) r true y ((r 3).length+5*(r 4).length+6) := by
        simpa [y,h4] using run_copy r 4 3 23 (by decide) (by decide) (by decide) hs
      have f := e.onFalse (a := halt true) ex
      rw [h3,h4] at f
      exact f.weaken (by omega)
  let z := set r 3 (Unary ((b.or a).getD 0))
  let u := set z 4 []
  let v := set u 2 []
  have ez : Run (drop 3) y true z 2 := by simpa [y,z,hDrop] using run_drop y 3
  have eu : Run (clear 4) z true u ((tagged b).length+2) := by
    simpa [z,u,h4] using run_clear z 4
  have ev : Run (clear 2) u true v ((r 2).length+2) := by
    simpa [z,u,v] using run_clear u 2
  exact (ey.then (ez.then (eu.then ev))).weaken (by omega)

def advance : Block :=
  copy 1 15 23 >>>₂ normalizeLabel >>>₂ transfer 19 2 >>>₂ copy 14 5 23 >>>₂ scan >>>₂ chooseCandidate

def successorCost (b : Nat) := labelCost b + (15*(b+1))*(stepCost b+1) + 600*(b+1)

theorem successorCost_polynomial : PolynomialBound successorCost := by
  have e := PolynomialBound.identity.add (PolynomialBound.constant 1)
  exact (labelCost_polynomial.add
    (((PolynomialBound.constant 15).mul e).mul (stepCost_polynomial.add (PolynomialBound.constant 1)))).add
    ((PolynomialBound.constant 600).mul e)

theorem run_advance (r : State) (g : Formula) (bound src : Nat)
    (hf : LabelFrame r g bound) (hb : PositiveExactOne.Below g (bound+1))
    (hg : g.length ≤ bound) (hsrc : src < slotCount g) (hs : r 1 = Unary src)
    (h14 : r 14 = Unary (slotCount g)) (h2 : r 2 = []) (h3 : r 3 = []) (h4 : r 4 = [])
    (h5 : r 5 = []) (h15 : r 15 = []) (h19 : r 19 = []) :
    Run advance r true (set r 3 (Unary (successor g bound src))) (successorCost bound) := by
  let a := set r 15 (Unary src)
  let b := set r 19 (Unary (labelAt g bound src))
  let c := set r 2 (Unary (labelAt g bound src))
  have e₁ : Run (copy 1 15 23) r true a (5*src+6) := by
    simpa [a,hs,h15] using run_copy r 1 15 23 (by decide) (by decide) (by decide) hf.scratch23
  have e₂ : Run normalizeLabel a true b (labelCost bound) := by
    have e := run_normalizeLabel a g bound src (labelFrame_set15 _ _ _ _ hf) (by simp [a])
      hsrc (by simp [a,h19])
    have ee : set a 15 [] = r := by simp [a,← h15]
    rwa [ee] at e
  have e₃ : Run (transfer 19 2) b true c (2*labelAt g bound src+2) := by
    have ee : set b 19 [] = r := by simp [b,← h19]
    simpa [b,c,ee,h2,List.reverse_replicate] using run_transfer b 19 2 (by decide)
  have cc : LabelFrame c g bound := by
    constructor <;> simp [c,hf.data,hf.clauses,hf.upper,hf.bodyBound,hf.scratch16,hf.scratch17,
      hf.scratch18,hf.scratch20,hf.scratch21,hf.scratch22,hf.scratch23,hf.scratch24,hf.scratch25]
  have ef : set c 5 (Unary (slotCount g)) = scanState c (slotCount g) none none := by
    have ec3 : (set c 5 (Unary (slotCount g))) 3 = [] := by simp [c,h3]
    have ec4 : (set c 5 (Unary (slotCount g))) 4 = [] := by simp [c,h4]
    change _ = set (set _ 3 []) 4 []
    have h : set c 5 (Unary (slotCount g)) 4 = [] := ec4
    have h' : set c 5 (Unary (slotCount g)) 3 = [] := ec3
    let z := set c 5 (Unary (slotCount g))
    have e3 : set z 3 [] = z := h' ▸ StackWords.set_unchanged _ _
    have e4 : set z 4 [] = z := h ▸ StackWords.set_unchanged _ _
    rw [e3,e4]
  have e₄ : Run (copy 14 5 23) c true (scanState c (slotCount g) none none) (5*slotCount g+6) := by
    simpa [c,h14,h5,ef] using run_copy c 14 5 23 (by decide) (by decide) (by decide)
      (by simp [c,hf.scratch23])
  let first := least (matchLabel g bound src) (slotCount g)
  let later := least (matchLater g bound src) (slotCount g)
  let d := scanState c 0 first later
  have e₅ : Run scan (scanState c (slotCount g) none none) true d
      (slotCount g*(stepCost bound+1)+2) := by
    simpa [d,first,later] using run_scan c g bound src (slotCount g) none none cc hb hg hsrc
      (by omega) (by simp [c,hs]) (by simp [c]) (by simp [c,h15]) (by simp [c,h19])
      (by simp [tagged]) (by simp [tagged])
  have hlabel := labelAt_bound g bound src hg hb hsrc
  have hN : slotCount g ≤ 15*(bound+1) := by unfold slotCount; omega
  have tBound (test : Nat → Bool) : (tagged (least test (slotCount g))).length ≤ 15*(bound+1) := by
    cases he : least test (slotCount g) with
    | none => simp [tagged]
    | some i =>
      have hh := ((least_some _ _ _).mp he).1
      simp [tagged]
      omega
  have e₆ := run_chooseCandidate d first later (15*(bound+1)) (by simp [d,scanState])
    (by simp [d,scanState]) (by simp [d,scanState,c,hf.scratch23])
    (tBound _) (tBound _) (by simp [d,scanState,c]; omega)
  have eo : set (set (set d 3 (Unary ((later.or first).getD 0))) 4 []) 2 [] =
      set r 3 (Unary (successor g bound src)) := by
    have e : (later.or first).getD 0 = successor g bound src := rfl
    rw [e]
    funext j
    by_cases h₂ : j = 2 <;> by_cases h₃ : j = 3 <;> by_cases h₄ : j = 4 <;> by_cases h₅ : j = 5 <;>
      simp [h₂,h₃,h₄,h₅,d,c,scanState,h2,h4,h5,StackMachine.set]
  rw [eo] at e₆
  have e := e₁.then (e₂.then (e₃.then (e₄.then (e₅.then e₆))))
  refine (show Run advance r true _ _ from e).weaken ?_
  unfold successorCost
  have hm := Nat.mul_le_mul_right (stepCost bound+1) hN
  omega

end Foucaud45946.PositiveMachine
