/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveParser
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Parser for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLookup
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveAddressBlocks

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Foucaud45946.PositiveMachine
open Complexity
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open PositiveExactOne (Formula Triple)
open Block

def checkedTriple : SAT.Parser Triple := fun word => do
  let (t, tail) ← PositiveExactOne.readTriple word
  if t.Distinct then some (t, tail) else none

def parseFields (js : List Reg) : Block :=
  match js with
  | [] => halt true
  | j :: rest => parse 20 j >>>₂ parseFields rest

def assignFields (r : State) (js : List Reg) (xs : List Nat) : State :=
  (js.zip xs).foldl (fun r (j,x) => set r j (Unary x)) r

theorem assignFields_frame (r : State) (js : List Reg) (xs : List Nat) (j : Reg)
    (hj : j ∉ js) : assignFields r js xs j = r j := by
  induction js generalizing xs r with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.mem_cons, not_or] at hj
      change assignFields (set r a (Unary x)) as xs j = r j
      simp [ih _ _ hj.2,hj.1]

theorem assignFields_cursor (r : State) (js : List Reg) (xs : List Nat) (w : Word)
    (hj : 20 ∉ js) :
    assignFields (set r 20 w) js xs = set (assignFields r js xs) 20 w := by
  induction js generalizing xs r with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.mem_cons, not_or] at hj
      change assignFields (set (set r 20 w) a (Unary x)) as xs =
        set (assignFields (set r a (Unary x)) as xs) 20 w
      have he : set (set r 20 w) a (Unary x) = set (set r a (Unary x)) 20 w := by
        funext j
        by_cases h : j = 20 <;> by_cases ha : j = a <;> simp_all [StackMachine.set]
      rw [he,ih _ _ hj.2]

theorem readNat_bounds {word tail : Word} {n : Nat} (h : SAT.readNat word = some (n,tail)) :
    n + tail.length < word.length := by
  have e := congrArg List.length (SAT.readNat_eq_some h)
  simp only [List.length_append, SATBounds.writeNat_length] at e
  omega

theorem run_parseFields (r : State) (js : List Reg) (bound : Nat)
    (hj : 20 ∉ js) (hw : (r 20).length ≤ bound)
    (hb : ∀ j ∈ js, (r j).length ≤ bound) :
    ∃ out, Run (parseFields js) r (SAT.readMany SAT.readNat js.length (r 20)).isSome out
      (js.length*(3*bound+4)+1) ∧
      ∀ ns tail, SAT.readMany SAT.readNat js.length (r 20) = some (ns,tail) →
        out = set (assignFields r js ns) 20 tail := by
  induction js generalizing r with
  | nil =>
    refine ⟨r, by simpa [parseFields,SAT.readMany] using run_halt r true, ?_⟩
    intro ns tail h
    have hh : [] = ns ∧ r 20 = tail := by simpa [SAT.readMany] using h
    obtain ⟨rfl,rfl⟩ := hh
    simp [assignFields]
  | cons j js ih =>
    have hj' : 20 ≠ j ∧ 20 ∉ js := by simpa using hj
    have e := run_parse r 20 j hj'.1
    cases h : SAT.readNat (r 20) with
    | none =>
      simp only [StackParse.readUnaryResult,h] at e
      refine ⟨set (set r 20 []) j (Unary (r 20).length), ?_, ?_⟩
      · simp only [List.length_cons,SAT.readMany,h,Option.bind_eq_bind,Option.bind_none,Option.isSome_none,parseFields]
        refine (e.failed _).weaken ?_
        have := hb j (by simp)
        simp only [Nat.add_mul,Nat.one_mul]
        omega
      · simp [SAT.readMany,h]
    | some p =>
      obtain ⟨v,tail⟩ := p
      let s := set (set r 20 tail) j (Unary v)
      have es : s 20 = tail := by simp [s,hj'.1]
      have hlen := readNat_bounds h
      have ep : Run (parse 20 j) r true s (3*bound+4) := by
        simp only [StackParse.readUnaryResult,h] at e
        have h := hb j (by simp)
        exact e.weaken (by omega)
      have hsb (a : Reg) (ha : a ∈ js) : (s a).length ≤ bound := by
        have ha' : a ≠ 20 := fun q => hj'.2 (q ▸ ha)
        by_cases he : a = j
        · simp [s,he]; omega
        · simpa [s,ha',he] using hb a (List.mem_cons_of_mem j ha)
      obtain ⟨out,e',he⟩ := ih s hj'.2 (by rw [es]; omega) hsb
      rw [es] at e' he
      refine ⟨out,?_,?_⟩
      · have heq : (SAT.readMany SAT.readNat (j::js).length (r 20)).isSome =
            (SAT.readMany SAT.readNat js.length tail).isSome := by
          simp only [List.length_cons,SAT.readMany,h,Option.bind_eq_bind,Option.bind_some]
          cases SAT.readMany SAT.readNat js.length tail <;> rfl
        rw [heq]
        unfold parseFields
        refine (ep.then e').weaken ?_
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      · intro ns rest hr
        simp only [List.length_cons,SAT.readMany,h,Option.bind_eq_bind,Option.bind_some] at hr
        cases hh : SAT.readMany SAT.readNat js.length tail with
        | none => simp [hh] at hr
        | some p =>
          obtain ⟨vs,tl⟩ := p
          simp [hh] at hr
          obtain ⟨rfl,rfl⟩ := hr
          rw [he _ _ hh]
          change set (assignFields s js vs) 20 tl =
            set (assignFields (set r j (Unary v)) js vs) 20 tl
          have ee : s = set (set r j (Unary v)) 20 tail := by
            funext a
            by_cases h₀ : a = 20 <;> by_cases h₁ : a = j <;> simp_all [s,StackMachine.set]
          rw [ee,assignFields_cursor _ _ _ _ hj'.2]
          simp

def tripleRegs : List Reg := [26,27,28]

def decideDistinct : Block :=
  notTest (equalTest args![26,27,24,30,31] args![27,26,24,30,31]) >>>₂
    notTest (equalTest args![26,28,24,30,31] args![28,26,24,30,31]) >>>₂
    notTest (equalTest args![27,28,24,30,31] args![28,27,24,30,31])

theorem run_decideDistinct (r : State) (t : Triple) (bound : Nat)
    (h₁ : r 26 = Unary t.first) (h₂ : r 27 = Unary t.second) (h₃ : r 28 = Unary t.third)
    (hs : r 24 = []) (h : t.first ≤ bound ∧ t.second ≤ bound ∧ t.third ≤ bound) :
    Run decideDistinct r (decide t.Distinct) r (48*bound+54) := by
  have e₁ := run_notTest (run_equalTest args![26,27,24,30,31] args![27,26,24,30,31] r
    t.first t.second h₁ h₂ hs rfl rfl rfl)
  have e₂ := run_notTest (run_equalTest args![26,28,24,30,31] args![28,26,24,30,31] r
    t.first t.third h₁ h₃ hs rfl rfl rfl)
  have e₃ := run_notTest (run_equalTest args![27,28,24,30,31] args![28,27,24,30,31] r
    t.second t.third h₂ h₃ hs rfl rfl rfl)
  have mh₁ := Nat.min_le_left t.first t.second
  have mh₂ := Nat.min_le_left t.first t.third
  have mh₃ := Nat.min_le_left t.second t.third
  unfold decideDistinct
  by_cases h₁ : t.first = t.second
  · simp [Triple.Distinct,h₁] at *
    exact (e₁.failed _).weaken (by omega)
  · simp only [decide_eq_false h₁,Bool.not_false] at e₁
    by_cases h₂ : t.first = t.third
    · simp [Triple.Distinct,h₂] at *
      exact (e₁.then (e₂.failed _)).weaken (by omega)
    · simp only [decide_eq_false h₂,Bool.not_false] at e₂
      have e := e₁.then (e₂.then e₃)
      change Run _ _ _ _ (48*bound+54)
      have flag : decide t.Distinct = !decide (t.second = t.third) := by
        by_cases hh : t.second = t.third <;> simp [Triple.Distinct,h₁,h₂,hh]
      rw [flag]
      exact e.weaken (by omega)

def clearTriple : Block := clear 26 >>>₂ clear 27 >>>₂ clear 28

def checkTriple : Block := parseFields tripleRegs >>>₂ decideDistinct >>>₂ clearTriple

theorem readFields_three (w : Word) :
    SAT.readMany SAT.readNat 3 w =
      (PositiveExactOne.readTriple w).map (fun (t, tail) => ([t.first,t.second,t.third],tail)) := by
  cases e₁ : SAT.readNat w with
  | none => simp [SAT.readMany,PositiveExactOne.readTriple,e₁]
  | some v =>
    rcases v with ⟨x,w₁⟩
    cases e₂ : SAT.readNat w₁ with
    | none => simp [SAT.readMany,PositiveExactOne.readTriple,e₁,e₂]
    | some v =>
      rcases v with ⟨y,w₂⟩
      cases e₃ : SAT.readNat w₂ with
      | none => simp [SAT.readMany,PositiveExactOne.readTriple,e₁,e₂,e₃]
      | some v =>
        rcases v with ⟨z,tail⟩
        simp [SAT.readMany,PositiveExactOne.readTriple,e₁,e₂,e₃]

theorem run_checkTriple (r : State) (bound : Nat) (hw : (r 20).length ≤ bound)
    (h₁ : r 26 = []) (h₂ : r 27 = []) (h₃ : r 28 = []) (hs : r 24 = []) :
    ∃ out, Run checkTriple r (checkedTriple (r 20)).isSome out (60*bound+80) ∧
      ∀ t tail, checkedTriple (r 20) = some (t,tail) →
        out = set r 20 tail ∧ tail.length ≤ (r 20).length := by
  obtain ⟨s,e,he⟩ := run_parseFields r tripleRegs bound (by simp [tripleRegs]) hw
    (by intro j hj; simp [tripleRegs] at hj; rcases hj with rfl|rfl|rfl <;> simp [h₁,h₂,h₃])
  have hread : SAT.readMany SAT.readNat tripleRegs.length (r 20) = _ := readFields_three (r 20)
  rw [hread] at e he
  cases hp : PositiveExactOne.readTriple (r 20) with
  | none =>
    simp only [hp,Option.map_none,Option.isSome_none] at e
    refine ⟨s,?_,by simp [checkedTriple,hp]⟩
    simp only [checkedTriple,hp,Option.bind_eq_bind,Option.bind_none,Option.isSome_none,checkTriple]
    exact (e.failed _).weaken (by simp [tripleRegs]; omega)
  | some p =>
    rcases p with ⟨t,tail⟩
    have hlen := congrArg List.length (PositiveExactOne.readTriple_eq_some hp)
    simp only [List.length_append,PositiveExactOne.encodeTriple_length] at hlen
    have hb : t.first ≤ bound ∧ t.second ≤ bound ∧ t.third ≤ bound := by omega
    have eo := he [t.first,t.second,t.third] tail (by simp [hp])
    have hv : s = set (set (set (set r 26 (Unary t.first)) 27 (Unary t.second)) 28 (Unary t.third)) 20 tail := eo
    have f := run_decideDistinct s t bound (by simp [hv]) (by simp [hv]) (by simp [hv])
      (by simp [hv,hs]) hb
    simp only [hp,Option.map_some,Option.isSome_some] at e
    by_cases hh : t.Distinct
    · let u := set s 26 []
      let v := set u 27 []
      let x := set v 28 []
      have e₁ : Run (clear 26) s true u (t.first+2) := by simpa [u,hv] using run_clear s 26
      have e₂ : Run (clear 27) u true v (t.second+2) := by simpa [u,v,hv] using run_clear u 27
      have e₃ : Run (clear 28) v true x (t.third+2) := by simpa [u,v,x,hv] using run_clear v 28
      have hx : x = set r 20 tail := by
        funext j
        by_cases ha : j = 26 <;> by_cases hb : j = 27 <;> by_cases hc : j = 28 <;>
          by_cases hd : j = 20 <;> simp_all [x,v,u,hv,assignFields,tripleRegs,StackMachine.set]
      rw [decide_eq_true hh] at f
      refine ⟨x,?_,?_⟩
      · simp [checkedTriple,hp,hh,checkTriple,clearTriple]
        exact (e.then (f.then (e₁.then (e₂.then e₃)))).weaken (by simp [tripleRegs]; omega)
      · intro a w h
        have e : t = a ∧ tail = w := by simpa [checkedTriple,hp,hh] using h
        exact ⟨hx.trans (congrArg (set r 20) e.2),by rw [← e.2]; omega⟩
    · rw [decide_eq_false hh] at f
      refine ⟨s,?_,by simp [checkedTriple,hp,hh]⟩
      simp [checkedTriple,hp,hh,checkTriple]
      exact (e.then (f.failed _)).weaken (by simp [tripleRegs]; omega)

def checkClauses : Block := counter 21 checkTriple

theorem run_checkClauses (r : State) (count bound : Nat) (hc : r 21 = Unary count)
    (hw : (r 20).length ≤ bound) (h₁ : r 26 = []) (h₂ : r 27 = [])
    (h₃ : r 28 = []) (hs : r 24 = []) :
    ∃ out, Run checkClauses r (SAT.readMany checkedTriple count (r 20)).isSome out
      (count*(60*bound+81)+2) ∧
      ∀ g tail, SAT.readMany checkedTriple count (r 20) = some (g,tail) →
        out = set (set r 21 []) 20 tail := by
  induction count generalizing r with
  | zero =>
    have h : r 21 = [] := hc
    refine ⟨r,by simpa [checkClauses,SAT.readMany] using run_counter_done 21 checkTriple r h,?_⟩
    intro g tail e
    have hh : [] = g ∧ r 20 = tail := by simpa [SAT.readMany] using e
    obtain ⟨rfl,rfl⟩ := hh
    rw [← h,StackWords.set_unchanged,StackWords.set_unchanged]
  | succ n ih =>
    let s := set r 21 (Unary n)
    have ef : r 21 = true :: Unary n := by simp [hc,List.replicate_succ]
    have es : s 20 = r 20 := by simp [s]
    obtain ⟨u,e,he⟩ := run_checkTriple s bound (by simpa [es] using hw)
      (by simp [s,h₁]) (by simp [s,h₂]) (by simp [s,h₃]) (by simp [s,hs])
    rw [es] at e he
    cases ht : checkedTriple (r 20) with
    | none =>
      simp only [ht,Option.isSome_none] at e
      refine ⟨u,?_,by simp [SAT.readMany,ht]⟩
      simp [SAT.readMany,ht,checkClauses]
      exact (e.counter_fail ef).weaken (by simp [Nat.add_mul]; omega)
    | some p =>
      rcases p with ⟨t,rest⟩
      obtain ⟨eu,hl⟩ := he t rest ht
      rw [eu] at e
      simp only [ht,Option.isSome_some] at e
      let v := set s 20 rest
      have ev : v 20 = rest := by simp [v]
      obtain ⟨out,en,eo⟩ := ih v (by simp [v,s]) (by rw [ev]; omega)
        (by simp [v,s,h₁]) (by simp [v,s,h₂]) (by simp [v,s,h₃]) (by simp [v,s,hs])
      rw [ev] at en eo
      refine ⟨out,?_,?_⟩
      · have heq : (SAT.readMany checkedTriple (n+1) (r 20)).isSome =
            (SAT.readMany checkedTriple n rest).isSome := by
          simp only [SAT.readMany,ht,Option.bind_eq_bind,Option.bind_some]
          cases SAT.readMany checkedTriple n rest <;> rfl
        rw [heq]
        exact (e.counter_next ef en).weaken (by simp only [Nat.add_mul,Nat.one_mul]; omega)
      · intro g tail hh
        cases htail : SAT.readMany checkedTriple n rest with
        | none => simp [SAT.readMany,ht,htail] at hh
        | some p =>
          rcases p with ⟨ts,tl⟩
          simp [SAT.readMany,ht,htail] at hh
          obtain ⟨rfl,rfl⟩ := hh
          rw [eo _ _ htail]
          funext j
          by_cases h₀ : j = 20 <;> by_cases h₁ : j = 21 <;> simp_all [v,s,StackMachine.set]

end Foucaud45946.PositiveMachine
