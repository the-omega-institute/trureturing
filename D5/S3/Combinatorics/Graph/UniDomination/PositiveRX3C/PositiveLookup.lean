/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveLookup
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Lookup for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveBlocks

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Foucaud45946.PositiveMachine
open Complexity
open PositiveExactOne (Formula Triple)
open Complexity.StackMachine (set)
open GraphDomination45946.MachinePadding (Unary)
open Block

def fields (g : Formula) : List Nat :=
  g.flatMap (fun t => [t.first, t.second, t.third])

def fieldWords : List Nat → Word
  | [] => []
  | n :: ns => SAT.writeNat n ++ fieldWords ns

theorem fieldWords_append (xs ys : List Nat) :
    fieldWords (xs ++ ys) = fieldWords xs ++ fieldWords ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [fieldWords, ih, List.append_assoc]

theorem encode_fields (g : Formula) :
    PositiveExactOne.encode g = SAT.writeNat g.length ++ fieldWords (fields g) := by
  have e : SAT.writeValues PositiveExactOne.encodeTriple g = fieldWords (fields g) := by
    induction g with
    | nil => rfl
    | cons t g ih =>
      change PositiveExactOne.encodeTriple t ++ SAT.writeValues PositiveExactOne.encodeTriple g =
        SAT.writeNat t.first ++ (SAT.writeNat t.second ++ (SAT.writeNat t.third ++ fieldWords (fields g)))
      rw [ih]
      simp [PositiveExactOne.encodeTriple, List.append_assoc]
  simp [PositiveExactOne.encode, SAT.writeList, e]

theorem fields_length (g : Formula) : (fields g).length = 3*g.length := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change ([t.first,t.second,t.third] ++ fields g).length = 3*(g.length+1)
    simp [ih]
    omega

theorem field_at (g : Formula) (b : Fin g.length) (j : Fin 3) :
    (fields g)[3*b.val+j.val]? = some (slot g[b.val] j) := by
  induction g with
  | nil => exact Fin.elim0 b
  | cons t g ih =>
    refine Fin.cases ?_ (fun k => ?_) b
    · fin_cases j <;> rfl
    · have he : (fields (t :: g)) = [t.first,t.second,t.third] ++ fields g := rfl
      rw [he, List.getElem?_append_right (by simp; omega)]
      simpa [show 3*(k.val+1)+j.val-3 = 3*k.val+j.val by omega] using ih k

theorem fieldWords_length (xs : List Nat) :
    (fieldWords xs).length = (xs.map (· + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [fieldWords, SATBounds.writeNat_length, ih]

/-- Skip exactly the number of unary fields in the counter, clearing the
temporary after each successful parse. -/
def skipFields (cursor fuel scratch : Reg) : Block :=
  counter fuel (parse cursor scratch >>>₂ clear scratch)

theorem run_skipFields (cursor fuel scratch : Reg) (hc : cursor ≠ fuel)
    (hs : cursor ≠ scratch) (hf : fuel ≠ scratch) (r : State) (xs : List Nat) (k bound : Nat)
    (hword : r cursor = fieldWords xs) (hnum : r fuel = Unary k) (htmp : r scratch = [])
    (hk : k ≤ xs.length) (hbound : (fieldWords xs).length ≤ bound) :
    Run (skipFields cursor fuel scratch) r true
      (set (set r fuel []) cursor (fieldWords (xs.drop k))) (k*(3*bound+7)+2) := by
  induction k generalizing r xs with
  | zero =>
    have ef : r fuel = [] := hnum
    simpa only [skipFields, Nat.zero_mul, Nat.zero_add, List.drop_zero, ← hword,
      ← ef, StackWords.set_unchanged] using
      run_counter_done fuel (parse cursor scratch >>>₂ clear scratch) r ef
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      let s := set r fuel (Unary k)
      let v := set (set s cursor (fieldWords xs)) scratch (Unary x)
      let u := set s cursor (fieldWords xs)
      have es : s cursor = SAT.writeNat x ++ fieldWords xs := by simp [s,hc,hword,fieldWords]
      have e₁ : Run (parse cursor scratch) s true v (2*x+4) := by
        simpa [v,s,Ne.symm hf,htmp] using run_parse_some s cursor scratch hs x _ es
      have e₂ : Run (clear scratch) v true u (x+2) := by
        have h : u scratch = [] := by simp [u,s,Ne.symm hf,htmp,Ne.symm hs]
        have he : set u scratch [] = u := by rw [← h, StackWords.set_unchanged]
        simpa [v, show set s cursor (fieldWords xs) = u by rfl, he] using run_clear v scratch
      have ek : u fuel = Unary k := by simp [u,s,Ne.symm hc]
      have et : u scratch = [] := by simp [u,s,Ne.symm hs,Ne.symm hf,htmp]
      have hlen : x+1+(fieldWords xs).length ≤ bound := by
        simpa [fieldWords, SATBounds.writeNat_length] using hbound
      have en := ih u xs (by simp [u]) ek et (by simpa using hk) (by omega)
      have ew : r fuel = true :: Unary k := by simp [hnum, List.replicate_succ]
      have eo : set (set u fuel []) cursor (fieldWords (xs.drop k)) =
          set (set r fuel []) cursor (fieldWords ((x::xs).drop (k+1))) := by
        rw [List.drop_succ_cons]
        funext j
        by_cases hj : j = cursor
        · simp [hj]
        · by_cases hfj : j = fuel <;> simp [u,s,hj,hfj,Ne.symm hc]
      rw [eo] at en
      have := (e₁.then e₂).counter_next ew en
      refine this.weaken ?_
      simp only [Nat.add_mul, Nat.one_mul]
      omega

def lookupField : Block :=
  copy 11 20 23 >>>₂ copy 18 21 23 >>>₂
    skipFields 20 21 22 >>>₂ parse 20 19 >>>₂ clear 20

theorem run_lookupField (r : State) (xs : List Nat) (index label bound : Nat)
    (hx : xs[index]? = some label)
    (hdata : r 11 = fieldWords xs) (hi : r 18 = Unary index)
    (ha : r 20 = []) (hf : r 21 = []) (ht : r 22 = []) (hs : r 23 = [])
    (hlen : (fieldWords xs).length ≤ bound) (hb : index ≤ bound) :
    Run lookupField r true (set r 19 (Unary label)) (index*(3*bound+7)+13*bound+(r 19).length+20) := by
  have hi' : index < xs.length := List.getElem?_eq_some_iff.mp hx |>.1
  have hd : (xs.drop index).head? = some label := by rwa [List.head?_drop]
  cases h : xs.drop index with
  | nil => simp [h] at hd
  | cons x rest =>
    have ex : x = label := by simpa [h] using hd
    subst x
    let a := set r 20 (fieldWords xs)
    let b := set a 21 (Unary index)
    let c := set a 20 (fieldWords (label :: rest))
    let d := set (set c 20 (fieldWords rest)) 19 (Unary label)
    have e₁ : Run (copy 11 20 23) r true a (5*(fieldWords xs).length+6) := by
      simpa [a,hdata,ha] using run_copy r 11 20 23 (by decide) (by decide) (by decide) hs
    have e₂ : Run (copy 18 21 23) a true b (5*index+6) := by
      simpa [a,b,hf,hi] using run_copy a 18 21 23 (by decide) (by decide) (by decide) (by simp [a,hs])
    have ea : set (set b 21 []) 20 (fieldWords (label::rest)) = c := by
      have he : a 21 = [] := by simp [a,hf]
      simp [b,c,← he]
    have e₃ := run_skipFields 20 21 22 (by decide) (by decide) (by decide) b xs index bound
      (by simp [b,a]) (by simp [b]) (by simp [a,b,ht]) (by omega) hlen
    rw [h,ea] at e₃
    have e₄ := run_parse_some c 20 19 (by decide) label (fieldWords rest) (by simp [c,fieldWords])
    have e₅ := run_clear d 20
    have eo : set d 20 [] = set r 19 (Unary label) := by
      funext j
      by_cases hj : j = 19
      · simp [hj,d]
      · by_cases hj' : j = 20 <;> simp [hj,hj',d,c,a,ha]
    rw [eo] at e₅
    have hl : label+1+(fieldWords rest).length ≤ (fieldWords xs).length := by
      have he := List.take_append_drop index xs
      have hsplit := congrArg (fun ls => (fieldWords ls).length) he
      rw [fieldWords_append,h,fieldWords,List.length_append,List.length_append,
        SATBounds.writeNat_length] at hsplit
      omega
    have ec : c 19 = r 19 := by simp [c,a]
    have ed : d 20 = fieldWords rest := by simp [d]
    have result := e₁.then (e₂.then (e₃.then (e₄.then e₅)))
    rw [ec, ed] at result
    refine result.weaken ?_
    omega

end Foucaud45946.PositiveMachine
