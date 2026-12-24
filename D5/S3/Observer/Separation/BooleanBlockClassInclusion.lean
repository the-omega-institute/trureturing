/- GID: D5/S3/Observer/Separation/BooleanBlockClassInclusion
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockClassInclusion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact class inclusion for one Boolean summary per block. -/

import D5.S3.Observer.Separation.FixedBlockBoolean

/-! Compare the classes realized from two prescribed blockings of a Boolean cube. -/

set_option autoImplicit false

namespace D5.S3.Observer.Separation.BooleanBlockClassInclusion

open Function
open D5.S3.Observer.Separation.FixedBlockBoolean (evaluate)

variable {P I J Y : Type*}

/-- The input of a block is the restriction of the full Boolean input. -/
abbrev Block (w : P → I) (i : I) := {p : P // w p = i}

def blockInput (w : P → I) (x : P → Bool) (i : I) : Block w i → Bool :=
  fun p => x p.val

/-- One arbitrary bit per block, followed by an arbitrary outer function. -/
def Realizes (w : P → I) (F : (P → Bool) → Y) : Prop :=
  ∃ b : (i : I) → (Block w i → Bool) → Bool, ∃ H : (I → Bool) → Y,
    ∀ x, F x = evaluate b H (blockInput w x)

/-- A new blocking refines the old one and breaks old blocks only into singletons. -/
def SingletonRefinement (w : P → I) (v : P → J) : Prop :=
  (∀ ⦃a b⦄, v a = v b → w a = w b) ∧
  (∀ ⦃a b c⦄, v a = v b → w a = w c → v a ≠ v c → a = b)

private theorem same_output {w : P → I} {F : (P → Bool) → Y}
    {b : (i : I) → (Block w i → Bool) → Bool} {H : (I → Bool) → Y}
    (hF : ∀ x, F x = evaluate b H (blockInput w x)) {i : I} {s t : P → Bool}
    (outside : ∀ p, w p ≠ i → s p = t p)
    (localEq : b i (blockInput w s i) = b i (blockInput w t i)) : F s = F t := by
  rw [hF s, hF t]
  apply congrArg H
  funext j
  by_cases h : j = i
  · subst j
    exact localEq
  · apply congrArg (b j)
    funext p
    exact outside p.val (p.prop.trans_ne h)

private theorem three_bits (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem refinement_of_inclusion {w : P → I} {v : P → J}
    {y₀ y₁ y₂ : Y} (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (inc : ∀ F : (P → Bool) → Y, Realizes w F → Realizes v F) :
    ∀ ⦃a b⦄, v a = v b → w a = w b := by
  classical
  intro a b hv
  by_contra hw
  have hab : a ≠ b := fun h => hw (congrArg w h)
  let T : (P → Bool) → Y := fun x => if x a then y₁ else if x b then y₂ else y₀
  have realizes : Realizes w T := by
    refine ⟨fun i x => if ha : w a = i then x ⟨a, ha⟩
      else if hb : w b = i then x ⟨b, hb⟩ else false,
      fun z => if z (w a) then y₁ else if z (w b) then y₂ else y₀, ?_⟩
    intro x
    simp [T, evaluate, blockInput, hw]
  obtain ⟨f, H, hf⟩ := inc T realizes
  let zero : P → Bool := fun _ => false
  let oneA : P → Bool := fun p => decide (p = a)
  let oneB : P → Bool := fun p => decide (p = b)
  have offA (p : P) (hp : v p ≠ v a) : oneA p = zero p := by
    simp [oneA, zero, (show p ≠ a from fun h => hp (congrArg v h))]
  have offB (p : P) (hp : v p ≠ v a) : oneB p = zero p := by
    simp [oneB, zero, (show p ≠ b from fun h => hp ((congrArg v h).trans hv.symm))]
  rcases three_bits (f (v a) (blockInput v zero (v a)))
      (f (v a) (blockInput v oneA (v a))) (f (v a) (blockInput v oneB (v a))) with e | e | e
  · exact h01 (by simpa [T, zero, oneA] using same_output hf (fun p h => (offA p h).symm) e)
  · exact h02 (by
      have h := same_output hf (fun p h => (offB p h).symm) e
      simpa [T, zero, oneB, hab] using h)
  · exact h12 (by
      have h := same_output hf (fun p h => (offA p h).trans (offB p h).symm) e
      simpa [T, oneA, oneB, hab] using h)

private theorem singleton_of_split {w : P → I} {v : P → J}
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁)
    (inc : ∀ F : (P → Bool) → Y, Realizes w F → Realizes v F)
    (refines : ∀ ⦃a b⦄, v a = v b → w a = w b)
    {a b c : P} (hv : v a = v b) (hw : w a = w c) (hvc : v a ≠ v c) : a = b := by
  classical
  by_contra hab
  have hac : a ≠ c := fun h => hvc (congrArg v h)
  have hbc : b ≠ c := fun h => hvc (hv.trans (congrArg v h))
  have hwb : w b = w a := (refines hv).symm
  let label : Bool → Y := fun t => if t then y₁ else y₀
  have inj : Injective label := Bool.injective_iff.mpr hne
  let F : (P → Bool) → Y := fun x => label (if x c then x a else x b)
  have realizes : Realizes w F := by
    refine ⟨fun i x => if hi : w a = i then
      if x ⟨c, hw.symm.trans hi⟩ then x ⟨a, hi⟩ else x ⟨b, hwb.trans hi⟩
      else false, fun z => label (z (w a)), ?_⟩
    intro x
    simp [F, evaluate, blockInput]
    rfl
  obtain ⟨f, H, hf⟩ := inc F realizes
  let zero : P → Bool := fun _ => false
  let oneA : P → Bool := fun p => decide (p = a)
  let oneB : P → Bool := fun p => decide (p = b)
  have offA (p : P) (hp : v p ≠ v a) : oneA p = zero p := by
    simp [oneA, zero, (show p ≠ a from fun h => hp (congrArg v h))]
  have offB (p : P) (hp : v p ≠ v a) : oneB p = zero p := by
    simp [oneB, zero, (show p ≠ b from fun h => hp ((congrArg v h).trans hv.symm))]
  have ctx {s t : P → Bool} (ext : ∀ p, v p ≠ v a → s p = t p)
      (e : f (v a) (blockInput v s (v a)) = f (v a) (blockInput v t (v a))) (bit : Bool) :
      F (update s c bit) = F (update t c bit) := by
    refine same_output hf (i := v a) (s := update s c bit) (t := update t c bit) ?_ ?_
    · intro p hp
      by_cases he : p = c
      · simp [he]
      · simpa [update_of_ne he] using ext p hp
    · have readSame (x : P → Bool) : blockInput v (update x c bit) (v a) =
          blockInput v x (v a) := by
        funext p
        have hp : p.val ≠ c := fun he => hvc (p.prop.symm.trans (congrArg v he))
        simp [blockInput, update_of_ne hp]
      rw [readSame, readSame]
      exact e
  rcases three_bits (f (v a) (blockInput v zero (v a)))
    (f (v a) (blockInput v oneA (v a))) (f (v a) (blockInput v oneB (v a))) with e | e | e
  · have bad := inj (ctx (fun p h => (offA p h).symm) e true)
    simp [zero, oneA, update_of_ne hac] at bad
  · have bad := inj (ctx (fun p h => (offB p h).symm) e false)
    simp [zero, oneB, update_of_ne hbc] at bad
  · have bad := inj (ctx (fun p h => (offA p h).trans (offB p h).symm) e true)
    simp [oneA, oneB, hab, update_of_ne hac] at bad

private theorem inclusion_of_singletonRefinement {w : P → I} {v : P → J} {F : (P → Bool) → Y}
    (h : SingletonRefinement w v) : Realizes w F → Realizes v F := by
  classical
  rintro ⟨b, H, hF⟩
  let splits (i : I) : Prop := ∃ p q, w p = i ∧ w q = i ∧ v p ≠ v q
  have intact (a t : P) (hs : ¬ splits (w a)) (ht : w t = w a) : v t = v a := by
    by_contra hv
    exact hs ⟨t, a, ht, rfl, hv⟩
  have isolated {a t : P} (hs : splits (w a)) (ht : v t = v a) : t = a := by
    obtain ⟨r, s, hr, hsw, hrs⟩ := hs
    have he := h.1 ht
    by_cases hv : v a = v r
    · exact h.2 ht (he.trans hsw.symm) (fun e => hrs (hv.symm.trans (ht.symm.trans e)))
    · exact h.2 ht (he.trans hr.symm) (fun e => hv (ht.symm.trans e))
  let mid (j : J) (bits : Block v j → Bool) : Bool :=
    if r : ∃ p, v p = j then
      if hs : splits (w r.choose) then bits ⟨r.choose, r.choose_spec⟩
      else b (w r.choose) (fun p => bits ⟨p.val, (intact r.choose p.val hs p.prop).trans r.choose_spec⟩)
    else false
  let rebuild (z : J → Bool) (i : I) : Bool :=
    if splits i then b i (fun p => z (v p.val))
    else if hi : ∃ p, w p = i then z (v hi.choose)
    else b i (fun _ => false)
  have sendSplit (x : P → Bool) (p : P) (hs : splits (w p)) :
      mid (v p) (blockInput v x (v p)) = x p := by
    have existsP : ∃ t, v t = v p := ⟨p, rfl⟩
    have he : existsP.choose = p := isolated hs existsP.choose_spec
    simp [mid, existsP, blockInput, he, hs]
  have sendIntact (x : P → Bool) (p : P) (hs : ¬ splits (w p)) :
      mid (v p) (blockInput v x (v p)) = b (w p) (blockInput w x (w p)) := by
    have existsP : ∃ t, v t = v p := ⟨p, rfl⟩
    have he : w existsP.choose = w p := h.1 existsP.choose_spec
    simp [mid, existsP, blockInput, he, hs]
    change b (w existsP.choose) (blockInput w x (w existsP.choose)) = _
    rw [he]
  refine ⟨mid, H ∘ rebuild, fun x => ?_⟩
  rw [hF x]
  apply congrArg H
  funext i
  change b i (blockInput w x i) = rebuild (fun j => mid j (blockInput v x j)) i
  by_cases hs : splits i
  · simp only [rebuild, ite_eq_left hs]
    apply congrArg (b i)
    funext p
    exact (sendSplit x p.val (p.prop.symm ▸ hs)).symm
  · by_cases hn : ∃ p, w p = i
    · simp only [rebuild, ite_eq_right hs, dite_eq_left hn]
      rw [sendIntact x hn.choose (hn.choose_spec.symm ▸ hs), hn.choose_spec]
    · simp only [rebuild, ite_eq_right hs, dite_eq_right hn]
      apply congrArg (b i)
      funext p
      exact (hn ⟨p.val, p.prop⟩).elim

/-- Universal containment holds precisely for refinement by splitting entire blocks
into singletons. Indexed empty blocks do not affect realizability. -/
theorem inclusion_iff (w : P → I) (v : P → J) (y₀ y₁ y₂ : Y)
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂) :
    (∀ F : (P → Bool) → Y, Realizes w F → Realizes v F) ↔ SingletonRefinement w v := by
  constructor
  · intro h
    have refines := refinement_of_inclusion h01 h02 h12 h
    exact ⟨refines, fun _ _ _ => singleton_of_split h01 h refines⟩
  · intro h F hF
    exact inclusion_of_singletonRefinement h hF

#print axioms inclusion_iff

end D5.S3.Observer.Separation.BooleanBlockClassInclusion
