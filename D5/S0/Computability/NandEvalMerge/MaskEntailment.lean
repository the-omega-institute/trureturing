/- GID: D5/S0/Computability/NandEvalMerge/MaskEntailment
   generality: G
   mirror-B: D5/B/S0/Computability/NandEvalMerge/MaskEntailment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a cut of at most six wires, none in the class of a constant, with the two constants in distinct classes, two class words agree outside the conflict mask exactly when every valuation consistent with the cone gives their classes the same value; kernel-checked examples, which are not registered theorems, show that each hypothesis is needed. Every call that evalMerge accepts has passed its own checks that the cut has at most six wires and that no cut wire lies in the class of a constant; that the constants lie in distinct classes on well-formed states is not stated as a theorem. Started from the empty mask, the single-write evaluation of a cone succeeds exactly when the conflict-mask evaluation ends with the empty mask, and then with the same class words. -/

import D5.S0.Computability.NandEvalMerge.Kernel

set_option autoImplicit false

/-!
# What the conflict mask certifies

Fix a state `s` and a call of the conflict-mask rule with cut `cut` and cone `cone`. A
valuation `β : Nat → Bool` of class representatives is consistent with the cone when it
gives the class of wire `0` the value `false`, the class of wire `1` the value `true`, and
the class of every cone gate `NAND(a, b)` the NAND of the values of the classes of `a` and
`b`. Consistency speaks only about classes; it does not refer to input assignments.

`mask_entailment` characterises the verdict of the pair test. Suppose the cut has at most
six wires, no cut wire is in the class of a constant, and the two constants are in
different classes. If the cone evaluation from the seeded table returns the class words
`σ` and the mask `d`, then two class words agree outside `d` exactly when every consistent
valuation gives the two classes the same value. The cut classes need not be distinct.

Each row `m` outside the mask is read off as a consistent valuation, the value of a class
being bit `m` of its word. Conversely, a consistent valuation spells a row `m` on the cut
classes; bit `m` of every class word is then the value of its class, and bit `m` of the mask
is zero, because the cone gates are evaluated bit by bit and two words written to one
class agree at row `m`.

Both directions rest on `seeded_cone_invariant` from the kernel: any relation between
class keys and words that holds for the seeded words and is preserved by the cone gates
holds for every final class word, and the mask stays zero on every set of lanes where any
two words related to one key agree. On every call it accepts, `evalMerge` itself has
checked the cut length and that no cut wire lies in the class of a constant; that the two
constants lie in distinct classes is not stated as a theorem (see the section on the
hypotheses).

`strict_iff_empty_mask` says that the single-write evaluation of a cone succeeds exactly
when the conflict-mask evaluation from an empty mask succeeds with an empty mask, and then
with the same class words.
-/

namespace D5.S0.Computability.NandEvalMerge.MaskEntailment
open D5.S0.Computability.NandEvalMerge.Kernel

/-- A valuation `β` of class representatives is consistent with the cone `cone` on the
state `s`: the class of wire `0` has value `false`, the class of wire `1` has value `true`,
and the class of every cone gate `NAND(a, b)` has the NAND of the values of the classes of
`a` and `b`. -/
def Consistent (s : State) (cone : List Nat) (β : Nat → Bool) : Prop :=
  β (s.find 0) = false ∧ β (s.find 1) = true ∧
    ∀ g ∈ cone, ∀ a b, s.defs.get g = some (.nand a b) →
      β (s.find g) = !(β (s.find a) && β (s.find b))

/-! ## Seeded tables -/

private theorem seed_get_of_not_mem : ∀ (rs : List Nat) (j : Nat) (σ : ClassWords) (x : Nat),
    x ∉ rs → (seed rs j σ).get x = σ.get x := by
  intro rs
  induction rs with
  | nil => intro j σ x _; rfl
  | cons r rs ih =>
    intro j σ x hx
    simp only [seed]
    rw [ih _ _ _ (fun h => hx (List.mem_cons_of_mem _ h)), get_set]
    have : r ≠ x := fun e => hx (e ▸ List.mem_cons_self)
    simp [this]

/-! ## From a row outside the mask to a consistent valuation -/

/-- Class words are never overwritten, and the mask only grows. -/
private theorem evalCone_grow {s : State} {strict : Bool} :
    ∀ (gs : List Nat) (σ : ClassWords) (d : Word) (σ' : ClassWords) (d' : Word),
      evalCone s strict gs σ d = some (σ', d') →
      (∀ x w, σ.get x = some w → σ'.get x = some w) ∧
        (∀ m, d.getLsbD m = true → d'.getLsbD m = true) := by
  intro gs
  induction gs with
  | nil =>
    intro σ d σ' d' h
    simp only [evalCone] at h
    cases h; exact ⟨fun _ _ h => h, fun _ h => h⟩
  | cons g gs ih =>
    intro σ d σ' d' h
    simp only [evalCone] at h
    split at h
    · split at h
      · split at h
        · rename_i hnone
          obtain ⟨h1, h2⟩ := ih _ _ _ _ h
          refine ⟨fun x w hx => h1 x w ?_, h2⟩
          rw [get_set]
          split
          · rename_i e; subst e; rw [hnone] at hx; cases hx
          · exact hx
        · split at h
          · exact ih _ _ _ _ h
          · split at h
            · cases h
            · obtain ⟨h1, h2⟩ := ih _ _ _ _ h
              exact ⟨h1, fun m hm => h2 m (by simp [hm])⟩
      · cases h
    · cases h

/-- Every evaluated gate satisfies the NAND relation between the final words at every
row outside the final mask. -/
private theorem evalCone_gates {s : State} {strict : Bool} :
    ∀ (gs : List Nat) (σ : ClassWords) (d : Word) (σ' : ClassWords) (d' : Word),
      evalCone s strict gs σ d = some (σ', d') →
      ∀ g ∈ gs, ∀ a b, s.defs.get g = some (.nand a b) →
        ∃ wa wb wg, σ'.get (s.find a) = some wa ∧ σ'.get (s.find b) = some wb ∧
          σ'.get (s.find g) = some wg ∧
          ∀ m, d'.getLsbD m = false → wg.getLsbD m = (~~~(wa &&& wb)).getLsbD m := by
  intro gs
  induction gs with
  | nil => intro _ _ _ _ _ g hg; simp at hg
  | cons g gs ih =>
    intro σ d σ' d' h g' hg' a' b' hdef
    have hgrow := evalCone_grow (strict := strict) (g :: gs) σ d σ' d' h
    simp only [evalCone] at h
    split at h
    · rename_i a b hg
      split at h
      · rename_i wa wb ha hb
        rcases List.mem_cons.mp hg' with rfl | hmem
        · rw [hg] at hdef
          cases hdef
          have hA := hgrow.1 _ _ ha
          have hB := hgrow.1 _ _ hb
          split at h
          · refine ⟨wa, wb, ~~~(wa &&& wb), hA, hB,
              (evalCone_grow gs _ _ _ _ h).1 _ _ ?_, fun _ _ => rfl⟩
            rw [get_set]; simp
          · rename_i old hold
            refine ⟨wa, wb, old, hA, hB, hgrow.1 _ _ hold, ?_⟩
            split at h
            · rename_i e; subst e; exact fun _ _ => rfl
            · split at h
              · cases h
              · intro m hm
                have hgr := (evalCone_grow gs _ _ _ _ h).2 m
                cases hx : (d ||| (old ^^^ ~~~(wa &&& wb))).getLsbD m
                · simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, Bool.or_eq_false_iff] at hx
                  have hx2 := hx.2
                  generalize old.getLsbD m = p at hx2 ⊢
                  generalize (~~~(wa &&& wb)).getLsbD m = q at hx2 ⊢
                  cases p <;> cases q <;> simp_all
                · rw [hgr hx] at hm; cases hm
        · split at h
          · exact ih _ _ _ _ h g' hmem a' b' hdef
          · split at h
            · exact ih _ _ _ _ h g' hmem a' b' hdef
            · split at h
              · cases h
              · exact ih _ _ _ _ h g' hmem a' b' hdef
      · cases h
    · cases h

/-! ## The verdict of the pair test -/

/-- Exact characterisation of the conflict-mask verdict. Let the cut have at most six
wires, none in the class of a constant, and let the two constants lie in different
classes. If the conflict-mask evaluation of the cone from the seeded table returns the
class words `σ` and the mask `d`, then two class words agree outside `d` exactly when
every valuation consistent with the cone gives their two classes the same value. -/
theorem mask_entailment {s : State} {cut cone : List Nat} {σ : ClassWords} {d : Word}
    (hlen : cut.length ≤ 6) (h0 : s.find 0 ∉ cut.map s.find) (h1 : s.find 1 ∉ cut.map s.find)
    (h01 : s.find 0 ≠ s.find 1)
    (hc : evalCone s false cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 = some (σ, d))
    {x y : Nat} {wx wy : Word} (hx : σ.get x = some wx) (hy : σ.get y = some wy) :
    ((wx ^^^ wy) &&& ~~~d) = 0#64 ↔ ∀ β, Consistent s cone β → β x = β y := by
  constructor
  · intro hz β hβ
    obtain ⟨hb0, hb1, hbg⟩ := hβ
    let reps := cut.map s.find
    let m := mval β reps
    have hlen' : reps.length ≤ 6 := by simpa [reps] using hlen
    obtain ⟨hlt, hbits, _⟩ := mval_spec β reps hlen'
    have hm : m < 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) hlen')
    obtain ⟨hrow, hdm⟩ := seeded_cone_invariant (fun z w => w.getLsbD m = β z) (· = m)
      (by simp [hb0]) (by rw [hb1, BitVec.getLsbD_allOnes]; exact decide_eq_true hm)
      (fun k hk => by
        have := hbits k (by simpa [reps] using hk)
        simpa [reps] using this)
      (fun g hg a b wa wb hdef ha hb => by
        show _ = _
        rw [hbg g hg a b hdef, ← ha, ← hb]; simp [hm])
      (fun _ _ _ h h' n hn => by subst hn; rw [h, h']) hc
    have hdm := hdm m rfl
    have hbx := hrow x wx hx
    have hby := hrow y wy hy
    have hb := congrArg (fun z : Word => z.getLsbD m) hz
    simp [hm] at hb
    rw [← hbx, ← hby, BitVec.getLsbD_eq_getElem hm, BitVec.getLsbD_eq_getElem hm]
    rw [BitVec.getLsbD_eq_getElem hm] at hdm
    by_cases hne : wx[m] = wy[m]
    · exact hne
    · rw [hb hne] at hdm; cases hdm
  · intro H
    apply BitVec.eq_of_getLsbD_eq
    intro m hm
    cases hdm : d.getLsbD m
    · have hgrow := (evalCone_grow cone _ _ σ d hc).1
      have hget : ∀ r w, σ.get r = some w → ((σ.get r).getD 0#64).getLsbD m = w.getLsbD m := by
        intro r w hr; rw [hr]; rfl
      have hβ : Consistent s cone (fun r => ((σ.get r).getD 0#64).getLsbD m) := by
        refine ⟨?_, ?_, ?_⟩
        · have : σ.get (s.find 0) = some 0#64 := by
            apply hgrow
            rw [seed_get_of_not_mem _ _ _ _ h0, get_set, get_set]
            simp [Ne.symm h01]
          dsimp only; rw [hget _ _ this]; simp
        · have : σ.get (s.find 1) = some (BitVec.allOnes 64) := by
            apply hgrow
            rw [seed_get_of_not_mem _ _ _ _ h1, get_set]
            simp
          dsimp only; rw [hget _ _ this, BitVec.getLsbD_allOnes]; exact decide_eq_true hm
        · intro g hg a b hdef
          obtain ⟨wa, wb, wg, ha, hb, hgw, hrel⟩ := evalCone_gates cone _ _ σ d hc g hg a b hdef
          dsimp only; rw [hget _ _ ha, hget _ _ hb, hget _ _ hgw, hrel m hdm]
          simp [hm]
      have := H _ hβ
      rw [hget _ _ hx, hget _ _ hy] at this
      simp [hdm, this]
    · simp [hdm]

/-! ## The single-write rule and the empty mask -/

/-- The single-write evaluation of a cone succeeds exactly when the conflict-mask
evaluation from the empty mask succeeds with the empty mask, and both then return the
same class words. -/
theorem strict_iff_empty_mask (s : State) (σ : ClassWords) (gs : List Nat) (r : ClassWords × Word) :
    evalCone s true gs σ 0#64 = some r ↔ evalCone s false gs σ 0#64 = some r ∧ r.2 = 0#64 := by
  induction gs generalizing σ with
  | nil =>
    simp only [evalCone]
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · intro h; exact h.1
  | cons g gs ih =>
    simp only [evalCone]
    cases hg : s.defs.get g with
    | none => simp
    | some df =>
      cases df with
      | const => simp
      | input => simp
      | nand a b =>
        simp only
        cases ha : σ.get (s.find a) <;> cases hb : σ.get (s.find b) <;> simp only <;>
          try simp
        rename_i wa wb
        cases hc : σ.get (s.find g) with
        | none => exact ih _
        | some old =>
          simp only
          by_cases heq : old = ~~~(wa &&& wb)
          · simp only [heq, ite_true]; exact ih _
          · simp only [heq, ite_false, reduceCtorEq, false_iff]
            intro ⟨h, hr⟩
            obtain ⟨m, hm, hne⟩ : ∃ m, m < 64 ∧ old.getLsbD m ≠ (~~~(wa &&& wb)).getLsbD m := by
              apply Classical.byContradiction
              intro hall
              exact heq (BitVec.eq_of_getLsbD_eq fun m hm =>
                Classical.byContradiction fun hn => hall ⟨m, hm, hn⟩)
            have hgr := (evalCone_grow (strict := false) gs _ _ _ _ h).2 m
            rw [hr] at hgr
            have : (old ^^^ ~~~(wa &&& wb)).getLsbD m = true := by
              simp only [BitVec.getLsbD_xor]
              cases h1 : old.getLsbD m <;> cases h2 : (~~~(wa &&& wb)).getLsbD m <;>
                simp_all
            have := hgr this
            simp at this

/-! ## None of the four hypotheses can be dropped

`verdict s cut cone x y` runs the conflict-mask evaluation from the seeded table and
tests the words of `x` and `y` outside the mask. In each example below exactly one
hypothesis of `mask_entailment` fails and the equivalence fails with it. The examples are
kernel-checked `example`s, not registered theorems.

* Seven cut wires on seven inputs, empty cone: the seventh cut class receives the zero
  word, the same word as the class of `0`, but a consistent valuation separates them.
* Cut `[0]` and the gate `3 = NAND(0, 0)`: the words of `3` and `1` differ, yet every
  consistent valuation gives `3` the value `true`. Cut `[1]` and `3 = NAND(1, 1)` behave
  the same way with `3` and `0`.
* A table in which `1` points to `0`: no valuation is consistent, yet two class words
  differ.

The first example checks that all hypotheses hold together, for the cut `[2]` and the
gate `3 = NAND(2, 2)`.

The tables need not be well formed and the calls need not pass the checks of `evalMerge`,
so the examples are about arbitrary tables. For a call that `evalMerge` accepts on a
well-formed state, `evalMerge` checks the cut length and that no cut wire lies in the class
of a constant. On a well-formed state the two constants also lie in distinct classes:
`run_sound` applied to the empty run gives wires of one class equal values, and
`sem_spec` gives `0` and `1` different values. This consequence is not stated as a
separate theorem. -/

private def verdict (s : State) (cut cone : List Nat) (x y : Nat) : Option Bool :=
  match evalCone s false cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 with
  | some (σ, d) =>
    match σ.get x, σ.get y with
    | some wx, some wy => some (((wx ^^^ wy) &&& ~~~d) == 0#64)
    | _, _ => none
  | none => none

private def gate (a : Nat) : State := ((State.init 1).positNand a a).getD default

private def merged : State :=
  { size := 3, defs := (State.init 1).defs, parent := ((Tree.leaf.set 0 0).set 1 0).set 2 2 }

example : ∃ σ d, [2].length ≤ 6 ∧ (gate 2).find 0 ∉ [2].map (gate 2).find ∧
    (gate 2).find 1 ∉ [2].map (gate 2).find ∧ (gate 2).find 0 ≠ (gate 2).find 1 ∧
    evalCone (gate 2) false [3] (seed ([2].map (gate 2).find) 0
      ((Tree.leaf.set ((gate 2).find 0) 0#64).set ((gate 2).find 1) (BitVec.allOnes 64))) 0#64 =
      some (σ, d) :=
  ⟨_, _, by decide, by decide, by decide, by decide, rfl⟩

example : verdict (State.init 7) [2, 3, 4, 5, 6, 7, 8] [] 8 0 = some true ∧
    ¬ ∀ β, Consistent (State.init 7) [] β → β 8 = β 0 := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (fun i => decide (i = 1) || decide (i = 8)) ⟨by decide, by decide, by simp⟩
  revert this; decide

example : verdict (gate 0) [0] [3] 3 1 = some false ∧
    ∀ β, Consistent (gate 0) [3] β → β 3 = β 1 := by
  refine ⟨by decide, fun β ⟨h0, h1, hg⟩ => ?_⟩
  have e : ∀ w, w < 4 → (gate 0).find w = w := by decide
  have := hg 3 (by simp) 0 0 (by decide)
  rw [e 0 (by decide), e 3 (by decide)] at this
  rw [e 0 (by decide)] at h0
  rw [e 1 (by decide)] at h1
  rw [this, h0, h1]; rfl

example : verdict (gate 1) [1] [3] 3 0 = some false ∧
    ∀ β, Consistent (gate 1) [3] β → β 3 = β 0 := by
  refine ⟨by decide, fun β ⟨h0, h1, hg⟩ => ?_⟩
  have e : ∀ w, w < 4 → (gate 1).find w = w := by decide
  have := hg 3 (by simp) 1 1 (by decide)
  rw [e 1 (by decide), e 3 (by decide)] at this
  rw [e 0 (by decide)] at h0
  rw [e 1 (by decide)] at h1
  rw [this, h0, h1]; rfl

example : merged.find 1 = merged.find 0 ∧ verdict merged [2] [] 0 2 = some false ∧
    ∀ β, ¬ Consistent merged [] β := by
  refine ⟨by decide, by decide, fun β ⟨h0, h1, _⟩ => ?_⟩
  rw [show merged.find 1 = merged.find 0 by decide, h0] at h1
  cases h1

end D5.S0.Computability.NandEvalMerge.MaskEntailment
