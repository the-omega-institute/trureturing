/- GID: D5/S0/Computability/NandEvalMerge/MaskEntailment
   generality: G
   mirror-B: D5/B/S0/Computability/NandEvalMerge/MaskEntailment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two class words agree outside the conflict mask exactly when every valuation consistent with the cone gives their classes the same value, and the single-write evaluation succeeds exactly when the conflict mask stays empty; both rest on a general invariant of the seeded cone evaluation. -/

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

Both directions rest on `seeded_cone_invariant`: any relation between class keys and
words that holds for the seeded words and is preserved by the cone gates holds for every
final class word, and the mask stays zero at every lane where two related words of one key
must agree.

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

/-! ## Tries -/

private theorem get_children {α : Type} (t : Tree α) (j : Nat) :
    t.get j = (if j = 0 then t.children.1 else if j % 2 = 1 then t.children.2.1.get (j / 2)
      else t.children.2.2.get (j / 2 - 1)) := by
  cases t with
  | leaf => simp [Tree.get, Tree.children]
  | node v l r => simp [Tree.get, Tree.children]

private theorem get_setF {α : Type} : ∀ (fuel : Nat) (t : Tree α) (i j : Nat) (x : α),
    i + 1 < 2 ^ fuel → (t.setF fuel i x).get j = if i = j then some x else t.get j := by
  intro fuel
  induction fuel with
  | zero => intro t i j x h; simp at h
  | succ f ih =>
    intro t i j x h
    rw [get_children t j]
    obtain ⟨v, l, r, hc⟩ : ∃ v l r, t.children = (v, l, r) := ⟨_, _, _, rfl⟩
    simp only [Tree.setF, hc]
    have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp [Tree.get]
      · simp [Tree.get, hj]; omega
    · by_cases ho : i % 2 = 1
      · have hlt : i / 2 + 1 < 2 ^ f := by omega
        by_cases hj : j = 0
        · subst hj; simp [Tree.get, hi, ho]
        · by_cases hjo : j % 2 = 1
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            rw [ih l (i / 2) (j / 2) x hlt]
            have : (i / 2 = j / 2) ↔ (i = j) := by omega
            by_cases e : i = j <;> simp [e, this]
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            have : i ≠ j := by omega
            simp [this]
      · have hlt : i / 2 - 1 + 1 < 2 ^ f := by omega
        by_cases hj : j = 0
        · subst hj; simp [Tree.get, hi, ho]
        · by_cases hjo : j % 2 = 1
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            have : i ≠ j := by omega
            simp [this]
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false]
            rw [ih r (i / 2 - 1) (j / 2 - 1) x hlt]
            have : (i / 2 - 1 = j / 2 - 1) ↔ (i = j) := by omega
            by_cases e : i = j <;> simp [e, this]

private theorem get_set {α : Type} (t : Tree α) (i j : Nat) (x : α) :
    (t.set i x).get j = if i = j then some x else t.get j :=
  get_setF (i + 1) t i j x Nat.lt_two_pow_self

private theorem seed_get_of_not_mem : ∀ (rs : List Nat) (j : Nat) (σ : Sigma) (x : Nat),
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

/-! ## Truth-table rows -/

private theorem basis_bit_fin : ∀ j : Fin 6, ∀ m : Fin 64,
    (basis j.val).getLsbD m.val = m.val.testBit j.val := by
  decide

private theorem basis_bit (j m : Nat) (hj : j < 6) (hm : m < 64) :
    (basis j).getLsbD m = m.testBit j :=
  basis_bit_fin ⟨j, hj⟩ ⟨m, hm⟩

/-- The truth-table row selected by the values `S` of the listed classes. -/
private def mval (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | r :: rs => (if S r then 1 else 0) + 2 * mval S rs

private theorem mval_lt (S : Nat → Bool) : ∀ rs : List Nat, mval S rs < 2 ^ rs.length := by
  intro rs
  induction rs with
  | nil => simp [mval]
  | cons r rs ih =>
    simp only [mval, List.length_cons, Nat.pow_succ]
    split <;> omega

private theorem mval_bit (S : Nat → Bool) : ∀ (rs : List Nat) (k : Nat) (hk : k < rs.length),
    (mval S rs).testBit k = S rs[k] := by
  intro rs
  induction rs with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [mval, Nat.testBit_zero, List.getElem_cons_zero]
      cases S r <;> simp <;> omega
    | succ k =>
      rw [Nat.testBit_succ]
      have : ((if S r then 1 else 0) + 2 * mval S rs) / 2 = mval S rs := by split <;> omega
      simp only [mval, this, List.getElem_cons_succ]
      exact ih k (by simp at hk; omega)

/-! ## An invariant along the cone -/

/-- Every class word satisfies `Q`. -/
private def Inv (Q : Nat → Word → Prop) (σ : Sigma) : Prop :=
  ∀ x w, σ.get x = some w → Q x w

private theorem Inv.set {Q : Nat → Word → Prop} {σ : Sigma} (hI : Inv Q σ)
    {x : Nat} {w : Word} (hw : Q x w) : Inv Q (σ.set x w) := by
  intro y v hy
  rw [get_set] at hy
  split at hy
  · rename_i h; cases hy; subst h; exact hw
  · exact hI y v hy

private theorem inv_seed (Q : Nat → Word → Prop) :
    ∀ (rs : List Nat) (j : Nat) (σ : Sigma), Inv Q σ →
      (∀ (k : Nat) (hk : k < rs.length), Q rs[k] (basis (j + k))) → Inv Q (seed rs j σ) := by
  intro rs
  induction rs with
  | nil => intro j σ hI _; exact hI
  | cons r rs ih =>
    intro j σ hI hb
    simp only [seed]
    apply ih
    · have h0 := hb 0 (by simp)
      rw [Nat.add_zero, List.getElem_cons_zero] at h0
      exact hI.set h0
    · intro k hk
      have := hb (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

private theorem inv_cone {s : State} {strict : Bool} (Q : Nat → Word → Prop) (L : Nat → Prop)
    (hlane : ∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m) :
    ∀ (gs : List Nat), (∀ g ∈ gs, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
        Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb))) →
      ∀ (σ : Sigma) (d : Word) (σ' : Sigma) (d' : Word),
      evalCone s strict gs σ d = some (σ', d') → Inv Q σ → (∀ m, L m → d.getLsbD m = false) →
      Inv Q σ' ∧ ∀ m, L m → d'.getLsbD m = false := by
  intro gs
  induction gs with
  | nil =>
    intro _ σ d σ' d' h hI hd
    simp only [evalCone] at h
    cases h; exact ⟨hI, hd⟩
  | cons g gs ih =>
    intro hgate σ d σ' d' h hI hd
    have hgate' := fun g' hg' => hgate g' (List.mem_cons_of_mem _ hg')
    simp only [evalCone] at h
    split at h
    · rename_i a b hg
      split at h
      · rename_i wa wb ha hb
        have hw := hgate g List.mem_cons_self a b wa wb hg (hI _ _ ha) (hI _ _ hb)
        generalize ~~~(wa &&& wb) = w at h hw
        split at h
        · exact ih hgate' _ _ _ _ h (hI.set hw) hd
        · rename_i old hold
          have hold' := hI _ _ hold
          split at h
          · exact ih hgate' _ _ _ _ h hI hd
          · split at h
            · cases h
            · apply ih hgate' _ _ _ _ h hI
              intro m hm
              simp [hd m hm, hlane _ _ _ hold' hw m hm]
      · cases h
    · cases h

/-- An invariant of the seeded cone evaluation, under either rule. Let `Q` be a relation
between class keys and words that holds for the classes of the constants with the
all-zero and the all-ones word, for the class of the `k`-th cut wire with the `k`-th
basis word, and is preserved by every cone gate. Let every two words related to one key
agree at every lane in `L`. Then every class word of the result is related to its key,
and the mask is zero at every lane in `L`. -/
theorem seeded_cone_invariant {s : State} {strict : Bool} {cut cone : List Nat} {σ : Sigma}
    {d : Word} (Q : Nat → Word → Prop) (L : Nat → Prop)
    (h0 : Q (s.find 0) 0#64) (h1 : Q (s.find 1) (BitVec.allOnes 64))
    (hcut : ∀ (k : Nat) (hk : k < cut.length), Q (s.find cut[k]) (basis k))
    (hgate : ∀ g ∈ cone, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
      Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb)))
    (hlane : ∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m)
    (hc : evalCone s strict cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 = some (σ, d)) :
    (∀ x w, σ.get x = some w → Q x w) ∧ ∀ m, L m → d.getLsbD m = false := by
  have hseed : Inv Q (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) := by
    apply inv_seed
    · intro z w hz
      rw [get_set, get_set] at hz
      split at hz
      · rename_i e; cases hz; subst e; exact h1
      · split at hz
        · rename_i e; cases hz; subst e; exact h0
        · cases hz
    · intro k hk
      rw [Nat.zero_add, List.getElem_map]
      exact hcut k (by simpa using hk)
  exact inv_cone Q L hlane cone hgate _ _ σ d hc hseed (by simp)


/-! ## From a row outside the mask to a consistent valuation -/

/-- Class words are never overwritten, and the mask only grows. -/
private theorem evalCone_grow {s : State} {strict : Bool} :
    ∀ (gs : List Nat) (σ : Sigma) (d : Word) (σ' : Sigma) (d' : Word),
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
    ∀ (gs : List Nat) (σ : Sigma) (d : Word) (σ' : Sigma) (d' : Word),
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
theorem mask_entailment {s : State} {cut cone : List Nat} {σ : Sigma} {d : Word}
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
    have hm : m < 64 := by
      have h1 := mval_lt β reps
      have h2 : 2 ^ reps.length ≤ 2 ^ 6 :=
        Nat.pow_le_pow_right (by decide) (by simp [reps]; omega)
      have : (2 : Nat) ^ 6 = 64 := rfl
      omega
    obtain ⟨hrow, hdm⟩ := seeded_cone_invariant (fun z w => w.getLsbD m = β z) (· = m)
      (by simp [hb0]) (by rw [hb1, BitVec.getLsbD_allOnes]; exact decide_eq_true hm)
      (fun k hk => by
        rw [basis_bit k m (by omega) hm]
        have := mval_bit β reps k (by simpa [reps] using hk)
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
theorem strict_iff_empty_mask (s : State) (σ : Sigma) (gs : List Nat) (r : Sigma × Word) :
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
hypothesis of `mask_entailment` fails and the equivalence fails with it.

* Seven cut wires on seven inputs, empty cone: the seventh cut class receives the zero
  word, the same word as the class of `0`, but a consistent valuation separates them.
* Cut `[0]` and the gate `3 = NAND(0, 0)`: the words of `3` and `1` differ, yet every
  consistent valuation gives `3` the value `true`. Cut `[1]` and `3 = NAND(1, 1)` behave
  the same way with `3` and `0`.
* A table in which `1` points to `0`: no valuation is consistent, yet two class words
  differ.

The first example checks that all hypotheses hold together, for the cut `[2]` and the
gate `3 = NAND(2, 2)`. -/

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
