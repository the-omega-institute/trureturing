/- GID: D5/S3/Quantum/Algebra/AffineWalsh/SignedCharacterReadout
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/SignedCharacterReadout
   mirror-E: none(waiver:abstract-signed-character-queries)
   anchors: []
   utility: none
   digest: Signed quarter-turn words and the adaptive readout obstruction for full-support binary characters. -/

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! Positive signed quarter-turn words and sampled binary character columns. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh.SignedCharacterReadout

namespace StarTurns

variable {I : Type*} [DecidableEq I]

/-- A quarter turn in the two named coordinates, acting on columns. -/
def turn (a b : I) : Function.End (I → ℚ) :=
  fun v i => if i = a then v b else if i = b then -v a else v i

/-- The multiplicative closure of the quarter turns based at an anchor. -/
def words (o : I) (S : Set I) : Submonoid (Function.End (I → ℚ)) :=
  Submonoid.closure (turn o '' S)

private theorem plane_mem (o a b : I) (S : Set I)
    (ha : a ∈ S) (hb : b ∈ S) (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    turn a b ∈ words o S := by
  have ma : turn o a ∈ words o S := Submonoid.subset_closure ⟨a, ha, rfl⟩
  have mb : turn o b ∈ words o S := Submonoid.subset_closure ⟨b, hb, rfl⟩
  have he : turn a b = (turn o a ^ 3) * turn o b * turn o a := by
    funext v i
    change turn a b v i = turn o a (turn o a (turn o a (turn o b (turn o a v)))) i
    by_cases hi : i = o
    · subst i; simp [turn, *, eq_comm]
    by_cases hi' : i = a
    · subst i; simp [turn, *, eq_comm]
    by_cases hi'' : i = b
    · subst i; simp [turn, *, eq_comm]
    simp [turn, hi, hi', hi'']
  rw [he]
  exact mul_mem (mul_mem (pow_mem ma 3) mb) ma

def signed (e : Bool) (x : ℚ) := if e then x else -x

def doubleExchange (a b c d : I) (e f : Bool) : Function.End (I → ℚ) :=
  fun v i => if i = a then signed e (v b) else if i = b then signed e (v a)
    else if i = c then signed f (v d) else if i = d then signed f (v c) else v i

/-- Two disjoint signed exchanges belong to the positive-word monoid. -/
theorem doubleExchange_mem (o a b c d : I) (S : Set I)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hoa : o ≠ a) (hob : o ≠ b) (hoc : o ≠ c) (hod : o ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e f : Bool) :
    doubleExchange a b c d e f ∈ words o S := by
  have ab := plane_mem o a b S ha hb hoa hob hab
  have cd := plane_mem o c d S hc hd hoc hod hcd
  let u := if e then b else a
  let w := if f then d else c
  have hU : u ∈ S := by cases e <;> assumption
  have hW : w ∈ S := by cases f <;> assumption
  have hou : o ≠ u := by cases e <;> assumption
  have how : o ≠ w := by cases f <;> assumption
  have huw : u ≠ w := by cases e <;> cases f <;> assumption
  have uw := plane_mem o u w S hU hW hou how huw
  have he : doubleExchange a b c d e f = (turn u w ^ 2) * turn a b * turn c d := by
    funext v i
    change doubleExchange a b c d e f v i =
      turn u w (turn u w (turn a b (turn c d v))) i
    by_cases ia : i = a
    · subst i; cases e <;> cases f <;> simp [u, w, doubleExchange, signed, turn, *, eq_comm]
    by_cases ib : i = b
    · subst i; cases e <;> cases f <;> simp [u, w, doubleExchange, signed, turn, *, eq_comm]
    by_cases ic : i = c
    · subst i; cases e <;> cases f <;> simp [u, w, doubleExchange, signed, turn, *, eq_comm]
    by_cases id : i = d
    · subst i; cases e <;> cases f <;> simp [u, w, doubleExchange, signed, turn, *, eq_comm]
    cases e <;> cases f <;> simp [u, w, doubleExchange, turn, ia, ib, ic, id]
  rw [he]
  exact mul_mem (mul_mem (pow_mem uw 2) ab) cd

/-- Two disjoint signed row collisions leave a nonidentity word invisible. -/
theorem hidden_word (o a b c d : I) (S : Set I)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hoa : o ≠ a) (hob : o ≠ b) (hoc : o ≠ c) (hod : o ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e f : Bool)
    {J : Type*} (col : J → I → ℚ) :
    doubleExchange a b c d e f ∈ words o S ∧
      doubleExchange a b c d e f ≠ (1 : Function.End (I → ℚ)) ∧
      ((∀ j, doubleExchange a b c d e f (col j) = col j) ↔
        (∀ j, col j a = signed e (col j b)) ∧
          (∀ j, col j c = signed f (col j d))) := by
  refine ⟨doubleExchange_mem o a b c d S ha hb hc hd hoa hob hoc hod hab hac had hbc hbd hcd e f,
    ?_, ?_⟩
  · intro h
    let v : I → ℚ := fun i => if i = a then 1 else 0
    have he := congrFun (congrFun h v) a
    change doubleExchange a b c d e f v a = v a at he
    simp [doubleExchange, signed, v, Ne.symm hab] at he
  · constructor
    · intro hfix
      constructor
      · intro j
        simpa [doubleExchange] using (congrFun (hfix j) a).symm
      · intro j
        simpa [doubleExchange, Ne.symm hac, Ne.symm hbc] using (congrFun (hfix j) c).symm
    rintro ⟨h₁,h₂⟩ j
    funext i
    by_cases ia : i = a
    · subst i; simpa [doubleExchange] using (h₁ j).symm
    by_cases ib : i = b
    · subst i
      simp only [doubleExchange, Ne.symm hab, ↓reduceIte]
      rw [h₁ j]
      cases e <;> simp [signed]
    by_cases ic : i = c
    · subst i; simpa [doubleExchange, Ne.symm hac, Ne.symm hbc] using (h₂ j).symm
    by_cases id : i = d
    · subst i
      simp only [doubleExchange, Ne.symm had, Ne.symm hbd, Ne.symm hcd, ↓reduceIte]
      rw [h₂ j]
      cases f <;> simp [signed]
    simp [doubleExchange, ia, ib, ic, id]


end StarTurns

open scoped BigOperators

namespace BlockCharacters

abbrev Block := Fin 2 → ZMod 2
abbrev Word (k : ℕ) := Fin k → Block

def full {k : ℕ} (a : Word k) : Prop := ∀ i, a i ≠ 0

def phase {k : ℕ} (r x : Word k) : ZMod 2 := ∑ i, ∑ j, r i j * x i j

private theorem phase_add {k : ℕ} (r s x : Word k) :
    phase (r + s) x = phase r x + phase s x := by
  simp [phase, add_mul, Finset.sum_add_distrib]

private theorem phase_sub {k : ℕ} (r x y : Word k) :
    phase r (x - y) = phase r x - phase r y := by
  simp [phase, mul_sub, Finset.sum_sub_distrib]

private theorem add_sub_phase {k : ℕ} (r s x y : Word k) :
    phase (r - s) (x-y) = phase r (x-y) - phase s (x-y) := by
  simp [phase, sub_mul, Finset.sum_sub_distrib]

private theorem constant_difference {k : ℕ} (hk : 0 < k) (S : Finset (Word k))
    (hS : S.card ≤ 2 * k) :
    ∃ r : Word k, r ≠ 0 ∧ ∃ e : ZMod 2, ∀ x ∈ S, phase r x = e := by
  classical
  by_cases hEmpty : S = ∅
  · refine ⟨fun _ _ => 1, ?_, 0, ?_⟩
    · intro h
      have h' := congrFun (congrFun h ⟨0,hk⟩) (0 : Fin 2)
      change (1 : ZMod 2) = 0 at h'
      exact one_ne_zero h'
    · simp [hEmpty]
  obtain ⟨x₀,hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let signature : Word k → (↥(S.erase x₀) → ZMod 2) :=
    fun r q => phase r (q.val - x₀)
  have notinj : ¬ Function.Injective signature := by
    intro hinj
    have h := Fintype.card_le_of_injective signature hinj
    have hc : (S.erase x₀).card < 2*k := by
      rw [Finset.card_erase_of_mem hx₀]
      have hp := Finset.card_pos.mpr ⟨x₀,hx₀⟩
      omega
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe] at h
    rw [← pow_mul] at h
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hc)) (by simpa [Nat.mul_comm] using h)
  obtain ⟨r,s,hrs,hn⟩ := Function.not_injective_iff.mp notinj
  refine ⟨r-s, sub_ne_zero.mpr hn, phase (r-s) x₀, ?_⟩
  intro x hx
  by_cases he : x = x₀
  · simp [he]
  have hx' : x ∈ S.erase x₀ := Finset.mem_erase.mpr ⟨he,hx⟩
  have hh := congrFun hrs ⟨x,hx'⟩
  change phase r (x-x₀) = phase s (x-x₀) at hh
  have hz : phase (r-s) (x-x₀) = 0 := by rw [add_sub_phase,hh,sub_self]
  rwa [phase_sub, sub_eq_zero] at hz

private theorem twoPairs {k : ℕ} (hk : 2 ≤ k) {r : Word k} (hr : r ≠ 0) :
    ∃ a b c d : Word k,
      full a ∧ full b ∧ full c ∧ full d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      b = a+r ∧ d = c+r := by
  classical
  have hri : ∃ i, r i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  obtain ⟨i,hi⟩ := hri
  have hj : ∃ j : Fin k, j ≠ i := by
    by_contra! he
    have eq : (⟨0, by omega⟩ : Fin k) = ⟨1,by omega⟩ :=
      (he ⟨0,by omega⟩).trans (he ⟨1,by omega⟩).symm
    have e := congrArg Fin.val eq
    exact Nat.zero_ne_one e
  obtain ⟨j,hji⟩ := hj
  have block_choices (s : Block) :
      ∃ a c : Block, a ≠ 0 ∧ a+s ≠ 0 ∧ c ≠ 0 ∧ c+s ≠ 0 ∧ a ≠ c := by
    revert s
    decide +kernel
  choose a c ha hb hc hd hac using fun q => block_choices (r q)
  let p : Word k := fun q => if q = j then c q else a q
  have ha_ne_b : a ≠ a+r := by
    intro eq
    have e := congrFun eq i
    exact hi (add_left_cancel (a := a i) (b := r i) (c := 0) (by simpa using e.symm))
  have hap : a ≠ p := by
    intro eq
    exact hac j (by simpa [p] using congrFun eq j)
  have had' : a ≠ p+r := by
    intro eq
    have e := congrFun eq i
    exact hi (add_left_cancel (a := a i) (b := r i) (c := 0) (by simpa [p,Ne.symm hji] using e.symm))
  have hbp : a+r ≠ p := by
    intro eq
    have e := congrFun eq i
    exact hi (add_left_cancel (a := a i) (b := r i) (c := 0) (by simpa [p,Ne.symm hji] using e))
  have hbd' : a+r ≠ p+r := fun e => hap (add_right_cancel e)
  have hpd : p ≠ p+r := by
    intro e
    exact hr (add_left_cancel (a := p) (b := r) (c := 0) (by simpa using e.symm))
  refine ⟨a,a+r,p,p+r,ha,hb,?_,?_,ha_ne_b,hap,had',hbp,hbd',hpd,rfl,rfl⟩
  · intro q; by_cases hq : q=j <;> simp [p,hq,ha,hc]
  · intro q; by_cases hq : q=j <;> simp [p,hq,hb,hd]

/-- At most twice the block count of sampled points leaves two disjoint pairs of
full-support characters with a common relative phase. -/
theorem collision_pairs {k : ℕ} (hk : 2 ≤ k) (S : Finset (Word k)) (hS : S.card ≤ 2*k) :
    ∃ a b c d r : Word k, ∃ e : ZMod 2,
      r ≠ 0 ∧ b = a+r ∧ d = c+r ∧
      full a ∧ full b ∧ full c ∧ full d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ x ∈ S, phase r x = e ∧ phase b x = phase a x + e ∧ phase d x = phase c x + e := by
  obtain ⟨r,hr,e,he⟩ := constant_difference (by omega) S hS
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,rfl,rfl⟩ := twoPairs hk hr
  exact ⟨a,a+r,c,c+r,r,e,hr,rfl,rfl,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,
    fun x hx => by simp [phase_add,he x hx]⟩

end BlockCharacters

namespace StarTurns

open BlockCharacters

def character {k : ℕ} (a x : Word k) : ℚ := if phase a x = 0 then 1 else -1

private theorem full_ne_zero {k : ℕ} (hk : 0 < k) {a : Word k} (ha : full a) : 0 ≠ a :=
  fun e => ha ⟨0,hk⟩ (congrFun e.symm _)

/-- No more than twice the block count of signed character columns identifies every
anchor-quarter-turn word. Arbitrary column scalings preserve the obstruction. -/
theorem character_collision {k : ℕ} (hk : 2 ≤ k) (S : Finset (Word k))
    (hS : S.card ≤ 2*k) (weight : Word k → ℚ) :
    ∃ U ∈ words (0 : Word k) {a | full a}, U ≠ (1 : Function.End (Word k → ℚ)) ∧
      ∀ x ∈ S, U (fun a => weight x * character a x) = fun a => weight x * character a x := by
  obtain ⟨a,b,c,d,_,e,_,_,_,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,he⟩ :=
    collision_pairs hk S hS
  have character_add (a b : ZMod 2) :
      (if a + b = 0 then (1 : ℚ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    revert a b
    decide +kernel
  let sign := decide (e=0)
  have h₁ (x : ↥S) :
      weight x * character b x = signed sign (weight x * character a x) := by
    unfold character
    rw [(he x x.property).2.1, character_add]
    by_cases hs : e=0 <;> simp [signed,sign,hs]
  have h₂ (x : ↥S) :
      weight x * character d x = signed sign (weight x * character c x) := by
    unfold character
    rw [(he x x.property).2.2, character_add]
    by_cases hs : e=0 <;> simp [signed,sign,hs]
  have p : 0 < k := by omega
  obtain ⟨hU,hn,hfix⟩ :=
    hidden_word 0 b a d c {a | full a} hb ha hd hc
      (full_ne_zero p hb) (full_ne_zero p ha) (full_ne_zero p hd) (full_ne_zero p hc)
      hab.symm hbd hbc had hac hcd.symm sign sign
      (fun x : ↥S => fun a => weight x * character a x)
  exact ⟨doubleExchange b a d c sign sign,hU,hn,fun x hx => hfix.mpr ⟨h₁,h₂⟩ ⟨x,hx⟩⟩

end StarTurns

namespace ColumnQueries

variable {I V : Type*}

def history (policy : List V → I) (read : I → V) : Nat → List V
  | 0 => []
  | n+1 => let h := history policy read n; h ++ [read (policy h)]

def visited [DecidableEq I] (policy : List V → I) (read : I → V) : Nat → Finset I
  | 0 => ∅
  | n+1 => insert (policy (history policy read n)) (visited policy read n)

theorem card_visited [DecidableEq I] (policy : List V → I) (read : I → V)
    (n : Nat) : (visited policy read n).card ≤ n := by
  induction n with
  | zero => simp [visited]
  | succ n ih =>
      simp only [visited]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem history_eq [DecidableEq I] (policy : List V → I) (read other : I → V)
    (n : Nat) :
    history policy other n = history policy read n ↔
      ∀ i ∈ visited policy read n, other i = read i := by
  induction n with
  | zero => simp [history, visited]
  | succ n ih =>
      constructor
      · intro h
        change history policy other n ++ [other (policy (history policy other n))] =
          history policy read n ++ [read (policy (history policy read n))] at h
        have hp := List.append_inj_left' h rfl
        have hq := List.append_inj_right' h rfl
        rw [hp] at hq
        have hlast : other (policy (history policy read n)) = read (policy (history policy read n)) :=
          (List.cons.inj hq).1
        intro i hi
        rcases Finset.mem_insert.mp hi with he | he
        · rwa [he]
        · exact ih.mp hp i he
      · intro h
        have hprev : ∀ i ∈ visited policy read n, other i = read i := fun i hi =>
          h i (Finset.mem_insert_of_mem hi)
        have hcur := h _ (Finset.mem_insert_self _ _)
        change history policy other n ++ [other (policy (history policy other n))] =
          history policy read n ++ [read (policy (history policy read n))]
        rw [ih.mpr hprev, hcur]

/-- The lower bound also applies to deterministic adaptive column queries. -/
theorem adaptive_character_collision {k : ℕ} (hk : 2 ≤ k)
    (policy : List (BlockCharacters.Word k → ℚ) → BlockCharacters.Word k)
    (weight : BlockCharacters.Word k → ℚ) (n : ℕ) (hn : n ≤ 2*k) :
    ∃ U ∈ StarTurns.words (0 : BlockCharacters.Word k) {a | BlockCharacters.full a},
      U ≠ 1 ∧ history policy (fun x => U (fun a => weight x * StarTurns.character a x)) n =
        history policy (fun x a => weight x * StarTurns.character a x) n := by
  classical
  let read : BlockCharacters.Word k → BlockCharacters.Word k → ℚ :=
    fun x a => weight x * StarTurns.character a x
  let S := visited policy read n
  obtain ⟨U,hU,hne,hfix⟩ := StarTurns.character_collision hk S
    ((card_visited _ _ _).trans hn) weight
  exact ⟨U,hU,hne,(history_eq policy read (fun x => U (read x)) n).mpr hfix⟩

end ColumnQueries

end D5.S3.Quantum.Algebra.AffineWalsh.SignedCharacterReadout
