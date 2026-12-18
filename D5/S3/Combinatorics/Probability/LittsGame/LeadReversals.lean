/- GID: D5/S3/Combinatorics/Probability/LittsGame/LeadReversals
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/LittsGame/LeadReversals
   mirror-E: none(waiver:finite-product-law)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.result; instance=D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.law; result=D5/S3/Combinatorics/Probability/LittsGame/LeadReversals.result
   digest: Two strict finite-horizon lead reversals for equal-probability words in Litt's game. -/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Two finite-horizon lead reversals in Litt's game -/

@[expose] public section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.LittsGame.LeadReversals

/-- A word of fixed length on the ternary alphabet. -/
abbrev Word (n : ℕ) := Fin n → Fin 3

/-- The iid mass of one string. -/
def wordMass {n : ℕ} (p : Fin 3 → ℚ) (x : Word n) : ℚ := ∏ k, p (x k)

/-- An occurrence is tested at every fitting start, including intersecting windows. -/
def hit {n l : ℕ} (w : Word l) (x : Word n) (i : Fin (n + 1 - l)) : Prop :=
  ∀ k : Fin l, x ⟨i.val + k.val, by omega⟩ = w k

instance {n l : ℕ} (w : Word l) (x : Word n) (i : Fin (n + 1 - l)) :
    Decidable (hit w x i) := inferInstanceAs (Decidable (∀ _ : Fin l, _))

/-- The set of all starts at which the word occurs. -/
def starts {n l : ℕ} (w : Word l) (x : Word n) : Finset (Fin (n + 1 - l)) :=
  univ.filter (hit w x)

/-- Sum of iid masses on a finite event. -/
def eventMass {n : ℕ} (p : Fin 3 → ℚ) (E : Word n → Prop) [DecidablePred E] : ℚ :=
  ∑ x : Word n, if E x then wordMass p x else 0

/-- Bob's strict-win probability minus Alice's strict-win probability. -/
def lead (n : ℕ) {l : ℕ} (p : Fin 3 → ℚ) (A B : Word l) : ℚ :=
  eventMass p (fun x : Word n => (starts A x).card < (starts B x).card) -
    eventMass p (fun x : Word n => (starts B x).card < (starts A x).card)

/-- Agreement between the suffix of the earlier word and the prefix of the later word. -/
def agreesAt {l : ℕ} (u v : Word l) (d : ℕ) : Prop :=
  ∀ k : Fin l, if h : d + k.val < l then u ⟨d + k.val, h⟩ = v k else True

instance {l : ℕ} (u v : Word l) (d : ℕ) : Decidable (agreesAt u v d) := by
  unfold agreesAt
  infer_instance

/-- Coefficients of the weighted proper self-overlap polynomial, with letter weights p. -/
def overlapCoeff {l : ℕ} (p : Fin 3 → ℚ) (w : Word l) (d : ℕ) : ℚ :=
  if 0 < d ∧ d < l ∧ agreesAt w w d then
    ∏ k : Fin l, if l ≤ d + k.val then p (w k) else 1
  else 0

/-- The expected difference of the overlapping counts. -/
def meanScore (n : ℕ) {l : ℕ} (p : Fin 3 → ℚ) (A B : Word l) : ℚ :=
  ∑ x : Word n, wordMass p x * ((starts B x).card - (starts A x).card : ℚ)

private def pin {n l : ℕ} (w : Word l) (i : Fin (n + 1 - l)) (k : Fin n) : Option (Fin 3) :=
  if h : i.val ≤ k.val ∧ k.val < i.val + l then some (w ⟨k.val - i.val, by omega⟩)
  else none

private def accepts (a : Option (Fin 3)) (b : Fin 3) : Prop :=
  a.elim True (b = ·)

private instance (a : Option (Fin 3)) (b : Fin 3) : Decidable (accepts a b) := by
  cases a with
  | none => exact isTrue trivial
  | some c => exact inferInstanceAs (Decidable (b = c))

private theorem hit_iff_pins {n l : ℕ} (w : Word l) (x : Word n)
    (i : Fin (n + 1 - l)) :
    hit w x i ↔ ∀ k : Fin n, accepts (pin w i k) (x k) := by
  constructor
  · intro h k
    unfold pin
    split
    · rename_i hk
      have he : (⟨i.val + (k.val - i.val), by omega⟩ : Fin n) = k := by
        apply Fin.ext
        dsimp
        omega
      simpa only [accepts, Option.elim, he] using h ⟨k.val - i.val, by omega⟩
    · trivial
  · intro h k
    have hk : i.val + k.val < n := by omega
    have hp : i.val ≤ i.val + k.val ∧ i.val + k.val < i.val + l := by omega
    simpa [pin, hp, accepts] using h ⟨i.val + k.val, hk⟩

private theorem eventMass_coordinatewise {n : ℕ} (p : Fin 3 → ℚ)
    (C : Fin n → Fin 3 → Prop) [∀ k b, Decidable (C k b)] :
    eventMass p (fun x => ∀ k, C k (x k)) =
      ∏ k, ∑ b : Fin 3, if C k b then p b else 0 := by
  rw [← Finset.sum_prod_piFinset univ (fun k b => if C k b then p b else 0)]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ k, C k (x k)
  · simp [h, wordMass]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [ite_eq_right (fun H => hk (H k))]
    exact (Finset.prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm

private theorem hit_mass {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1)
    (w : Word l) (i : Fin (n + 1 - l)) :
    eventMass p (fun x => hit w x i) = wordMass p w := by
  calc
    _ = eventMass p (fun x => ∀ k, accepts (pin w i k) (x k)) := by
      apply sum_congr rfl
      intro x _
      rw [if_congr (hit_iff_pins w x i) rfl rfl]
    _ = ∏ k : Fin n, (pin w i k).elim 1 p := by
      rw [eventMass_coordinatewise]
      apply prod_congr rfl
      intro k _
      cases h : pin w i k with
      | none => simpa [accepts, h] using hp
      | some b => simp [accepts, eq_comm]
    _ = wordMass p w := by
      unfold wordMass
      symm
      let rangeFilter := (univ : Finset (Fin n)).filter
        (fun k => i.val ≤ k.val ∧ k.val < i.val + l)
      have hprod : (∏ k ∈ rangeFilter, (pin w i k).elim 1 p) =
          ∏ k : Fin n, (pin w i k).elim 1 p := by
        apply prod_subset (subset_univ _)
        intro k _ hk
        have h : ¬ (i.val ≤ k.val ∧ k.val < i.val + l) := by simpa [rangeFilter] using hk
        simp [pin, h]
      rw [← hprod]
      refine Finset.prod_bij (fun k _ => (⟨i.val + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro k _
        simp [rangeFilter, show i.val + k.val < i.val + l by omega]
      · intro k₁ _ k₂ _ h
        have := congrArg Fin.val h
        exact Fin.ext (by dsimp at this; omega)
      · intro k hk
        have hb : i.val ≤ k.val ∧ k.val < i.val + l := by simpa [rangeFilter] using hk
        exact ⟨⟨k.val - i.val, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro k _
        simp [pin, show i.val + k.val < i.val + l by omega]

private theorem meanCount {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1) (w : Word l) :
    ∑ x : Word n, wordMass p x * (starts w x).card =
      (n + 1 - l : ℕ) * wordMass p w := calc
  _ = ∑ x : Word n, ∑ i : Fin (n + 1 - l), if hit w x i then wordMass p x else 0 := by
    apply sum_congr rfl
    intro x _
    simp [starts, ← sum_filter, mul_comm]
  _ = _ := by
    rw [sum_comm]
    change (∑ i : Fin (n + 1 - l), eventMass p (fun x => hit w x i)) = _
    simp [hit_mass p hp, nsmul_eq_mul]

private theorem meanScore_zero {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1)
    (A B : Word l) (heq : wordMass p A = wordMass p B) : meanScore n p A B = 0 := by
  simp only [meanScore, mul_sub, sum_sub_distrib, meanCount p hp, heq, sub_self]

private theorem pair_indicator {ι : Type*} [Fintype ι] [LinearOrder ι] (s : Finset ι)
    (hs : s.card ≤ 2) :
    (∑ i : ι, ∑ j : ι, if i < j ∧ i ∈ s ∧ j ∈ s then (1 : ℚ) else 0) =
      if s.card = 2 then 1 else 0 := by
  classical
  by_cases h : s.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
    rw [ite_eq_left h]
    rcases hab.lt_or_gt with hab | hab
    · have he (i j : ι) : (i < j ∧ i ∈ ({a, b} : Finset ι) ∧ j ∈ ({a, b} : Finset ι)) ↔
          i = a ∧ j = b := by
        simp only [mem_insert, mem_singleton]
        grind
      simp_rw [he]
      simp [ite_and]
    · have he (i j : ι) : (i < j ∧ i ∈ ({a, b} : Finset ι) ∧ j ∈ ({a, b} : Finset ι)) ↔
          i = b ∧ j = a := by
        simp only [mem_insert, mem_singleton]
        grind
      simp_rw [he]
      simp [ite_and]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    apply ite_eq_right
    rintro ⟨hij, hi, hj⟩
    have hc := card_le_card (show {i, j} ⊆ s by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hi
      · simpa [mem_singleton.mp hx] using hj)
    simp [hij.ne] at hc
    omega

private def compatibleMass (p : Fin 3 → ℚ) (a b : Option (Fin 3)) : ℚ :=
  match a, b with
  | none, none => 1
  | some c, none | none, some c => p c
  | some c, some d => if c = d then p c else 0

private theorem two_hit_mass {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1)
    (w : Word l) (i j : Fin (n + 1 - l)) :
    eventMass p (fun x => hit w x i ∧ hit w x j) =
      ∏ k : Fin n, compatibleMass p (pin w i k) (pin w j k) := by
  calc
    _ = eventMass p (fun x => ∀ k, accepts (pin w i k) (x k) ∧
        accepts (pin w j k) (x k)) := by
      apply sum_congr rfl
      intro x _
      have he : (hit w x i ∧ hit w x j) ↔
          ∀ k, accepts (pin w i k) (x k) ∧ accepts (pin w j k) (x k) := by
        simp only [hit_iff_pins, forall_and]
      rw [if_congr he rfl rfl]
    _ = _ := by
      rw [eventMass_coordinatewise p (fun k b => accepts (pin w i k) b ∧ accepts (pin w j k) b)]
      apply prod_congr rfl
      intro k _
      cases hi : pin w i k with
      | none =>
        cases hj : pin w j k with
        | none => simpa [accepts, compatibleMass] using hp
        | some d => simp [accepts, compatibleMass, eq_comm]
      | some c =>
        cases hj : pin w j k with
        | none => simp [accepts, compatibleMass, eq_comm]
        | some d =>
          by_cases h : c = d
          · subst d
            simp [accepts, compatibleMass, eq_comm]
          · have hfalse (b : Fin 3) : ¬ (b = c ∧ b = d) := by
              rintro ⟨rfl, hbd⟩
              exact h hbd
            simp only [compatibleMass, ite_eq_right h]
            apply sum_eq_zero
            intro b _
            exact ite_eq_right (hfalse b)

private def pairSum (n : ℕ) {l : ℕ} (p : Fin 3 → ℚ) (w : Word l) : ℚ :=
  ∑ i : Fin (n + 1 - l), ∑ j : Fin (n + 1 - l),
    if i < j then ∏ k : Fin n, compatibleMass p (pin w i k) (pin w j k) else 0

private theorem double_hit_mass {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1)
    (w : Word l) (hbound : ∀ x : Word n, (starts w x).card ≤ 2) :
    eventMass p (fun x : Word n => (starts w x).card = 2) = pairSum n p w := by
  unfold pairSum
  simp_rw [← two_hit_mass p hp]
  have hswap (i j : Fin (n + 1 - l)) :
      (if i < j then eventMass p (fun x => hit w x i ∧ hit w x j) else 0) =
        ∑ x : Word n, if i < j ∧ i ∈ starts w x ∧ j ∈ starts w x then wordMass p x else 0 := by
    by_cases h : i < j <;> simp [h, eventMass, starts]
  simp_rw [hswap]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    intro i
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin (n + 1 - l)))) (t := (univ : Finset (Word n)))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have hh := congrArg (wordMass p x * ·) (pair_indicator (starts w x) (hbound x))
  simpa only [mul_sum, mul_ite, mul_one, mul_zero] using hh.symm

private theorem score_identity (a b : ℕ) (h : a + b ≤ 2) :
    (if a < b then (1 : ℚ) else 0) - (if b < a then 1 else 0) =
    ((b : ℚ) - a) + (if a = 2 then 1 else 0) - (if b = 2 then 1 else 0) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> first | contradiction | norm_num

private theorem lead_eq_pairSum {n l : ℕ} (p : Fin 3 → ℚ) (hp : ∑ b, p b = 1) (A B : Word l)
    (heq : wordMass p A = wordMass p B)
    (hbound : ∀ x : Word n, (starts A x).card + (starts B x).card ≤ 2) :
    lead n p A B = pairSum n p A - pairSum n p B := by
  rw [← double_hit_mass p hp A (fun x => Nat.le_trans (Nat.le_add_right ..) (hbound x)),
    ← double_hit_mass p hp B (fun x => Nat.le_trans (Nat.le_add_left ..) (hbound x))]
  have h : lead n p A B = meanScore n p A B +
      eventMass p (fun x : Word n => (starts A x).card = 2) -
      eventMass p (fun x : Word n => (starts B x).card = 2) := by
    unfold lead meanScore eventMass
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have hh := congrArg (wordMass p x * ·)
      (score_identity (starts A x).card (starts B x).card (hbound x))
    simpa only [mul_add, mul_sub, mul_ite, mul_one, mul_zero] using hh
  rw [h, meanScore_zero p hp A B heq, zero_add]

/-- The common law of the letters 0, 1 and 2. -/
def law (c : Fin 3) : ℚ := (if c = 0 then 16 else if c = 1 then 4 else 1) / 21

/-- Alice's word, eight zeros, a two and eight more zeros. -/
def alice (k : Fin 17) : Fin 3 := if k.val = 8 then 2 else 0

/-- Bob's word, a one, nine zeros, a one and six more zeros. -/
def bob (k : Fin 17) : Fin 3 := if k.val = 0 ∨ k.val = 10 then 1 else 0

private def pick (b : Bool) : Word 17 := if b then bob else alice

private theorem separated_shifts :
    ∀ (a b : Bool) (d : Fin 9), 0 < d.val → ¬ agreesAt (pick a) (pick b) d.val := by
  decide +kernel

private theorem start_separation {n : ℕ} {x : Word n} {i j : Fin (n + 1 - 17)}
    {a b : Bool} (hi : hit (pick a) x i) (hj : hit (pick b) x j) (hij : i < j) :
    i.val + 9 ≤ j.val := by
  by_contra! h
  let d : Fin 9 := ⟨j.val - i.val, by omega⟩
  have hd : 0 < d.val := by dsimp [d]; omega
  apply separated_shifts a b d hd
  intro k
  split
  · rename_i hk
    have he : (⟨i.val + (d.val + k.val), by omega⟩ : Fin n) =
        ⟨j.val + k.val, by omega⟩ := by
      apply Fin.ext
      dsimp [d]
      omega
    exact ((hi ⟨d.val + k.val, hk⟩).symm.trans (congrArg x he)).trans (hj k)
  · trivial

private theorem alice_ne_bob : alice ≠ bob := by
  intro h
  have he := congrFun h 0
  change (0 : Fin 3) = 1 at he
  exact (by decide : (0 : Fin 3) ≠ 1) he

private theorem two_hits {n : ℕ} (hn : n ≤ 33) (x : Word n) :
    (starts alice x).card + (starts bob x).card ≤ 2 := by
  let s := starts alice x ∪ starts bob x
  have hdis : Disjoint (starts alice x) (starts bob x) := by
    apply disjoint_left.mpr
    intro i hi hj
    have ha : hit alice x i := (mem_filter.mp hi).2
    have hb : hit bob x i := (mem_filter.mp hj).2
    exact alice_ne_bob (funext fun k => (ha k).symm.trans (hb k))
  rw [← card_union_of_disjoint hdis]
  change s.card ≤ 2
  have hw (i : Fin (n + 1 - 17)) (hi : i ∈ s) : ∃ a, hit (pick a) x i := by
    rcases mem_union.mp hi with ha | hb
    · exact ⟨false, (mem_filter.mp ha).2⟩
    · exact ⟨true, (mem_filter.mp hb).2⟩
  have hsep {i j : Fin (n + 1 - 17)} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :=
    (hw i hi).elim fun _ ha => (hw j hj).elim fun _ hb => start_separation ha hb hij
  let half (i : Fin (n + 1 - 17)) : Fin 2 := if i.val < 9 then 0 else 1
  have hinj : (s : Set (Fin (n + 1 - 17))).InjOn half := by
    intro i hi j hj he
    have halved : i.val < 9 ↔ j.val < 9 := by
      by_cases h₁ : i.val < 9 <;> by_cases h₂ : j.val < 9 <;> simp_all [half, Nat.not_lt.mpr]
    apply le_antisymm
    · by_contra! h
      have := hsep hj hi h
      omega
    · by_contra! h
      have := hsep hi hj h
      omega
  simpa using card_le_card_of_injOn half (fun _ _ => mem_univ _) hinj

private theorem law_sum : ∑ b, law b = 1 := by decide +kernel

private theorem equal_word_mass : wordMass law alice = wordMass law bob := by decide +kernel

private theorem unequal_overlap : overlapCoeff law alice ≠ overlapCoeff law bob := by
  intro h
  exact (by decide +kernel : overlapCoeff law alice 9 ≠ overlapCoeff law bob 9) (congrFun h 9)

private theorem lead_reduction (n : ℕ) (hn : n ≤ 33) :
    lead n law alice bob = pairSum n law alice - pairSum n law bob :=
  lead_eq_pairSum law law_sum alice bob equal_word_mass (two_hits hn)

private def scale : ℚ := wordMass law alice * law 0 ^ 8 * law 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction of the rational sums over three finite triangles of start pairs.
private theorem three_values :
    pairSum 26 law alice - pairSum 26 law bob = scale ∧
    pairSum 27 law alice - pairSum 27 law bob = -(2 / 7) * scale ∧
    pairSum 33 law alice - pairSum 33 law bob = (635501848 / 1801088541) * scale := by
  decide +kernel

/-- Laschos's Question 12(2), first sentence, has an affirmative answer. -/
theorem result :
    (∀ c, 0 < law c) ∧ (∑ c, law c = 1) ∧
    alice ≠ bob ∧ wordMass law alice = wordMass law bob ∧
    overlapCoeff law alice ≠ overlapCoeff law bob ∧
    (∀ n, meanScore n law alice bob = 0) ∧
    (∀ n ≤ 33, ∀ x : Word n, (starts alice x).card + (starts bob x).card ≤ 2) ∧
    0 < lead 26 law alice bob ∧ lead 27 law alice bob < 0 ∧ 0 < lead 33 law alice bob := by
  refine ⟨by decide +kernel, law_sum, alice_ne_bob, equal_word_mass, unequal_overlap,
    fun _ => meanScore_zero law law_sum alice bob equal_word_mass,
    fun _ hn x => two_hits hn x, ?_, ?_, ?_⟩
  all_goals have hscale : 0 < scale := by decide +kernel
  · rw [lead_reduction 26 (by decide), three_values.1]
    exact hscale
  · rw [lead_reduction 27 (by decide), three_values.2.1]
    exact mul_neg_of_neg_of_pos (by norm_num) hscale
  · rw [lead_reduction 33 (by decide), three_values.2.2]
    exact mul_pos (by norm_num) hscale

end D5.S3.Combinatorics.Probability.LittsGame.LeadReversals
