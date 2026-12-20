/- GID: D5/S1/Digit/ThueMorseShiftStateCount
   generality: E
   mirror-B: D5/B/S1/Digit/ThueMorseShiftStateCount
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Exact minimum for the padded binary Thue-Morse shift via finite carry-parity profiles. -/

import D5.S0.Automata.DFAOStateLowerBound
import D5.S1.Words.ThueMorseDyadic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size

/-! Exact residual profiles for padded, most-significant-digit-first binary input. -/

set_option autoImplicit false

namespace D5.S1.Digit.ThueMorseShiftStateCount

open D5.S0.Automata.DFAOStateLowerBound
open D5.S1.Words.Complexity (thueMorse)
open D5.S1.Words.ThueMorseDyadic (dyadic_block)

universe u

/-- The value of a most-significant-digit-first binary word with arbitrary leading zeros. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat * 2 ^ w.length + wordValue w

private theorem wordValue_append (v w : List Bool) :
    wordValue (v ++ w) = wordValue v * 2 ^ w.length + wordValue w := by
  induction v with
  | nil => simp [wordValue]
  | cons b v ih =>
    simp only [List.cons_append, List.length_append, wordValue, ih, pow_add]
    ring

private theorem wordValue_lt (w : List Bool) : wordValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [wordValue, List.length_cons, pow_succ, Bool.toNat_false,
      Bool.toNat_true, zero_mul, one_mul, zero_add] <;> omega

private theorem exists_wordValue (k v : ℕ) (hv : v < 2 ^ k) :
    ∃ w : List Bool, w.length = k ∧ wordValue w = v := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    exact ⟨[], rfl, this.symm⟩
  | succ k ih =>
    by_cases h : v < 2 ^ k
    · obtain ⟨w, hw, hwv⟩ := ih v h
      exact ⟨false :: w, by simp [hw], by simpa [wordValue] using hwv⟩
    · have hs : v - 2 ^ k < 2 ^ k := by rw [pow_succ] at hv; omega
      obtain ⟨w, hw, hwv⟩ := ih _ hs
      exact ⟨true :: w, by simp [hw], by simp [wordValue, hw, hwv]; omega⟩

/-- Starting with prefix value `n`, append a word and read the shifted parity. -/
def residual (c n : ℕ) (w : List Bool) : Bool :=
  thueMorse (n * 2 ^ w.length + wordValue w + c)

/-- The target on all words, with the empty word representing zero. -/
def target (c : ℕ) (w : List Bool) : Bool := thueMorse (wordValue w + c)

/-- The floor and ceiling quotients of the shift at widths up to its bit length. -/
def offsets (c : ℕ) : Finset ℕ :=
  (Finset.range (c.size + 1)).biUnion fun k => {c / 2 ^ k, (c + (2 ^ k - 1)) / 2 ^ k}

private theorem endpoints_mem (c k : ℕ) (hk : k ≤ c.size) :
    c / 2 ^ k ∈ offsets c ∧ (c + (2 ^ k - 1)) / 2 ^ k ∈ offsets c := by
  have hm : k ∈ Finset.range (c.size + 1) := Finset.mem_range.mpr (by omega)
  constructor
  · exact Finset.mem_biUnion.mpr ⟨k, hm, by simp⟩
  · exact Finset.mem_biUnion.mpr ⟨k, hm, by simp⟩

private theorem self_mem_offsets (c : ℕ) : c ∈ offsets c := by
  simpa using (endpoints_mem c 0 (Nat.zero_le _)).1

private theorem zero_mem_offsets (c : ℕ) : 0 ∈ offsets c := by
  simpa [Nat.div_eq_of_lt (Nat.lt_size_self c)] using (endpoints_mem c c.size le_rfl).1

private theorem offset_le (c : ℕ) {s : ℕ} (hs : s ∈ offsets c) : s ≤ c := by
  obtain ⟨k, _, hs⟩ := Finset.mem_biUnion.mp hs
  rcases Finset.mem_insert.mp hs with hs | hs
  · exact hs ▸ Nat.div_le_self _ _
  · rw [Finset.mem_singleton.mp hs]
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2
    have hp := Nat.two_pow_pos k
    have h := Nat.mul_le_mul_left c hp
    simp only [Nat.mul_one] at h
    rw [Nat.succ_mul]
    omega

private theorem quotient_le_one (c v d : ℕ) (hc : c < d) (hv : v < d) :
    (c + v) / d ≤ 1 := by
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)

private theorem suffix_offset_mem (c k v : ℕ) (hv : v < 2 ^ k) :
    (c + v) / 2 ^ k ∈ offsets c := by
  by_cases hk : k ≤ c.size
  · obtain ⟨hfloor, hceil⟩ := endpoints_mem c k hk
    have hlo : c / 2 ^ k ≤ (c + v) / 2 ^ k := Nat.div_le_div_right (by omega)
    have hmid : (c + v) / 2 ^ k ≤ (c + (2 ^ k - 1)) / 2 ^ k :=
      Nat.div_le_div_right (by omega)
    have hhi : (c + (2 ^ k - 1)) / 2 ^ k ≤ c / 2 ^ k + 1 := by
      have hd : 2 ^ k - 1 < 2 ^ k := by have := Nat.two_pow_pos k; omega
      simpa [Nat.div_eq_of_lt hd] using Nat.add_div_le_div_add_div_add_one c (2 ^ k - 1) (2 ^ k)
    by_cases he : (c + v) / 2 ^ k = c / 2 ^ k
    · rwa [he]
    · have : (c + v) / 2 ^ k = (c + (2 ^ k - 1)) / 2 ^ k := by omega
      rwa [this]
  · have hc : c < 2 ^ k := Nat.size_le.mp (by omega)
    have h := quotient_le_one c v (2 ^ k) hc hv
    by_cases he : (c + v) / 2 ^ k = 0
    · simpa [he] using zero_mem_offsets c
    · have hc0 : 0 < c := by
        by_contra! hn
        have : c = 0 := by omega
        exact he (by simp [this, Nat.div_eq_of_lt hv])
      have h1 : (c + (2 ^ c.size - 1)) / 2 ^ c.size = 1 := by
        have hd := Nat.two_pow_pos c.size
        have hlo : 1 ≤ (c + (2 ^ c.size - 1)) / 2 ^ c.size :=
          (Nat.le_div_iff_mul_le hd).2 (by omega)
        have hhi := quotient_le_one c (2 ^ c.size - 1) (2 ^ c.size)
          (Nat.lt_size_self c) (by omega)
        omega
      have hpos : 0 < (c + v) / 2 ^ k := Nat.pos_of_ne_zero he
      rw [show (c + v) / 2 ^ k = 1 by omega, ← h1]
      exact (endpoints_mem c c.size le_rfl).2

private theorem offsets_witness (c : ℕ) {s : ℕ} (hs : s ∈ offsets c) :
    ∃ k v : ℕ, k ≤ c.size ∧ v < 2 ^ k ∧ (c + v) / 2 ^ k = s := by
  obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.mp hs
  have hk' : k ≤ c.size := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rcases Finset.mem_insert.mp hs with hs | hs
  · exact ⟨k, 0, hk', Nat.two_pow_pos k, by simpa using hs.symm⟩
  · have hp := Nat.two_pow_pos k
    exact ⟨k, 2 ^ k - 1, hk', by omega, (Finset.mem_singleton.mp hs).symm⟩

private def suffixOffset (c : ℕ) (w : List Bool) : offsets c :=
  ⟨(c + wordValue w) / 2 ^ w.length, suffix_offset_mem c _ _ (wordValue_lt w)⟩

private theorem suffixOffset_surjective (c : ℕ) : Function.Surjective (suffixOffset c) := by
  intro s
  obtain ⟨k, v, _, hv, hs⟩ := offsets_witness c s.property
  obtain ⟨w, hw, hvw⟩ := exists_wordValue k v hv
  exact ⟨w, Subtype.ext (by simpa [suffixOffset, hw, hvw] using hs)⟩

/-- The parity at each possible carry offset of the prefix. -/
def profile (c n : ℕ) (s : offsets c) : Bool := thueMorse (n + s.val)

private theorem residual_eq (c n : ℕ) (w : List Bool) :
    residual c n w =
      Bool.xor (profile c n (suffixOffset c w)) (thueMorse ((c + wordValue w) % 2 ^ w.length)) := by
  have h := Nat.div_add_mod (c + wordValue w) (2 ^ w.length)
  unfold residual
  rw [show n * 2 ^ w.length + wordValue w + c =
      (n + (c + wordValue w) / 2 ^ w.length) * 2 ^ w.length +
        (c + wordValue w) % 2 ^ w.length by
    rw [Nat.add_mul, Nat.mul_comm ((c + wordValue w) / 2 ^ w.length)]
    omega]
  exact dyadic_block _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- The finite profiles classify agreement on every possible continuation. -/
theorem residual_eq_iff_profile_eq (c n m : ℕ) :
    residual c n = residual c m ↔ profile c n = profile c m := by
  constructor
  · intro h
    funext s
    obtain ⟨w, rfl⟩ := suffixOffset_surjective c s
    have he := congrFun h w
    rw [residual_eq, residual_eq] at he
    cases thueMorse ((c + wordValue w) % 2 ^ w.length) <;> simpa using he
  · intro h
    funext w
    rw [residual_eq, residual_eq, h]

private def zeroOffset (c : ℕ) : offsets c := ⟨0, zero_mem_offsets c⟩

/-- The normalized row for low residue `r` and the parity change `e` on a carry. -/
def carryProfile (c r : ℕ) (e : Bool) (s : offsets c) : Bool :=
  Bool.xor (Bool.xor (thueMorse ((r + s.val) % 2 ^ c.size)) (thueMorse r))
    (if 2 ^ c.size ≤ r + s.val then e else false)

/-- Deduplicate the residue rows. Allow the true carry flag when a carry is possible. -/
def normalizedProfiles (c : ℕ) : Finset (offsets c → Bool) :=
  (((Finset.range (2 ^ c.size)) ×ˢ (Finset.univ : Finset Bool)).filter
    fun p => p.2 = false ∨ 2 ^ c.size ≤ p.1 + c).image
      fun p => carryProfile c p.1 p.2

/-- The exact cardinality formula using a finite table determined by the shift. -/
def stateCount (c : ℕ) : ℕ := 2 * (normalizedProfiles c).card

private theorem mem_normalizedProfiles (c : ℕ) (p : offsets c → Bool) :
    p ∈ normalizedProfiles c ↔
      ∃ r e, r < 2 ^ c.size ∧ (e = false ∨ 2 ^ c.size ≤ r + c) ∧ carryProfile c r e = p := by
  simp only [normalizedProfiles, Finset.mem_image, Prod.exists, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, and_assoc]

private theorem profile_packed (c u r : ℕ) (hr : r < 2 ^ c.size) (s : offsets c) :
    profile c (u * 2 ^ c.size + r) s =
      Bool.xor (Bool.xor (thueMorse u) (thueMorse r))
        (carryProfile c r (Bool.xor (thueMorse u) (thueMorse (u + 1))) s) := by
  have hs : s.val < 2 ^ c.size := (offset_le c s.property).trans_lt (Nat.lt_size_self c)
  unfold profile carryProfile
  by_cases h : 2 ^ c.size ≤ r + s.val
  · have hlow : r + s.val - 2 ^ c.size < 2 ^ c.size := by omega
    rw [show u * 2 ^ c.size + r + s.val =
      (u + 1) * 2 ^ c.size + (r + s.val - 2 ^ c.size) by
        rw [Nat.add_mul, one_mul]
        omega]
    rw [dyadic_block _ _ _ hlow, ite_eq_left h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlow]
    cases thueMorse u <;> cases thueMorse (u + 1) <;> cases thueMorse r <;>
      cases thueMorse (r + s.val - 2 ^ c.size) <;> rfl
  · have hlow : r + s.val < 2 ^ c.size := by omega
    rw [Nat.add_assoc, dyadic_block _ _ _ hlow, ite_eq_right h, Nat.mod_eq_of_lt hlow]
    cases thueMorse u <;> cases thueMorse r <;> cases thueMorse (r + s.val) <;> rfl

private theorem exists_adjacent_parities (a e : Bool) :
    ∃ u : ℕ, thueMorse u = a ∧ Bool.xor (thueMorse u) (thueMorse (u + 1)) = e := by
  cases a <;> cases e
  · exact ⟨5, rfl, rfl⟩
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩

/-- Each state consists of the parity at offset zero and an attained normalized row. -/
abbrev State (c : ℕ) := Bool × ↥(normalizedProfiles c)

/-- Decode a state into the full row of parity values on the carry offsets. -/
def stateProfile (c : ℕ) (q : State c) (s : offsets c) : Bool :=
  Bool.xor q.1 (q.2.val s)

private theorem normalized_zero (c : ℕ) (p : ↥(normalizedProfiles c)) :
    p.val (zeroOffset c) = false := by
  obtain ⟨r, e, hr, _, hp⟩ := (mem_normalizedProfiles c p.val).mp p.property
  rw [← hp]
  simp [carryProfile, zeroOffset, Nat.mod_eq_of_lt hr, not_le.mpr hr]

private theorem stateProfile_injective (c : ℕ) : Function.Injective (stateProfile c) := by
  intro q q' h
  have hc : q.1 = q'.1 := by
    simpa [stateProfile, normalized_zero, Bool.xor_false] using congrFun h (zeroOffset c)
  refine Prod.ext hc (Subtype.ext (funext fun s => ?_))
  have hs := congrFun h s
  unfold stateProfile at hs
  rw [← hc] at hs
  cases q.1 <;> simpa using hs

private theorem actual_normalized_mem (c n : ℕ) :
    (fun s => Bool.xor (thueMorse n) (profile c n s)) ∈ normalizedProfiles c := by
  let M := 2 ^ c.size
  let r := n % M
  let u := n / M
  have hr : r < M := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hn : u * M + r = n := Nat.div_add_mod' _ _
  let e := if M ≤ r + c then Bool.xor (thueMorse u) (thueMorse (u + 1)) else false
  apply (mem_normalizedProfiles c _).mpr
  refine ⟨r, e, hr, ?_, funext fun s => ?_⟩
  · by_cases h : M ≤ r + c
    · exact Or.inr h
    · exact Or.inl (ite_eq_right h)
  · have hp := profile_packed c u r hr s
    rw [hn, ← dyadic_block c.size u r hr, hn] at hp
    have he : carryProfile c r e s =
        carryProfile c r (Bool.xor (thueMorse u) (thueMorse (u + 1))) s := by
      by_cases h : M ≤ r + c
      · simp [e, h]
      · have hs := offset_le c s.property
        have h' : ¬ 2 ^ c.size ≤ r + s.val := fun hh => h (hh.trans (Nat.add_le_add_left hs r))
        simp [carryProfile, h']
    rw [he, hp]
    cases thueMorse n <;>
      cases carryProfile c r (Bool.xor (thueMorse u) (thueMorse (u + 1))) s <;> rfl

private def stateOf (c n : ℕ) : State c :=
  ⟨thueMorse n, ⟨fun s => Bool.xor (thueMorse n) (profile c n s), actual_normalized_mem c n⟩⟩

private theorem stateProfile_stateOf (c n : ℕ) : stateProfile c (stateOf c n) = profile c n := by
  funext s
  change Bool.xor (thueMorse n) (Bool.xor (thueMorse n) (profile c n s)) = profile c n s
  cases thueMorse n <;> cases profile c n s <;> rfl

private theorem stateOf_surjective (c : ℕ) : Function.Surjective (stateOf c) := by
  intro q
  obtain ⟨r, e, hr, _, hp⟩ := (mem_normalizedProfiles c q.2.val).mp q.2.property
  obtain ⟨u, hu, he⟩ := exists_adjacent_parities (Bool.xor q.1 (thueMorse r)) e
  refine ⟨u * 2 ^ c.size + r, stateProfile_injective c ?_⟩
  rw [stateProfile_stateOf]
  funext s
  rw [profile_packed c u r hr, he, hu, hp]
  unfold stateProfile
  cases q.1 <;> cases thueMorse r <;> cases q.2.val s <;> rfl

private def nextOffset (c : ℕ) (s : offsets c) (b : Bool) : offsets c :=
  ⟨(s.val + b.toNat) / 2, by
    obtain ⟨k, v, _, hv, hs⟩ := offsets_witness c s.property
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have h := suffix_offset_mem c (k + 1) (b.toNat * 2 ^ k + v) (by
      rw [pow_succ]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb | hb <;> simp [hb] <;> omega)
    rw [pow_succ, show c + (b.toNat * 2 ^ k + v) = c + v + 2 ^ k * b.toNat by ring,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), hs] at h
    exact h⟩

private def nextProfile (c : ℕ) (p : offsets c → Bool) (b : Bool) (s : offsets c) : Bool :=
  Bool.xor (p (nextOffset c s b)) (thueMorse ((s.val + b.toNat) % 2))

private theorem nextProfile_profile (c n : ℕ) (b : Bool) :
    nextProfile c (profile c n) b = profile c (2 * n + b.toNat) := by
  funext s
  have h := Nat.div_add_mod (s.val + b.toNat) 2
  unfold nextProfile profile
  change Bool.xor (thueMorse (n + (s.val + b.toNat) / 2))
    (thueMorse ((s.val + b.toNat) % 2)) = thueMorse (2 * n + b.toNat + s.val)
  rw [show 2 * n + b.toNat + s.val =
    (n + (s.val + b.toNat) / 2) * 2 ^ 1 + (s.val + b.toNat) % 2 by
      simp only [pow_one, Nat.add_mul]
      omega]
  exact (dyadic_block 1 _ _ (Nat.mod_lt _ (by decide))).symm

private def step (c : ℕ) (q : State c) (b : Bool) : State c :=
  let p := nextProfile c (stateProfile c q) b
  ⟨p (zeroOffset c), ⟨fun s => Bool.xor (p (zeroOffset c)) (p s), by
    obtain ⟨n, rfl⟩ := stateOf_surjective c q
    unfold p
    rw [stateProfile_stateOf, nextProfile_profile]
    exact actual_normalized_mem c (2 * n + b.toNat)⟩⟩

private theorem step_stateOf (c n : ℕ) (b : Bool) :
    step c (stateOf c n) b = stateOf c (2 * n + b.toNat) := by
  apply stateProfile_injective c
  rw [stateProfile_stateOf]
  funext s
  let p := nextProfile c (stateProfile c (stateOf c n)) b
  change Bool.xor (p (zeroOffset c)) (Bool.xor (p (zeroOffset c)) (p s)) = _
  have hp : p = profile c (2 * n + b.toNat) := by
    dsimp only [p]
    rw [stateProfile_stateOf, nextProfile_profile]
  rw [hp]
  cases profile c (2 * n + b.toNat) (zeroOffset c) <;>
    cases profile c (2 * n + b.toNat) s <;> rfl

/-- The reachable profile automaton. Its output reads the offset equal to the shift. -/
def machine (c : ℕ) : DFAO Bool Bool (State c) where
  start := stateOf c 0
  step := step c
  accept := ∅
  output q := stateProfile c q ⟨c, self_mem_offsets c⟩

private theorem machine_eval (c : ℕ) (w : List Bool) :
    (machine c).toDFA.eval w = stateOf c (wordValue w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton, ih, wordValue_append]
    change step c (stateOf c (wordValue w)) b =
      stateOf c (wordValue w * 2 ^ 1 + (b.toNat * 1 + 0))
    rw [step_stateOf, pow_one, Nat.mul_comm (wordValue w) 2, mul_one, Nat.add_zero]

private theorem residual_word (c : ℕ) (v w : List Bool) :
    residual c (wordValue v) w = target c (v ++ w) := by
  simp only [residual, target, wordValue_append]

private noncomputable def distinguishingFamily (c : ℕ) :
    DistinguishingFamily Set.univ (target c) (State c) := by
  classical
  have reach (q : State c) : ∃ w, wordValue w = (stateOf_surjective c q).choose :=
    let n := (stateOf_surjective c q).choose
    (exists_wordValue n.size n (Nat.lt_size_self n)).imp fun _ hw => hw.2
  let representative (q : State c) := (reach q).choose
  have hp (q : State c) : stateOf c (wordValue (representative q)) = q := by
    rw [(reach q).choose_spec]
    exact (stateOf_surjective c q).choose_spec
  have distinguish (q q' : State c) (h : q ≠ q') :
      ∃ w, target c (representative q ++ w) ≠ target c (representative q' ++ w) := by
    by_contra! he
    have hr : residual c (wordValue (representative q)) = residual c (wordValue (representative q')) :=
      funext fun w => by simpa only [residual_word] using he w
    have hs := (residual_eq_iff_profile_eq c _ _).mp hr
    apply h
    apply stateProfile_injective c
    rw [← hp q, ← hp q', stateProfile_stateOf, stateProfile_stateOf]
    exact hs
  exact {
    witnessPrefix := representative
    continuation := fun q q' => if h : q ≠ q' then (distinguish q q' h).choose else []
    left_mem := by
      intro _ _ _
      exact Set.mem_univ _
    right_mem := by
      intro _ _ _
      exact Set.mem_univ _
    target_ne := by
      intro q q' h
      simpa only [dite_eq_left h] using (distinguish q q' h).choose_spec }

/-- The count is attained by a reachable DFAO. Every DFAO correct on all finite words has
at least this many states. The competitor state type may be in any universe. -/
theorem exact_state_count (c : ℕ) :
    Fintype.card (State c) = stateCount c ∧
      (∀ w, (machine c).evalOutput w = target c w) ∧
      (∀ q, ∃ w, (machine c).toDFA.eval w = q) ∧
      ∀ (Q : Type u) [Fintype Q] (A : DFAO Bool Bool Q),
        (∀ w, A.evalOutput w = target c w) → stateCount c ≤ Fintype.card Q := by
  have hc : Fintype.card (State c) = stateCount c := by
    simp [State, stateCount, Fintype.card_prod, Fintype.card_coe]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro w
    unfold DFAO.evalOutput
    rw [machine_eval]
    change stateProfile c (stateOf c (wordValue w)) ⟨c, self_mem_offsets c⟩ = _
    rw [stateProfile_stateOf]
    rfl
  · intro q
    obtain ⟨n, rfl⟩ := stateOf_surjective c q
    obtain ⟨w, _, hw⟩ := exists_wordValue n.size n (Nat.lt_size_self n)
    exact ⟨w, by rw [machine_eval, hw]⟩
  · intro Q _ A hA
    rw [← hc]
    exact state_lower_bound_of_distinguishing_family A Set.univ (target c)
      (distinguishingFamily c) (fun _ _ => hA _)

#print axioms residual_eq_iff_profile_eq
#print axioms exact_state_count

end D5.S1.Digit.ThueMorseShiftStateCount
