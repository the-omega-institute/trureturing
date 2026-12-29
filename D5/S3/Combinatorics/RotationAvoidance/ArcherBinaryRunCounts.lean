/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts
   mirror-E: none(waiver:binary-run-counts)
   anchors: [mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: none
   digest: Run counts for the two binary encodings of circular 1432 avoiders. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherCountingArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Counts for the binary run grammars on the two sides of circular 1432 avoidance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace ArcherBinaryRunCounts

/-- The word `(10)^q`. -/
def alternatingPairs : ℕ → List Bool
  | 0 => []
  | q + 1 => true :: false :: alternatingPairs q

/-- The common length-four exception `0^(a+1) (10)^q 1^(d+1)`. -/
def exceptionWord (a q d : ℕ) : List Bool :=
  List.replicate (a + 1) false ++ (alternatingPairs q ++ List.replicate (d + 1) true)

/-- The nonidentity position-side word `0^(a+1) (10)^(q+1) 0^b`. -/
def positionThreeWord (a q b : ℕ) : List Bool :=
  List.replicate (a + 1) false ++ (alternatingPairs (q + 1) ++ List.replicate b false)

/-- Membership in the common length-four exception grammar. -/
def IsLengthFourException (bits : List Bool) : Prop :=
  ∃ a q d : ℕ, bits = exceptionWord a q d

/-- Membership in the nonidentity position-side grammar for the length-three cutoff. -/
def IsPositionLengthThree (bits : List Bool) : Prop :=
  ∃ a q b : ℕ, bits = positionThreeWord a q b

/-- The nonidentity value-side word `0^(a+1) (10)^q 1^(d+1) 0`. -/
def IsValueLengthThree (bits : List Bool) : Prop :=
  ∃ a q d : ℕ, bits = exceptionWord a q d ++ [false]

/-- The ambient class for potential decreasing subsequences of length four. -/
abbrev End01 (n : ℕ) :=
  {w : Fin n → Bool // (List.ofFn w).head? = some false ∧ (List.ofFn w).getLast? = some true}

/-- Parameters are the number of true runs minus one and the initial zeros minus one. -/
abbrev RunsFour (n : ℕ) :=
  Σ i : Fin (n / 2), Fin (n - 2 * (i.val + 1) + 1)

/-- The same two indices, with room for the final zero required by the length-three cutoff. -/
abbrev RunsTwo (n : ℕ) :=
  Σ i : Fin ((n - 1) / 2), Fin (n - 2 * (i.val + 1))

private def initialZeros : List Bool → ℕ
  | false :: bits => initialZeros bits + 1
  | true :: _ => 0
  | [] => 0

/-- Count true runs, carrying the bit just before the list. -/
private def trueRunsFrom : Bool → List Bool → ℕ
  | _, [] => 0
  | _, false :: bits => trueRunsFrom false bits
  | false, true :: bits => 1 + trueRunsFrom true bits
  | true, true :: bits => trueRunsFrom true bits

private theorem length_pairs (q : ℕ) : (alternatingPairs q).length = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [alternatingPairs, List.length_cons, ih, Nat.mul_succ]

private theorem length_exceptionWord (a q d : ℕ) :
    (exceptionWord a q d).length = 2 * (q + 1) + a + d := by
  simp only [exceptionWord, List.length_append, List.length_replicate, length_pairs]
  omega

private theorem length_positionThreeWord (a q b : ℕ) :
    (positionThreeWord a q b).length = 2 * (q + 1) + a + b + 1 := by
  simp only [positionThreeWord, List.length_append, List.length_replicate, length_pairs]
  omega

private theorem initialZeros_prefix (a : ℕ) (rest : List Bool) :
    initialZeros (List.replicate a false ++ (true :: rest)) = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append, initialZeros, ih]

private theorem initialZeros_exceptionWord (a q d : ℕ) :
    initialZeros (exceptionWord a q d) = a + 1 := by
  cases q with
  | zero =>
    simpa only [exceptionWord, alternatingPairs, List.nil_append, List.replicate_succ (a := true)]
      using initialZeros_prefix (a + 1) (List.replicate d true)
  | succ q =>
    simpa only [exceptionWord, alternatingPairs, List.cons_append] using
      initialZeros_prefix (a + 1) (false :: (alternatingPairs q ++ List.replicate (d + 1) true))

private theorem initialZeros_positionThreeWord (a q b : ℕ) :
    initialZeros (positionThreeWord a q b) = a + 1 := by
  simpa only [positionThreeWord, alternatingPairs, List.cons_append] using
    initialZeros_prefix (a + 1) (false :: (alternatingPairs q ++ List.replicate b false))

private theorem trueRuns_zeros_prefix (a : ℕ) (rest : List Bool) :
    trueRunsFrom false (List.replicate a false ++ rest) = trueRunsFrom false rest := by
  induction a with
  | zero => rfl
  | succ a ih => simpa only [List.replicate_succ, List.cons_append, trueRunsFrom] using ih

private theorem trueRuns_pairs (q : ℕ) (rest : List Bool) :
    trueRunsFrom false (alternatingPairs q ++ rest) = q + trueRunsFrom false rest := by
  induction q with
  | zero => simp only [alternatingPairs, List.nil_append, Nat.zero_add]
  | succ q ih =>
    simp only [alternatingPairs, List.cons_append, trueRunsFrom, ih]
    omega

private theorem trueRuns_constant (bit : Bool) (m : ℕ) :
    trueRunsFrom bit (List.replicate m bit) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => cases bit <;> simpa only [List.replicate_succ, trueRunsFrom] using ih

private theorem trueRuns_exceptionWord (a q d : ℕ) :
    trueRunsFrom false (exceptionWord a q d) = q + 1 := by
  rw [exceptionWord, trueRuns_zeros_prefix, trueRuns_pairs]
  simp only [List.replicate_succ (n := d), trueRunsFrom, trueRuns_constant, Nat.add_zero]

private theorem trueRuns_positionThreeWord (a q b : ℕ) :
    trueRunsFrom false (positionThreeWord a q b) = q + 1 := by
  rw [positionThreeWord, trueRuns_zeros_prefix, trueRuns_pairs, trueRuns_constant, Nat.add_zero]

private theorem exception_endpoints {bits : List Bool} (h : IsLengthFourException bits) :
    bits.head? = some false ∧ bits.getLast? = some true := by
  obtain ⟨a, q, d, rfl⟩ := h
  have last : (List.replicate (d + 1) true).getLast? = some true := by
    rw [List.replicate_succ', List.getLast?_append, List.getLast?_singleton, Option.some_or]
  constructor
  · rfl
  · simp only [exceptionWord, List.getLast?_append, last, Option.some_or]

private def tupleOfList {n : ℕ} (bits : List Bool) (h : bits.length = n) : Fin n → Bool :=
  fun i => bits.get (Fin.cast h.symm i)

private theorem ofFn_tupleOfList {n : ℕ} (bits : List Bool) (h : bits.length = n) :
    List.ofFn (tupleOfList bits h) = bits := by
  subst n
  have hget : tupleOfList bits rfl = bits.get := by
    funext i
    change bits.get (Fin.cast rfl i) = bits.get i
    simp only [Fin.cast_refl, id_eq]
  rw [hget, List.ofFn_get]

private theorem runIndices_ext {m : ℕ} {bound : Fin m → ℕ}
    {p q : Σ i : Fin m, Fin (bound i)} (hi : p.1.val = q.1.val) (hj : p.2.val = q.2.val) :
    p = q := by
  have h : p.1 = q.1 := Fin.ext hi
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg bound h)).2 hj)

private def decodeFour {n : ℕ} (bits : List Bool) (hlen : bits.length = n)
    (h : IsLengthFourException bits) : RunsFour n := by
  let q := trueRunsFrom false bits - 1
  let a := initialZeros bits - 1
  have bounds : q < n / 2 ∧ a < n - 2 * (q + 1) + 1 := by
    dsimp only [q, a]
    obtain ⟨a, q, d, rfl⟩ := h
    rw [length_exceptionWord] at hlen
    simp only [trueRuns_exceptionWord, initialZeros_exceptionWord, Nat.add_sub_cancel]
    constructor <;> omega
  exact ⟨⟨q, bounds.1⟩, ⟨a, bounds.2⟩⟩

private def fourBits {n : ℕ} (p : RunsFour n) : List Bool :=
  exceptionWord p.2.val p.1.val (n - 2 * (p.1.val + 1) - p.2.val)

private theorem length_fourBits {n : ℕ} (p : RunsFour n) : (fourBits p).length = n := by
  rw [fourBits, length_exceptionWord]
  have hi := p.1.isLt
  have hj := p.2.isLt
  omega

private def encodeFour {n : ℕ} (p : RunsFour n) :
    {w : End01 n // IsLengthFourException (List.ofFn w.val)} := by
  let w := tupleOfList (fourBits p) (length_fourBits p)
  have h : IsLengthFourException (List.ofFn w) :=
    ⟨p.2.val, p.1.val, _, ofFn_tupleOfList (fourBits p) (length_fourBits p)⟩
  exact ⟨⟨w, exception_endpoints h⟩, h⟩

private theorem ofFn_encodeFour {n : ℕ} (p : RunsFour n) :
    List.ofFn (encodeFour p).val.val =
      exceptionWord p.2.val p.1.val (n - 2 * (p.1.val + 1) - p.2.val) :=
  ofFn_tupleOfList (fourBits p) (length_fourBits p)

/-- The common exceptions are reconstructed from the initial zero count and true run count.
This equivalence includes the empty parameter types for sizes zero and one. -/
def lengthFourExceptionEquiv (n : ℕ) :
    {w : End01 n // IsLengthFourException (List.ofFn w.val)} ≃ RunsFour n where
  toFun w := decodeFour (List.ofFn w.val.val) List.length_ofFn w.property
  invFun := encodeFour
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn
      (encodeFour (decodeFour (List.ofFn w.val.val) List.length_ofFn w.property)).val.val =
        List.ofFn w.val.val
    obtain ⟨a, q, d, hw⟩ := w.property
    have hlen := congrArg List.length hw
    simp only [List.length_ofFn, length_exceptionWord] at hlen
    have hd : n - 2 * (q + 1) - a = d := by omega
    rw [ofFn_encodeFour]
    change exceptionWord (initialZeros (List.ofFn w.val.val) - 1)
      (trueRunsFrom false (List.ofFn w.val.val) - 1)
      (n - 2 * ((trueRunsFrom false (List.ofFn w.val.val) - 1) + 1) -
        (initialZeros (List.ofFn w.val.val) - 1)) = List.ofFn w.val.val
    simp only [hw, initialZeros_exceptionWord, trueRuns_exceptionWord, Nat.add_sub_cancel, hd]
  right_inv p := by
    apply runIndices_ext
    · change trueRunsFrom false (List.ofFn (encodeFour p).val.val) - 1 = p.1.val
      simp only [ofFn_encodeFour, trueRuns_exceptionWord, Nat.add_sub_cancel]
    · change initialZeros (List.ofFn (encodeFour p).val.val) - 1 = p.2.val
      simp only [ofFn_encodeFour, initialZeros_exceptionWord, Nat.add_sub_cancel]

private theorem card_runs_four (n : ℕ) : Nat.card (RunsFour n) = n ^ 2 / 4 := by
  change Nat.card (Σ i : Fin (n / 2), Fin (n - 2 * (i.val + 1) + 1)) = _
  rw [Nat.card_sigma]
  simp_rw [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 2 * (i + 1) + 1),
    ArcherCountingArithmetic.sum_runs_length_four_exceptions]

/-- Both binary encodings have this many length-four exceptions. -/
theorem card_length_four_exceptions (n : ℕ) :
    Nat.card {w : End01 n // IsLengthFourException (List.ofFn w.val)} = n ^ 2 / 4 :=
  (Nat.card_congr (lengthFourExceptionEquiv n)).trans (card_runs_four n)

private theorem ofFn_snoc {m : ℕ} (f : Fin m → Bool) (bit : Bool) :
    List.ofFn (Fin.snoc f bit) = List.ofFn f ++ [bit] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

/-- The endpoint condition in list form agrees with evaluation at the first and last indices. -/
theorem endpoints_iff {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    ((List.ofFn w).head? = some false ∧ (List.ofFn w).getLast? = some true) ↔
      w ⟨0, hn⟩ = false ∧ w ⟨n - 1, by omega⟩ = true := by
  have hne : List.ofFn w ≠ [] := fun h => (Nat.ne_of_gt hn) (List.ofFn_eq_nil_iff.mp h)
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
    List.head_ofFn hne, List.getLast_ofFn hne]
  simp only [Option.some.injEq]

private def withEndpoints {m : ℕ} (middle : Fin m → Bool) : Fin (m + 2) → Bool :=
  Fin.cons (α := fun _ : Fin (m + 2) => Bool) false
    (Fin.snoc (α := fun _ : Fin (m + 1) => Bool) middle true)

private def interiorEquiv (m : ℕ) : End01 (m + 2) ≃ (Fin m → Bool) where
  toFun w i := w.val i.castSucc.succ
  invFun f := ⟨withEndpoints f, by
    apply (endpoints_iff (n := m + 2) (by omega) _).2
    change withEndpoints f 0 = false ∧ withEndpoints f (Fin.last (m + 1)) = true
    simp [withEndpoints]⟩
  left_inv w := by
    have h := (endpoints_iff (n := m + 2) (by omega) w.val).1 w.property
    apply Subtype.ext
    funext j
    change withEndpoints (fun i : Fin m => w.val i.castSucc.succ) j = w.val j
    unfold withEndpoints
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero]
      exact h.1.symm
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        exact h.2.symm
      · rw [Fin.snoc_castSucc]
  right_inv f := by
    funext i
    change withEndpoints f i.castSucc.succ = f i
    simp [withEndpoints]

private theorem card_end01 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (End01 n) = 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.card_congr (interiorEquiv m), Nat.card_fun, Nat.card_fin, Nat.add_sub_cancel,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The fixed endpoints leave `n - 2` free bits before excluding the common exceptions. -/
theorem card_length_four_candidates (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {w : End01 n // ¬ IsLengthFourException (List.ofFn w.val)} =
      2 ^ (n - 2) - n ^ 2 / 4 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun w : End01 n =>
    IsLengthFourException (List.ofFn w.val)))
  rw [Nat.card_sum, card_length_four_exceptions, card_end01 n hn] at h
  omega

/-- Fixed-endpoint words outside the common exception grammar.
At sizes zero and one the two endpoint requirements cannot both hold. -/
theorem card_length_four_candidates_all (n : ℕ) :
    Nat.card {w : End01 n // ¬ IsLengthFourException (List.ofFn w.val)} =
      (if n < 2 then 0 else 2 ^ (n - 2) - n ^ 2 / 4) := by
  by_cases hn : 2 ≤ n
  · simpa only [ite_eq_right (Nat.not_lt_of_ge hn)] using card_length_four_candidates n hn
  have hempty : IsEmpty {w : End01 n // ¬ IsLengthFourException (List.ofFn w.val)} := ⟨by
    intro w
    have hsize : n = 0 ∨ n = 1 := by omega
    rcases hsize with rfl | rfl
    · have hfirst := w.val.property.1
      rw [List.ofFn_zero] at hfirst
      cases hfirst
    · have h := (endpoints_iff (n := 1) (by decide) w.val.val).1 w.val.property
      exact Bool.false_ne_true (h.1.symm.trans h.2)⟩
  rw [ite_eq_left (Nat.lt_of_not_ge hn), @Nat.card_of_isEmpty _ hempty]

private def decodePositionThree {n : ℕ} (bits : List Bool) (hlen : bits.length = n)
    (h : IsPositionLengthThree bits) : RunsTwo n := by
  let q := trueRunsFrom false bits - 1
  let a := initialZeros bits - 1
  have bounds : q < (n - 1) / 2 ∧ a < n - 2 * (q + 1) := by
    dsimp only [q, a]
    obtain ⟨a, q, b, rfl⟩ := h
    rw [length_positionThreeWord] at hlen
    simp only [trueRuns_positionThreeWord, initialZeros_positionThreeWord, Nat.add_sub_cancel]
    constructor <;> omega
  exact ⟨⟨q, bounds.1⟩, ⟨a, bounds.2⟩⟩

private def positionBits {n : ℕ} (p : RunsTwo n) : List Bool :=
  positionThreeWord p.2.val p.1.val (n - 2 * (p.1.val + 1) - (p.2.val + 1))

private theorem length_positionBits {n : ℕ} (p : RunsTwo n) : (positionBits p).length = n := by
  rw [positionBits, length_positionThreeWord]
  have hj := p.2.isLt
  omega

private def encodePositionThree {n : ℕ} (p : RunsTwo n) :
    {w : Fin n → Bool // IsPositionLengthThree (List.ofFn w)} :=
  ⟨tupleOfList (positionBits p) (length_positionBits p), p.2.val, p.1.val, _,
    ofFn_tupleOfList (positionBits p) (length_positionBits p)⟩

private theorem ofFn_encodePositionThree {n : ℕ} (p : RunsTwo n) :
    List.ofFn (encodePositionThree p).val =
      positionThreeWord p.2.val p.1.val (n - 2 * (p.1.val + 1) - (p.2.val + 1)) :=
  ofFn_tupleOfList (positionBits p) (length_positionBits p)

/-- The position-side grammar reads back the two run indices even with no trailing zeros. -/
def positionThreeEquiv (n : ℕ) :
    {w : Fin n → Bool // IsPositionLengthThree (List.ofFn w)} ≃ RunsTwo n where
  toFun w := decodePositionThree (List.ofFn w.val) List.length_ofFn w.property
  invFun := encodePositionThree
  left_inv w := by
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn (encodePositionThree
      (decodePositionThree (List.ofFn w.val) List.length_ofFn w.property)).val = List.ofFn w.val
    obtain ⟨a, q, b, hw⟩ := w.property
    have hlen := congrArg List.length hw
    simp only [List.length_ofFn, length_positionThreeWord] at hlen
    have hb : n - 2 * (q + 1) - (a + 1) = b := by omega
    rw [ofFn_encodePositionThree]
    change positionThreeWord (initialZeros (List.ofFn w.val) - 1)
      (trueRunsFrom false (List.ofFn w.val) - 1)
      (n - 2 * ((trueRunsFrom false (List.ofFn w.val) - 1) + 1) -
        ((initialZeros (List.ofFn w.val) - 1) + 1)) = List.ofFn w.val
    simp only [hw, initialZeros_positionThreeWord, trueRuns_positionThreeWord,
      Nat.add_sub_cancel, hb]
  right_inv p := by
    apply runIndices_ext
    · change trueRunsFrom false (List.ofFn (encodePositionThree p).val) - 1 = p.1.val
      simp only [ofFn_encodePositionThree, trueRuns_positionThreeWord, Nat.add_sub_cancel]
    · change initialZeros (List.ofFn (encodePositionThree p).val) - 1 = p.2.val
      simp only [ofFn_encodePositionThree, initialZeros_positionThreeWord, Nat.add_sub_cancel]

private theorem card_runs_two (n : ℕ) : Nat.card (RunsTwo n) = (n - 1) ^ 2 / 4 := by
  change Nat.card (Σ i : Fin ((n - 1) / 2), Fin (n - 2 * (i.val + 1))) = _
  rw [Nat.card_sigma]
  simp_rw [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 2 * (i + 1)),
    ArcherCountingArithmetic.sum_runs_length_at_most_two]

/-- Number of nonidentity position-side words of decreasing length at most two. -/
theorem card_position_length_three (n : ℕ) :
    Nat.card {w : Fin n → Bool // IsPositionLengthThree (List.ofFn w)} = (n - 1) ^ 2 / 4 :=
  (Nat.card_congr (positionThreeEquiv n)).trans (card_runs_two n)

private theorem valueThree_last {m : ℕ} {w : Fin (m + 1) → Bool}
    (h : IsValueLengthThree (List.ofFn w)) : w (Fin.last m) = false := by
  obtain ⟨a, q, d, hw⟩ := h
  rw [List.ofFn_succ' w, List.concat_eq_append] at hw
  simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
    using congrArg List.getLast? hw

private def valueThreePrefixEquiv (m : ℕ) :
    {w : Fin (m + 1) → Bool // IsValueLengthThree (List.ofFn w)} ≃
      {w : End01 m // IsLengthFourException (List.ofFn w.val)} where
  toFun w := by
    let shortened : Fin m → Bool := fun i => w.val i.castSucc
    have hshortened : IsLengthFourException (List.ofFn shortened) := by
      obtain ⟨a, q, d, hw⟩ := w.property
      rw [List.ofFn_succ' w.val, List.concat_eq_append, valueThree_last w.property] at hw
      exact ⟨a, q, d, List.append_cancel_right hw⟩
    exact ⟨⟨shortened, exception_endpoints hshortened⟩, hshortened⟩
  invFun w := ⟨Fin.snoc (α := fun _ : Fin (m + 1) => Bool) w.val.val false, by
    obtain ⟨a, q, d, hw⟩ := w.property
    exact ⟨a, q, d, (ofFn_snoc w.val.val false).trans (congrArg (· ++ [false]) hw)⟩⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ofFn_injective
    change List.ofFn (Fin.snoc (α := fun _ : Fin (m + 1) => Bool)
      (fun i : Fin m => w.val i.castSucc) false) = List.ofFn w.val
    rw [ofFn_snoc, List.ofFn_succ' w.val, List.concat_eq_append, valueThree_last w.property]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change Fin.snoc (α := fun _ : Fin (m + 1) => Bool) w.val.val false i.castSucc =
      w.val.val i
    rw [Fin.snoc_castSucc]

/-- Appending a zero preserves both parameter indices. -/
private def runsAfterZero (m : ℕ) : RunsFour m ≃ RunsTwo (m + 1) := by
  change (Σ i : Fin (m / 2), Fin (m - 2 * (i.val + 1) + 1)) ≃
    (Σ i : Fin (m / 2), Fin (m + 1 - 2 * (i.val + 1)))
  refine Equiv.sigmaCongrRight fun i => finCongr ?_
  have hi := i.isLt
  omega

/-- Remove the final zero, then read the initial zero count and true run count. -/
def valueThreeEquiv (n : ℕ) :
    {w : Fin n → Bool // IsValueLengthThree (List.ofFn w)} ≃ RunsTwo n := by
  cases n with
  | zero =>
    letI : IsEmpty {w : Fin 0 → Bool // IsValueLengthThree (List.ofFn w)} := ⟨by
      intro w
      obtain ⟨a, q, d, hw⟩ := w.property
      have hlen := congrArg List.length hw
      simp only [List.length_ofFn, List.length_append, List.length_singleton] at hlen
      omega⟩
    letI : IsEmpty (RunsTwo 0) := ⟨fun p => Fin.elim0 (show Fin 0 from p.1)⟩
    exact Equiv.equivOfIsEmpty _ _
  | succ m =>
    exact (valueThreePrefixEquiv m).trans
      ((lengthFourExceptionEquiv m).trans (runsAfterZero m))

/-- Number of nonidentity value-side words of decreasing length at most two. -/
theorem card_value_length_three (n : ℕ) :
    Nat.card {w : Fin n → Bool // IsValueLengthThree (List.ofFn w)} = (n - 1) ^ 2 / 4 :=
  (Nat.card_congr (valueThreeEquiv n)).trans (card_runs_two n)

end ArcherBinaryRunCounts
