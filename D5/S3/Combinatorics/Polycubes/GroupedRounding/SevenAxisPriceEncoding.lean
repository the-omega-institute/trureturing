/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisPriceEncoding
   generality: I
   mirror-B: none(waiver:covered-by-seven-axis-cutoff-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded base-128 digits recover the radius-price coefficients. -/
import Mathlib.Tactic

/-! Bounded base-128 digits recover the radius-price coefficients. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails

namespace SevenPriceDigits

def encode (digits : List Nat) : Nat :=
  digits.foldl (fun acc digit => (acc <<< 7) ||| digit) 0

theorem reverse_step (digits : List Nat) (digit : Nat) :
    encode (digits ++ [digit]) = (encode digits <<< 7) ||| digit := by
  simp [encode, List.foldl_append]

def digitOf (code place : Nat) : Nat := code / 128^place % 128

theorem digitOf_drop (code place : Nat) :
    digitOf code (place+1) = digitOf (code/128) place := by
  unfold digitOf
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ', show (128:Nat) * 128^place = 128*128^place by rfl]

theorem numeral_digit (digits : List Nat) (bounded : ∀ d ∈ digits, d < 128)
    (place : Nat) (within : place < digits.length) :
    digitOf (encode digits) place = digits.reverse[place]'(by simpa using within) := by
  induction digits using List.reverseRecOn generalizing place with
  | nil => simp at within
  | append_singleton earlierDigits digit ih =>
    have less := bounded digit (by simp)
    have previous (d : Nat) (h : d ∈ earlierDigits) := bounded d (by simp [h])
    have packed : encode (earlierDigits ++ [digit]) = encode earlierDigits * 128 + digit := by
      rw [reverse_step,
        ← Nat.shiftLeft_add_eq_or_of_lt (show digit < 2^7 from less), Nat.shiftLeft_eq]
    rw [packed]
    have rem : (encode earlierDigits * 128 + digit) % 128 = digit := by omega
    have quot : (encode earlierDigits * 128 + digit) / 128 = encode earlierDigits := by omega
    cases place with
    | zero => simp [digitOf, rem]
    | succ p =>
      have inside : p < earlierDigits.length := by simp only [List.length_append, List.length_singleton] at within; omega
      simpa only [digitOf_drop, quot, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.getElem_cons_succ] using ih previous p inside

theorem encoded_bound (digits : List Nat) (bounded : ∀ d ∈ digits, d < 128) :
    encode digits < 128^digits.length := by
  induction digits using List.reverseRecOn with
  | nil => decide
  | append_singleton earlierDigits digit ih =>
    have less := bounded digit (by simp)
    have previous := ih (fun d hd => bounded d (by simp [hd]))
    have packed : encode (earlierDigits ++ [digit]) = encode earlierDigits * 128 + digit := by
      rw [reverse_step,
        ← Nat.shiftLeft_add_eq_or_of_lt (show digit < 2^7 from less), Nat.shiftLeft_eq]
    rw [packed, List.length_append, List.length_singleton, Nat.pow_succ]
    omega

theorem top_digit (first : Nat) (tail : List Nat) (bounded : ∀ d ∈ tail, d < 128) :
    encode (first :: tail) / 128^tail.length = first := by
  have split : encode (first :: tail) = first * 128^tail.length + encode tail := by
    induction tail using List.reverseRecOn with
    | nil => simp [encode]
    | append_singleton earlierDigits digit ih =>
      have less := bounded digit (by simp)
      have previous := ih (fun d hd => bounded d (by simp [hd]))
      rw [show first :: (earlierDigits ++ [digit]) = (first :: earlierDigits) ++ [digit] from rfl]
      simp only [reverse_step]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (show digit < 2^7 from less),
        ← Nat.shiftLeft_add_eq_or_of_lt (show digit < 2^7 from less), Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        previous, List.length_append, List.length_singleton, Nat.pow_succ]
      ring
  rw [split, Nat.mul_comm first, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (encoded_bound tail bounded), Nat.add_zero]

end SevenPriceDigits
end D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisCutoffDetails
