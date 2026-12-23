/- GID: D5/S1/Words/Complexity/ThueMorsePolynomial
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/ThueMorsePolynomial
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Uniform polynomial growth of Thue-Morse period set complexity. -/

import D5.S1.Words.Complexity.ThueMorsePeriodSets
import D5.S1.Words.ThueMorseDyadic

/-!
Nine substitution steps give a uniform gain of five. The argument and finite
witness generator are in Research #153 (7987015753) and Requests #2913 (7987500041).
Period conventions follow Rampersad and Shallit, arXiv:2612.19321.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Complexity.ThueMorsePolynomial

open ThueMorsePeriodSets ThueMorseDyadic Finset

/- Bit i is the i-th bit of the ninth substitution block of zero. -/
private def block : Nat :=
  0x96696996699696696996966996696996699696699669699696696996699696696996966996696996966969966996966996696996699696696996966996696996

set_option maxRecDepth 4096 in
private theorem parityBlock (r : Nat) (hr : r < 512) : block.testBit r = thueMorse r := by
  have h : ∀ i : Fin 512, block.testBit i.val = thueMorse i.val := by decide +kernel
  exact h ⟨r,hr⟩

private def cut (t j h : Nat) := (t >>> j) % (2 ^ h)

private def lastBlock (a : Bool) := if a then block ^^^ (2^512 - 1) else block

private def border (a : Bool) (j q h : Nat) : Bool :=
  cut block j h == cut (lastBlock a) (q + 1 - h) h

/- The first three bits select the length increment, carry and endpoint class.
Five 9-bit starts follow, then ten 8-bit distinguishing border lengths. -/
private def inc (z : Nat) := z % 2
private def carry (z : Nat) := (z >>> 1) % 2
private def off (z : Nat) (i : Fin 5) := (z >>> (3 + 9*i.val)) % 512
private def sep (z : Nat) (i j : Fin 5) :=
  (z >>> (48 + 8 * (j.val * (j.val - 1) / 2 + i.val))) % 256

private def stop (z t : Nat) (i : Fin 5) := (off z i + t) % 512

private def localTest (a : Bool) (z t h : Nat) (i : Fin 5) : Bool :=
  border a (off z i) (stop z t i) h

private def fits (z t h : Nat) (i : Fin 5) : Prop :=
  off z i + h ≤ 512 ∧ h ≤ stop z t i + 1

private instance (z t h : Nat) (i : Fin 5) : Decidable (fits z t h i) := by
  unfold fits
  infer_instance

private def valid (s : Nat) (o a : Bool) (c z : Nat) : Prop :=
  s + inc z < 512 ∧ (o = true → inc z = 0) ∧
  (∀ i : Fin 5, (off z i + (s + inc z)) / 512 = c ∧
    (block.testBit (off z i) ^^ (lastBlock a).testBit (stop z (s + inc z) i)) = o) ∧
  ∀ i j : Fin 5, i < j →
    0 < sep z i j ∧ fits z (s + inc z) (sep z i j) i ∧ fits z (s + inc z) (sep z i j) j ∧
      localTest a z (s + inc z) (sep z i j) i ≠ localTest a z (s + inc z) (sep z i j) j

private instance (s : Nat) (o a : Bool) (c z : Nat) : Decidable (valid s o a c z) := by
  unfold valid
  infer_instance

private def good (s : Nat) (o : Bool) (z : Nat) : Bool :=
  if z.testBit 2 then decide (valid s o true (carry z) z)
  else decide (valid s o false 0 z) && decide (valid s o false 1 (z >>> 128))

private def chunk (s : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u,v) :: xs => good s true u && good s false v && chunk (s+1) xs

private def ready (s : Nat) : Prop := ∀ o : Bool, ∃ z, good s o z = true

private theorem checked (s : Nat) (xs : List (Nat × Nat)) (h : chunk s xs = true)
    (i : Nat) (lo : s ≤ i) (hi : i < s + xs.length) : ready i := by
  induction xs generalizing s with
  | nil => simp at hi; omega
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    simp only [chunk,Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    by_cases e : s = i
    · subst i
      intro o
      cases o
      · exact ⟨v,h.1.2⟩
      · exact ⟨u,h.1.1⟩
    exact ih (s+1) h.2 (by omega) (by omega)

private theorem batch0 (s : Nat) (lo : 0 ≤ s) (hi : s < 8) : ready s := by
  exact checked 0
    [(0x411111111111112121419d52ad52aaac,0x421212121212122222429d52ad52aaa5),
     (0x421212121212122222429cd26d329aac,0x421212121212122222429d52ad52aaa4),
     (0x431313131313132323439dd2ed52ba9c,0x431313131313132323439cd26d129aac),
     (0x441414141414142424449dd2ed32ba9c,0x441414141414142424449d52ad52aa94),
     (0x451515151515152525459bd1ec927abc,0x451515151515152525459dd2ed12ba9c),
     (0x461616161616162626469ad16cb25aac,0x461616161616162626469bd1ec727abc),
     (0x471717171717172727479bd1ec527abc,0x471717171717172727479ad16c925aac),
     (0x481818181818182828489bd1ec327abc,0x481818181818182828489b51ac526ab4)]
    (by decide +kernel) s lo hi

end D5.S1.Words.Complexity.ThueMorsePolynomial
