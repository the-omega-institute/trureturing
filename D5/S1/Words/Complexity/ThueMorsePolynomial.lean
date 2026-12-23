/- GID: D5/S1/Words/Complexity/ThueMorsePolynomial
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/ThueMorsePolynomial
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Uniform polynomial growth of Thue-Morse period set complexity. -/

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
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

private def ends (i L : Nat) : Bool :=
  thueMorse i ^^ thueMorse (i + (L - 1))

open Classical in
private noncomputable def group (a : Bool) (L : Nat) : Finset (Finset Nat) :=
  (family L).filter fun S => ∃ i, periods i L = S ∧ ends i L = a

private theorem mem {i n p : Nat} :
    p ∈ periods i n ↔ p < n ∧ 0 < p ∧
      ∀ r : Nat, r + p < n → thueMorse (i + r) = thueMorse (i + r + p) := by
  classical
  simp only [periods, mem_filter, mem_range]

private theorem member {i n : Nat} {a : Bool} (h : ends i n = a) :
    periods i n ∈ group a n := by
  classical
  refine mem_filter.mpr ⟨?_, i, rfl, h⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ hp => mem_range.mpr (mem.mp hp).1), i, rfl⟩

private theorem digit (i r : Nat) (h : r < 512) :
    thueMorse (i * 512 + r) = (thueMorse i ^^ thueMorse r) :=
  dyadic_block 9 i r h

private theorem bits (x y j q h : Nat) :
    cut x j h = cut y q h ↔ ∀ r, r < h → x.testBit (j + r) = y.testBit (q + r) := by
  constructor
  · intro e r hr
    have p := congrArg (fun a : Nat => a.testBit r) e
    simpa [cut, Nat.testBit_mod_two_pow, hr, Nat.testBit_shiftRight, Nat.add_comm] using p
  · intro p
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < h
    · simp only [cut, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      rw [p r hr]
    · simp [cut, Nat.testBit_mod_two_pow, hr]

private theorem lastBit (a : Bool) (r : Nat) (hr : r < 512) :
    (lastBlock a).testBit r = (a ^^ thueMorse r) := by
  cases a
  · simp [lastBlock, parityBlock r hr]
  · simp [lastBlock, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hr, parityBlock r hr]

private theorem doubleEq (i j r p : Nat) :
    thueMorse (i * 512 + j + r) = thueMorse (i * 512 + j + r + p * 512) ↔
    thueMorse (i + (j + r) / 512) = thueMorse (i + (j + r) / 512 + p) := by
  have hr : (j + r) % 512 < 512 := Nat.mod_lt _ (by decide)
  rw [show i * 512 + j + r + p * 512 = (i + (j + r) / 512 + p) * 512 + (j + r) % 512 by omega,
      show i * 512 + j + r = (i + (j + r) / 512) * 512 + (j + r) % 512 by omega,
      digit _ _ hr, digit _ _ hr]
  exact (by decide : ∀ x y b : Bool, (x ^^ b) = (y ^^ b) ↔ x = y) _ _ _

private theorem projects {i j d t c p : Nat}
    (hj : j < 512) (hc : (j + t) / 512 = c) (hp : p ≤ d) :
    p * 512 ∈ periods (i * 512 + j) (d * 512 + t + 1) ↔ p ∈ periods i (d + 1 + c) := by
  rw [mem, mem]
  constructor
  · rintro ⟨_, pos, h⟩
    refine ⟨by omega, by omega, ?_⟩
    intro u hu
    have e := (doubleEq i j (512 * u - j) p).mp (h _ (by omega))
    rwa [show (j + (512 * u - j)) / 512 = u by omega] at e
  · rintro ⟨_, pos, h⟩
    refine ⟨by omega, by omega, ?_⟩
    intro r hr
    exact (doubleEq i j r p).mpr (h _ (by omega))

private theorem endpoint {i n : Nat} (hn : 2 ≤ n) :
    n - 1 ∈ periods i n ↔ ends i n = false := by
  unfold ends
  rw [mem, show ∀ x y : Bool, (x ^^ y) = false ↔ x = y by decide]
  constructor
  · exact fun h => h.2.2 0 (by omega)
  · intro e
    refine ⟨by omega, by omega, ?_⟩
    intro r hr
    obtain rfl : r = 0 := by omega
    exact e

private theorem recover {i j i' j' d t c : Nat}
    (hd : 0 < d) (ht : t < 512) (hj : j < 512) (hj' : j' < 512)
    (hc : (j + t) / 512 = c) (hc' : (j' + t) / 512 = c)
    (he : ends i (d + 1 + c) = ends i' (d + 1 + c))
    (eq : periods (i * 512 + j) (d * 512 + t + 1) = periods (i' * 512 + j') (d * 512 + t + 1)) :
    periods i (d + 1 + c) = periods i' (d + 1 + c) := by
  ext p
  by_cases hp : p ≤ d
  · rw [← projects hj hc hp, ← projects hj' hc' hp, eq]
  by_cases h : p < d + 1 + c
  · have e : p = d + 1 + c - 1 := by omega
    rw [e, endpoint (by omega), endpoint (by omega), he]
  simp only [mem, h, false_and]

private theorem childEnds {i j d t c : Nat} {a : Bool}
    (hj : j < 512) (hc : (j + t) / 512 = c) (he : ends i (d + 1 + c) = a) :
    ends (i * 512 + j) (d * 512 + t + 1) =
      (block.testBit j ^^ (lastBlock a).testBit ((j + t) % 512)) := by
  have hq : (j + t) % 512 < 512 := Nat.mod_lt _ (by decide)
  unfold ends at *
  rw [show i + (d + 1 + c - 1) = i + d + c by omega] at he
  rw [show i * 512 + j + (d * 512 + t + 1 - 1) =
    (i + d + c) * 512 + (j + t) % 512 by omega,
    digit _ _ hj, digit _ _ hq, parityBlock _ hj, lastBit _ _ hq, ← he]
  exact (by decide : ∀ x y z u : Bool, ((x ^^ y) ^^ (z ^^ u)) =
    (y ^^ ((x ^^ z) ^^ u))) _ _ _ _

private theorem localIff {i j d t c h : Nat} {a : Bool}
    (hd : 0 < d) (hc : (j + t) / 512 = c) (he : ends i (d + 1 + c) = a)
    (hp : 0 < h) (hl : j + h ≤ 512) (hr : h ≤ (j + t) % 512 + 1) :
    border a j ((j + t) % 512) h = true ↔
      d * 512 + t + 1 - h ∈ periods (i * 512 + j) (d * 512 + t + 1) := by
  unfold ends at he
  rw [show i + (d + 1 + c - 1) = i + d + c by omega] at he
  rw [border, beq_iff_eq, bits, mem]
  have test : ∀ r, r < h →
      (block.testBit (j + r) =
        (lastBlock a).testBit ((j + t) % 512 + 1 - h + r) ↔
        thueMorse (i * 512 + j + r) =
        thueMorse (i * 512 + j + r + (d * 512 + t + 1 - h))) := by
    intro r hlt
    have h₁ : j + r < 512 := by omega
    have h₂ : (j + t) % 512 + 1 - h + r < 512 := by omega
    rw [show i * 512 + j + r + (d * 512 + t + 1 - h) =
        (i + d + c) * 512 + ((j + t) % 512 + 1 - h + r) by omega,
      Nat.add_assoc (i * 512) j r, digit _ _ h₁, digit _ _ h₂,
      parityBlock _ h₁, lastBit _ _ h₂, ← he]
    exact (by decide : ∀ x y z u : Bool, y = ((x ^^ z) ^^ u) ↔
      (x ^^ y) = (z ^^ u)) _ _ _ _
  constructor
  · intro e
    refine ⟨by omega, by omega, ?_⟩
    intro r hlt
    exact (test r (by omega)).mp (e r (by omega))
  · intro e r hlt
    exact (test r hlt).mpr (e.2.2 r (by omega))

private theorem separate {i d s c z : Nat} {a o : Bool} {u v : Fin 5}
    (hd : 0 < d) (hv : valid s o a c z) (he : ends i (d + 1 + c) = a) (lt : u < v) :
    periods (i * 512 + off z u) (d * 512 + (s + inc z) + 1) ≠
    periods (i * 512 + off z v) (d * 512 + (s + inc z) + 1) := by
  intro eq
  obtain ⟨hp, hu, hw, ne⟩ := hv.2.2.2 u v lt
  have eu := localIff hd (hv.2.2.1 u).1 he hp hu.1 hu.2
  have ev := localIff hd (hv.2.2.1 v).1 he hp hw.1 hw.2
  rw [eq] at eu
  apply ne
  exact (by decide : ∀ x y : Bool, (x = true ↔ y = true) → x = y) _ _ (eu.trans ev.symm)

private theorem gain {d s c z : Nat} {a o : Bool} (hd : 0 < d) (hv : valid s o a c z) :
    5 * (group a (d + 1 + c)).card ≤ (group o (d * 512 + (s + inc z) + 1)).card := by
  classical
  let L := d + 1 + c
  let N := d * 512 + (s + inc z) + 1
  let U := group a L
  have hg : ∀ S ∈ U, ∃ i, periods i L = S ∧ ends i L = a :=
    fun _ h => (mem_filter.mp h).2
  choose! rep hr he using hg
  let f : Finset Nat × Fin 5 → Finset Nat :=
    fun x => periods (rep x.1 * 512 + off z x.2) N
  have small : ∀ u : Fin 5, off z u < 512 :=
    fun _ => Nat.mod_lt _ (by decide)
  suffices (U ×ˢ (univ : Finset (Fin 5))).card ≤ (group o N).card by
    simpa only [card_product, card_univ, Fintype.card_fin, Nat.mul_comm _ 5] using this
  apply card_le_card_of_injOn f
  · rintro ⟨S, u⟩ h
    have hs := (mem_product.mp h).1
    exact member ((childEnds (small u) (hv.2.2.1 u).1 (he S hs)).trans (hv.2.2.1 u).2)
  · rintro ⟨S, u⟩ hs ⟨T, v⟩ ht eq
    have hS := (mem_product.mp hs).1
    have hT := (mem_product.mp ht).1
    have hST : S = T := by
      rw [← hr S hS, ← hr T hT]
      exact recover hd hv.1 (small u) (small v) (hv.2.2.1 u).1 (hv.2.2.1 v).1
        ((he S hS).trans (he T hT).symm) eq
    subst T
    rcases (show u < v ∨ u = v ∨ v < u by omega) with h|h|h
    · exact (separate hd hv (he S hS) h eq).elim
    · rw [h]
    · exact (separate hd hv (he S hS) h eq.symm).elim

private theorem witness (p : Nat) (hp : 0 < p) (a : Bool) :
    ∃ i, (thueMorse i ^^ thueMorse (i + p)) = a := by
  induction p using Nat.strong_induction_on generalizing a with
  | h p ih =>
  by_cases one : p = 1
  · subst p
    cases a
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  by_cases ev : p = 2 * (p / 2)
  · obtain ⟨i, hi⟩ := ih (p / 2) (by omega) (by omega) a
    refine ⟨2 * i, ?_⟩
    rw [show 2 * i + p = 2 * (i + p / 2) by omega, thueMorse_two_mul, thueMorse_two_mul]
    exact hi
  · obtain ⟨i, hi⟩ := ih (p / 2) (by omega) (by omega) (!a)
    refine ⟨2 * i, ?_⟩
    rw [show 2 * i + p = 2 * (i + p / 2) + 1 by omega,
        thueMorse_two_mul, thueMorse_two_mul_add_one]
    exact (by decide : ∀ x y b : Bool, (x ^^ y) = (!b) → (x ^^ (!y)) = b) _ _ _ hi

private theorem nextStep {n d s B : Nat} (hd : 0 < d) (hn : n = d * 512 + s + 1)
    (rd : ready s) (hD : ∀ c : Nat, c ≤ 1 → B ≤ (group true (d + 1 + c)).card)
    (hE : ∃ c : Nat, c ≤ 1 ∧ B ≤ (group false (d + 1 + c)).card)
    (o : Bool) :
    ∃ b : Nat, b ≤ 1 ∧ (o = true → b = 0) ∧ 5 * B ≤ (group o (n + b)).card := by
  have go : ∀ a c z, valid s o a c z → B ≤ (group a (d + 1 + c)).card →
      ∃ b : Nat, b ≤ 1 ∧ (o = true → b = 0) ∧ 5 * B ≤ (group o (n + b)).card := by
    intro a c z hv hB
    refine ⟨inc z, by unfold inc; omega, hv.2.1, ?_⟩
    rw [show n + inc z = d * 512 + (s + inc z) + 1 by omega]
    exact (Nat.mul_le_mul_left 5 hB).trans (gain hd hv)
  obtain ⟨z, hz⟩ := rd o
  unfold good at hz
  split at hz
  · exact go true (carry z) z (of_decide_eq_true hz) (hD _ (by unfold carry; omega))
  · rw [Bool.and_eq_true] at hz
    obtain ⟨c, hc, hB⟩ := hE
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
    · exact go false 0 z (of_decide_eq_true hz.1) hB
    · exact go false 1 (z >>> 128) (of_decide_eq_true hz.2) hB

private theorem growth (cert : ∀ s, s < 512 → ready s) (k n : Nat) (hn : 512 ^ k < n) :
    5 ^ k ≤ (group true n).card ∧
    ∃ b : Nat, b ≤ 1 ∧ 5 ^ k ≤ (group false (n + b)).card := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at *
    have h : ∀ a, 1 ≤ (group a n).card := by
      intro a
      obtain ⟨i, hi⟩ := witness (n - 1) (by omega) a
      exact card_pos.mpr ⟨periods i n, member (i := i) (n := n) hi⟩
    exact ⟨h true, 0, by omega, h false⟩
  | succ k ih =>
    rw [pow_succ] at hn
    rw [pow_succ, Nat.mul_comm _ 5]
    let d := (n - 1) / 512
    let s := (n - 1) % 512
    have hpow : 0 < 512 ^ k := Nat.pow_pos (by decide)
    have hdk : 512 ^ k ≤ d := by unfold d; omega
    have dn : n = d * 512 + s + 1 := by unfold d s; omega
    have step := nextStep (B := 5 ^ k) (by omega) dn (cert s (Nat.mod_lt _ (by decide)))
      (fun c _ => (ih (d + 1 + c) (by omega)).1) (ih (d + 1) (by omega)).2
    obtain ⟨b, _, hb, h⟩ := step true
    rw [hb rfl, Nat.add_zero] at h
    obtain ⟨u, hu, _, e⟩ := step false
    exact ⟨h, u, hu, e⟩

private theorem bound (cert : ∀ s, s < 512 → ready s) (k n : Nat) (hn : 512 ^ k < n) :
    5 ^ k ≤ rho n := by
  classical
  exact (growth cert k n hn).1.trans (card_le_card (filter_subset _ _))

private theorem batch8 (s : Nat) (lo : 8 ≤ s) (hi : s < 16) : ready s := by
  exact checked 8
    [(0x491919191919192929497f4fad32ea74,0x491919191919192929499bd1ec127abc),
     (0x4a1a1a1a1a1a1a2a2a4a7fcfecf2fa7c,0x4a1a1a1a1a1a1a2a2a4a7f4fad12ea74),
     (0x4b1b1b1b1b1b1b2b2b4b9ad16c125afc,0x4b1b1b1b1b1b1b2b2b4b7fcfecd2fa7c),
     (0x4c1c1c1c1c1c1c2c2c4c7dceed32ba5c,0x4c1c1c1c1c1c1c2c2c4c7fcfecb2fa7c),
     (0x4d1d1d1d1d1d1d2d2d4d7f4facb2ea74,0x4d1d1d1d1d1d1d2d2d4d7dceed12ba5c),
     (0x4e1e1e1e1e1e1e2e2e4e7ecf6cb2da6c,0x4e1e1e1e1e1e1e2e2e4e7f4fac92ea74),
     (0x4f1f1f1f1f1f1f2f2f4f7d4eacf2aa54,0x4f1f1f1f1f1f1f2f2f4f7ecf6c92da6c),
     (0x502020202020203030507fcfec32fa7c,0x502020202020203030507d4eacd2aa54)]
    (by decide +kernel) s lo hi

private theorem batch16 (s : Nat) (lo : 16 ≤ s) (hi : s < 24) : ready s := by
  exact checked 16
    [(0x510303030303033131518fd7ee51daec,0x512121212121213131517fcfec12fa7c),
     (0x520404040404043232528bd5ee31daec,0x520a0a0a0a0a0a3232528e572df1fafc),
     (0x5303030303030333335396d36dd1fafc,0x530505050505053333538bd5ee11daec),
     (0x540c0c0c0c0c0c3434548dd6edb1fafc,0x5404040404040434345496532dd1eaf4),
     (0x552525252525253535557d4eac32aa54,0x550d0d0d0d0d0d3535558dd6ed91fafc),
     (0x5606060606060636365694d26d71fafc,0x560606060606063636569552ae717abc),
     (0x570303030303033737578ed76e517abc,0x5707070707070737375794d26d51fafc),
     (0x580808080808083838587fcfee317abc,0x581010101010103838588b55ad71daec)]
    (by decide +kernel) s lo hi

private theorem batch24 (s : Nat) (lo : 24 ≤ s) (hi : s < 32) : ready s := by
  exact checked 24
    [(0x5909090909090939395992d16d51daec,0x590909090909093939597fcfee117abc),
     (0x5a0a0a0a0a0a0a3a3a5a92d16d31daec,0x5a0a0a0a0a0a0a3a3a5a92512d51cae4),
     (0x3b3b03035b030303035bb8456aafe9f4,0x5b0b0b0b0b0b0b3b3b5b92d16d11daec),
     (0x5c0c0c0c0c0c0c3c3c5c91d0ed31badc,0x5c0c0c0c0c0c0c3c3c5c7f4fadf15aac),
     (0x5d0505050505053d3d5d8954add15aac,0x5d0d0d0d0d0d0d3d3d5d91d0ed11badc),
     (0x5e0e0e0e0e0e0e3e3e5e7dceedb15aac,0x5e0606060606063e3e5e8954ac71fafc),
     (0x5f0303030303033f3f5f8cd66c51fafc,0x5f0f0f0f0f0f0f3f3f5f7dceed915aac),
     (0x600202020202024040608a552c31fafc,0x601010101010104040607dceec51eaf4)]
    (by decide +kernel) s lo hi

private theorem batch32 (s : Nat) (lo : 32 ≤ s) (hi : s < 40) : ready s := by
  exact checked 32
    [(0x30303036105050505619cbfa7cfa9d4,0x40404046206060606629c3fa7cfa9d5),
     (0x60606066212121212629ebe672ff9fc,0x40404046206060606629c3fa7cfa9d4),
     (0x630202020202024343637dceec11dafc,0x70707076313131313639ebe672ff9fc),
     (0x4040404640808080864afbbe5efb9dc,0x44440404640404040464b0472bcff9fc),
     (0x45450505650505050565b0c6ab4fe9f4,0x5050505650909090965afbbe5efb9dc),
     (0x46460606660606060666b0c66befd9ec,0x6060606661616161666ad3de6efe9f4),
     (0x30303036717171717679cbde6efa9d4,0x47470707670707070767b0466befd9ec),
     (0x8080808681818181868a7bde6eff9fc,0x8080808681818181868aebda6cfa9d4)]
    (by decide +kernel) s lo hi

private theorem batch40 (s : Nat) (lo : 40 ≤ s) (hi : s < 48) : ready s := by
  exact checked 40
    [(0x69050505050505494969774bac515aec,0x9090909691919191969a7bde6eff9fc),
     (0x4a4a0a0a6a0a0a0a0a6ab0c56baef97c,0x4a4a0a0a6a0a0a0a0a6ab1452b8ff9fc),
     (0x4b4b0b0b6b0b0b0b0b6bb3c3a9cfe9f4,0x4b4b0b0b6b0b0b0b0b6bb0456baef97c),
     (0x4c4c0c0c6c0c0c0c0c6cb0c4eb6ff9fc,0xc0c0c0c6c1c1c1c1c6ca73be5efe9f4),
     (0x1d1d05056d050505056d993ea74ee974,0x4d4d0d0d6d0d0d0d0d6db044eb6ff9fc),
     (0xe0e0e0e6e1e1e1e1e6ea5bb65afb9dc,0x6e0606060606060e0e6e7d4eabeee974),
     (0x6f0303030303030f0f6f7ecf6beea954,0xf0f0f0f6f1f1f1f1f6fa5bb65afb9dc),
     (0x700202020202021010707d4eabeef97c,0x10101010702020202070af3aa54fb9dc)]
    (by decide +kernel) s lo hi

private theorem batch48 (s : Nat) (lo : 48 ≤ s) (hi : s < 56) : ready s := by
  exact checked 48
    [(0x51511111711111111171b2c2a94fa9d4,0x52521212721212121272b242a94fa9d5),
     (0x52521212721212121272b2c26bef99cc,0x52521212721212121272b242a94fa9d4),
     (0x13130303730303030373aebb65aee974,0x53531313731313131373b2426bef99cc),
     (0x54541414741414141474b0c2e96fb9dc,0x74040404040404141474764b2baee974),
     (0x30303031515057505059bd69d52aaec,0x55551515751515151575b042e96fb9dc),
     (0x7606060606060616167674ca6baeb95c,0x56561616761616161676b1c1ebef79bc),
     (0x57571717771717171777b141ebef79bc,0x7707070707070717177774ca6baeb95c),
     (0x58581818781818181878b0c1ebef79bc,0x58581818781818181878b141abcf69b4)]
    (by decide +kernel) s lo hi

private theorem batch56 (s : Nat) (lo : 56 ≤ s) (hi : s < 64) : ready s := by
  exact checked 56
    [(0x19190909790909090979aab964aea954,0x59591919791919191979b041ebef79bc),
     (0x1a1a0a0a7a0a0a0a0a7aaab964aff9fc,0x7a0a0a0a0a0a0a1a1a7a72492aeea954),
     (0x7b1b1b031b1b037b030382d7deb35abc,0x1b1b0b0b7b0b0b0b0b7baab964aff9fc),
     (0x7c0c0c0c0c0c0c1c1c7c71c8eaeeb95c,0x7c0404040404041c1c7c7a4d2acff9fc),
     (0x1d1d05057d050505057dad3ca64fe9f4,0x7d0d0d0d0d0d0d1d1d7d71c8eaeeb95c),
     (0x7e0606060606061e1e7e78cc6aefd9ec,0x1e1e06067e060606067ead3ca64fe9f4),
     (0x1f1f03037f030303037faaba652fa9d4,0x7f0707070707071f1f7f78cc6aefd9ec),
     (0x20200202800202020280ab3f278ff9fc,0x404040408080820208094576aafa9d4)]
    (by decide +kernel) s lo hi

private theorem batch64 (s : Nat) (lo : 64 ≤ s) (hi : s < 72) : ready s := by
  exact checked 64
    [(0x9030303030303050509b055ea55daac,0x40404040606060a0a22ab54ab9549fd),
     (0xa04040404040406060aafd5ea35daac,0x40404040606060a0a22ab54ab9549fc),
     (0x23020202020202830303a9cfdfb3d9f4,0xb05050505050507070bafd5ea360aac),
     (0x40404040808080c0c249bd3eb7539fc,0xc030303030303840404ad549f93c9f4),
     (0x20202020d03030303859dd7eaefa9d4,0x50505050909090d0d259bd3ec1539fc),
     (0xe040404040404860606aed55f3399dc,0x404040486060606060eab3ea755fabc),
     (0xf0f030327030303030fb05467b5fabc,0xf050505050505870707aed55f3399dc),
     (0x20202028808080808109d3be5f5fabc,0x880808080808081010287acd6bd569dc)]
    (by decide +kernel) s lo hi

private theorem batch72 (s : Nat) (lo : 72 ≤ s) (hi : s < 80) : ready s := by
  exact checked 72
    [(0x29050505050505890909a74f9eb359d4,0x2a0606060606068a0a0aa74f9e9349d5),
     (0x60606068a0a0a0a0a2a9ebd66b4f9fc,0x2a0606060606068a0a0aa74f9e9349d4),
     (0xb0b030313030303038b96d76c0ee974,0x70707078b0b0b0b0b2b9ebd66b4f9fc),
     (0x40404040808088c0c0cafd2de7339dc,0x40404048c0c0c0c0c2cb03ba5d4f9fc),
     (0xd0d050515050505052d9556aa54e9f4,0x50505050909098d0d0dafd2de7339dc),
     (0x60606068e0e0e0e0e2eafbae574d9ec,0x60606068e0e0e0e0e2eb037e3f4e9f4),
     (0x30303038f0f0f0f0f2f9cb7e3f4a9d4,0x70707078f0f0f0f0f2fb03ae574d9ec),
     (0x20202029010101010309e37e3f4f9fc,0x8080808901010101030aebae574a9d4)]
    (by decide +kernel) s lo hi

private theorem batch80 (s : Nat) (lo : 80 ≤ s) (hi : s < 88) : ready s := by
  exact checked 80
    [(0x91050505050505090991774babaea954,0x60606060a0a0a92121297571d52aafd),
     (0x60606060a0a0a92121296d75d32997c,0x60606060a0a0a92121297571d52aafc),
     (0x931313031313033303036ec76c13dafc,0x70707070b0b0b93131396d75d32997c),
     (0x80808080c0c0c9414147fd6dd72bafc,0x40404049414141414349fb763b5e97c),
     (0x35050505050505951515a54f9bb1d974,0x90909090d0d0d9515157fd6dd72bafc),
     (0x60606069616161616369eb763b5f96c,0x60606060e0e0e9616169f55dcf27974),
     (0x30303030f0f0f971717aed5dcf27954,0x70707079717171717379eb763b5f96c),
     (0x80808081010109818189fd5dcf2797c,0x10101010981818181838ab39a4d5d954)]
    (by decide +kernel) s lo hi

private theorem batch88 (s : Nat) (lo : 88 ≤ s) (hi : s < 96) : ready s := by
  exact checked 88
    [(0x991919091919093909096ac568b35aec,0x90909091111119919199fd5dcf2797c),
     (0x1a1a0a0a3a0a0a0a0a1a8ad166affaec,0xa0a0a0a9a1a1a1a1a3a9fb5e2f5c97c),
     (0x30303030b0b0b9b1b1b96cf9af17974,0x1b1b0b0b3b0b0b0b0b1b8ad826affaec),
     (0xc0c0c0c9c1c1c1c1c3c9fb5e2f5b97c,0xc0c0c0c9c1c1c1c1c3c9f35a2d55974),
     (0x9d1d05051d050505051d7148a54feaac,0xd0d0d0d9d1d1d1d1d3d9fb5e2f5b97c),
     (0xe0e0e0e9e1e1e1e1e3e9db5e2f5595c,0x9e1e06061e060606061e7148a54feafc),
     (0x1f1f03033f030303031f8ad665afaafc,0xf0f0f0f9f1f1f1f1f3f9db5e2f5595c),
     (0x202002024002020202208b55254ffafc,0x10101010a020202020409db562b5e95c)]
    (by decide +kernel) s lo hi

private theorem batch96 (s : Nat) (lo : 96 ≤ s) (hi : s < 104) : ready s := by
  exact checked 96
    [(0x210909090909091111218ec967515954,0x220a0a0a0a0a0a1212228e4927514955),
     (0x220a0a0a0a0a0a1212228ec967315afc,0x220a0a0a0a0a0a1212228e4927514954),
     (0x2302020202020223030389cadfb5d7f4,0x230b0b0b0b0b0b1313238ec967315afc),
     (0x240c0c0c0c0c0c1414248dc8e771395c,0x3030303240404040424953f2b8feaec),
     (0x250303030303032505058bd7df55aaec,0x250d0d0d0d0d0d1515258dc8ec11395c),
     (0x404040426060606062692be6b2fbaec,0x60606060e0e0e161626ad47e6f17afc),
     (0x30303030f0f0f17172794c7e6f17afc,0x505050527070707072792be6b2fbaec),
     (0x8080808101010181828a7c7e6f17afc,0x8080808101010181828aac7a6d16af4)]
    (by decide +kernel) s lo hi

private theorem batch104 (s : Nat) (lo : 104 ≤ s) (hi : s < 112) : ready s := by
  exact checked 104
    [(0x29050505050505290909874b9eb557d4,0x9090909111111191929a7c7ec117afc),
     (0x60606062a0a0a0a0a2a96bd6ab0f97c,0x60606062a0a0a0a0a2a973d2a8faabc),
     (0x2b0303030303032b0b0b8ad7ddd4eabc,0x70707072b0b0b0b0b2b96bd6ab0f97c),
     (0x80808082c0c0c0c0c2c95bcea6fbabc,0x40404042c0c0c0c0c2caf3ba9d0fab4),
     (0x1d1d05052d050505052d9944ab50e974,0x90909092d0d0d0d0d2d95bcea6fbabc),
     (0x60606062e0e0e0e0e2eafbae970dabc,0x1e1e06062e060606062eb044ab50e974),
     (0xf0f03032f030303032fa8be6ab0a954,0x70707072f0f0f0f0f2fafbae970dabc),
     (0x10100202300202020230a5432ad0f97c,0x8080808301010101030aebae970aaac)]
    (by decide +kernel) s lo hi

private theorem batch112 (s : Nat) (lo : 112 ≤ s) (hi : s < 120) : ready s := by
  exact checked 112
    [(0x5050505090909311111a9575d54aaac,0x60606060a0a0a321212a9571d54aafd),
     (0xa0a0a0a321212121232aeba692efaac,0x60606060a0a0a321212a9571d54aafc),
     (0x13020202020202330303a5d7a1b60afc,0xb0b0b0b331313131333aeba692efaac),
     (0x80808080c0c0c341414a7d6dd74bafc,0x3030303340404040434a9432c0efaf4),
     (0x3503030303030335050576d5e152a774,0x90909090d0d0d351515a7d6dd74bafc),
     (0x4040404360606060636aac2652edafc,0xe0e0e0e3616161616368bb9e8eeeabc),
     (0xf0f0f0f3717171717378bb9e8eeaabc,0x5050505370707070737aac26c0edafc),
     (0x101010103818181818388bb9e8eefabc,0x101010103818181818388b39a8ceaaec)]
    (by decide +kernel) s lo hi

private theorem batch120 (s : Nat) (lo : 120 ≤ s) (hi : s < 128) : ready s := by
  exact checked 120
    [(0x3030303050505390909afd6a0b25aec,0x111111113919191919398bb9e8eefabc),
     (0x40404040606063a0a0aafd660b25aec,0x60606063a0a0a0a0a3aad41248efae4),
     (0x1b1b03033b030303030ba2bb6aafe774,0x50505050707073b0b0bafd660b60aec),
     (0x80808083c0c0c0c0c3ca5c0e46efadc,0x3c0404040404040c0c3c76551fceeaac),
     (0x3d1d1d051d1d053d050571509d552aac,0x90909093d0d0d0d0d3da5c0ec0efadc),
     (0x3e0606060606060e0e3e74d45f6ebaac,0x3e1e1e061e1e063e060671509d552afc),
     (0x3f0f0f030f0f033f030380d81db59afc,0x3f0707070707070f0f3f74d45f6ebaac),
     (0x8080802101002400202a83e9d554afc,0x4040404080808101040ac395f6ebaf4)]
    (by decide +kernel) s lo hi

private theorem batch128 (s : Nat) (lo : 128 ≤ s) (hi : s < 136) : ready s := by
  exact checked 128
    [(0x110505050505050909117f3b9cafa754,0x120606060606060a0a127f3b9c8fa755),
     (0x60606060a0a0a12124276b95f2e97fc,0x120606060606060a0a127f3b9c8fa754),
     (0x70707020b0b0213020277b8df6ebb04,0x70707070b0b0b13134376b95f2e97fc),
     (0x140808080808080c0c145fbbdc6fb75c,0xc0c0303140303030304713e9d5607fc),
     (0x151503034503030303057bb9dfb5a7f4,0x150909090909090d0d155fbbdc6fb75c),
     (0xe0e04041604040404066ebd5cb5f7ec,0x60606060e0e0e161646b037deee77f4),
     (0x30303030f0f0f17174774b7deee77d4,0xf0f05051705050505076ebd5cb607ec),
     (0x8080808101010181848a7b7deee77fc,0x8080808101010181848aeb79ece67d4)]
    (by decide +kernel) s lo hi

private theorem batch136 (s : Nat) (lo : 136 ≤ s) (hi : s < 144) : ready s := by
  exact checked 136
    [(0x2020202030303190505ae5817ceeaec,0x9090909111111191949a7b7deee77fc),
     (0x1a0606060606060a0a1a5ebb6babf77c,0x40404041a060606060ab02f9dd5c7fc),
     (0x1b1b03034b030303030b7ab95fb4e7f4,0x1b0707070707070b0b1b5ebb6c0bf77c),
     (0x40404041c080808080c7baedd75b7fc,0x40404040c0c0c1c1c4c7e5397eef7f4),
     (0x1d1d05054d050505051d79389f4be774,0x50505051d090909090d7baedd7607fc),
     (0x60606060e0e0e1e1e4e7cd2d7aed7dc,0x4e0606060606060e0e1e713eabebe774),
     (0xf0303030303030f0f1fb03f6beba754,0x70707070f0f0f1f1f4f7cd2d7aed7dc),
     (0x50020202020202101020763eabebf77c,0x80808081010102020507ad7974ea7dc)]
    (by decide +kernel) s lo hi

private theorem batch144 (s : Nat) (lo : 144 ≤ s) (hi : s < 152) : ready s := by
  exact checked 144
    [(0x50505055109090909117f375eb4a7d4,0x520a0a0a0a0a0a1212526e3d294df7d5),
     (0x6060606520a0a0a0a127eb75eb5f7cc,0x520a0a0a0a0a0a1212526e3d294df7d4),
     (0x13130303230303030353aeaf5dadf774,0x7070707530b0b0b0b137eb75eb5f7cc),
     (0x540c0c0c0c0c0c1414546dbce96df7dc,0x240404040404041414545e3b2bade774),
     (0x30303031515052505057bd6974eaaec,0x550d0d0d0d0d0d1515556dbcec0df7dc),
     (0x260606060606061616565cba6badf75c,0x260606060606060e0e165d3a9af5f7bc),
     (0x570303030303030f0f176ebe5af5f7bc,0x270707070707071717575cba6badf75c),
     (0x2020202080808101018752fdaf5f7bc,0x808080810101018185872b5abcdd7b4)]
    (by decide +kernel) s lo hi

private theorem batch152 (s : Nat) (lo : 152 ≤ s) (hi : s < 160) : ready s := by
  exact checked 152
    [(0x19190909290909090959aaad5cadd754,0x2a0a0a0a0a0a0a1a1a5a5a392aedc755),
     (0x2a0a0a0a0a0a0a1a1a5a5ab967edd7fc,0x2a0a0a0a0a0a0a1a1a5a5a392aedc754),
     (0x131303031b030303030b6ad81eabeabc,0x2b0b0b0b0b0b0b1b1b5b5ab967edd7fc),
     (0x2c0c0c0c0c0c0c1c1c5c59b8eaedb75c,0x40404040c0c0c1c1c5c7a2faacd57fc),
     (0x1d0505050505051d1d5dad3ca7cd57f4,0x2d0d0d0d0d0d0d1d1d5d59b8eaedb75c),
     (0x60606060e0e0e1e1e5e78aeeaed57ec,0x1e0606060606061e1e5eb03ca7cdf7f4),
     (0x5f0303030303031f1f5f6cba674df7d4,0x70707070f0f0f1f1f5f78aeeaed57ec),
     (0x600202020202022020606a3f27edf7fc,0x8080808101010202060aeaeeaade7d4)]
    (by decide +kernel) s lo hi

private theorem batch160 (s : Nat) (lo : 160 ≤ s) (hi : s < 168) : ready s := by
  exact checked 160
    [(0x110505050505050909115f54ababaaac,0x60606060a0a0a121222a957175547fd),
     (0x60606060a0a0a121222a8d7573555fc,0x60606060a0a0a121222a957175547fc),
     (0x232303036303030303239eb75fb3e7f4,0x70707070b0b0b131323a8d7573555fc),
     (0x80808080c0c0c141424a7d6d77537fc,0x640404040404042424646e3f27cbf7f4),
     (0x30303032525056505055ece9b4fa5f4,0x90909090d0d0d151525a7d6d77537fc),
     (0x660606060606062626666cbe676bd7dc,0x660606060606061616266d3e96f575f4),
     (0x27030303030303171727a8bf56f575d4,0x670707070707072727676cbe676bd7dc),
     (0x6808080808080818182867bbd6f575fc,0x80808081818182828687aadaacba7dc)]
    (by decide +kernel) s lo hi

private theorem batch168 (s : Nat) (lo : 168 ≤ s) (hi : s < 176) : ready s := by
  exact checked 168
    [(0x292909096909090909299ab55eb3a7d4,0x6909090909090919192967bbd6f575fc),
     (0x6a0a0a0a0a0a0a1a1a2a6abd55f4f7fc,0x6a0a0a0a0a0a0a2a2a6a6a3d274bf7d4),
     (0x30303032b2b0b6b0b0b5ecb99cee5f4,0x6b0b0b0b0b0b0b1b1b2b6abd55f4f7fc),
     (0x6c0c0c0c0c0c0c2c2c6c69bce76bf7dc,0xc0c0c0c1c1c1c2c2c6c772be9ebe7fc),
     (0x2d0505050505051d1d2da92e95d4e7f4,0x6d0d0d0d0d0d0d2d2d6d69bce76bf7dc),
     (0xe0e0e0e1e1e1e2e2e6e75ab69abb7ec,0x60606060e0e0e1e1e2e5d37d5d4e7f4),
     (0x30303030f0f0f1f1f2f7cb7d554a7d4,0xf0f0f0f1f1f1f2f2f6f75ab69abb7ec),
     (0x20202021010102020307e37d5f4f7fc,0x1010101020202030307075aaa94bb7d4)]
    (by decide +kernel) s lo hi

private theorem batch176 (s : Nat) (lo : 176 ≤ s) (hi : s < 184) : ready s := by
  exact checked 176
    [(0x90909093131117111115aca994ea5d4,0xa0a0a0a3232127212125a4a994ea5d5),
     (0x7212121212121232327264ba65eb977c,0xa0a0a0a3232127212125a4a994ea5d4),
     (0x131313032323033303036eab69afd574,0x7313131313131333337364ba65eb977c),
     (0xc0c0c0c34341474141459cad96eb5dc,0x40404041414143434747fb765eae77c),
     (0x35050505050505151535a53f9bb2e774,0xd0d0d0d35351575151559cad96eb5dc),
     (0x60606061616163636767eb765aab76c,0x7616161616161636367663b9e5cb7774),
     (0x7717171717171737377763b9e54b7754,0x70707071717173737777eb765aab76c),
     (0x7818181818181838387863b9e5eb777c,0x781818181818183838786339a54b6754)]
    (by decide +kernel) s lo hi

private theorem batch184 (s : Nat) (lo : 184 ≤ s) (hi : s < 192) : ready s := by
  exact checked 184
    [(0x191919092929093909096aa968af5554,0x7919191919191939397963b9e5eb777c),
     (0x1a1a1a0a2a2a0a3a0a0a6aa968af55fc,0xa0a0a0a1a1a1a3a3a7a7fb5e5eaa77c),
     (0x3b0b0b0b0b0b0b1b1b3b9f3f9af2e774,0x1b1b1b0b2b2b0b3b0b0b6aa968af55fc),
     (0xc0c0c0c1c1c1c3c3c7c7fb5e5eab77c,0xc0c0c0c1c1c1c3c3c7c7f35a5cbf774),
     (0x1d1d1d053d3d057d0505714a964ea5f4,0xd0d0d0d1d1d1d3d3d7d7fb5e5eab77c),
     (0xe0e0e0e1e1e1e3e3e7e7db5e56bd75c,0x1e1e1e063e3e067e0606714a964ea5f4),
     (0x1f1f1f033f3f037f03036acb552ed5d4,0xf0f0f0f1f1f1f3f3f7f7db5e56bd75c),
     (0x202020024040028002026b4a978ea5fc,0x101010102020204040807db5656ba75c)]
    (by decide +kernel) s lo hi

private theorem batch192 (s : Nat) (lo : 192 ≤ s) (hi : s < 200) : ready s := by
  exact checked 192
    [(0x411111111111112121419d3e9ab2a754,0x421212121212122222429d3e9a92a755),
     (0x421212121212122222429cbe5ab2974c,0x421212121212122222429d3e9a92a754),
     (0x2323020243020202020369cadd6bd5f4,0x431313131313132323439cbe5ab2974c),
     (0x441414141414142424449dbeda72b75c,0x24240303440303030304694a9d4bc5f4),
     (0x151515032525034503037bb5e4ee75d4,0x451515151515152525459dbeda72b75c),
     (0x262604044604040404066ac95cab95dc,0x461616161616162626469bbddaf2773c),
     (0x471717171717172727479bbddaf2773c,0x272705054705050505076ac95cab95dc),
     (0x481818181818182828489bbddaf2773c,0x481818181818182828489b3d9ad26734)]
    (by decide +kernel) s lo hi

private theorem batch200 (s : Nat) (lo : 200 ≤ s) (hi : s < 208) : ready s := by
  exact checked 200
    [(0x29290505490505050509674b9dcb55d4,0x491919191919192929499bbddaf2773c),
     (0xa0a0a0a1a1a1a2a2a4a5abfd9f2f77c,0x2a2a06064a060606060a674b9dcb45d4),
     (0x1b1b1b032b2b034b03037ab564ae5574,0xb0b0b0b1b1b1b2b2b4b5abfd9f2f77c),
     (0x2c2c08084c080808080c65cadd6b35dc,0xc0c0c0c1c1c1c2c2c4c573fd9f2f77c),
     (0x50505051d1d1d2d2d4d713f99d2e774,0x2d2d09094d090909090d65cadd6b35dc),
     (0xe0e0e0e1e1e1e2e2e4e55bf59b2d76c,0xe0e0e0e1e1e1e2e2e4e4fbf99d2e774),
     (0xf0f0f0f1f1f1f2f2f4f4fbe9952a754,0xf0f0f0f1f1f1f2f2f4f55bf59b2d76c),
     (0x101010102020203030504fbfd9f2f77c,0x1010101020202030305055be9952a754)]
    (by decide +kernel) s lo hi

private theorem batch208 (s : Nat) (lo : 208 ≤ s) (hi : s < 216) : ready s := by
  exact checked 208
    [(0x303030305050551090954aba3add554,0x111111112121213131514fbfd9f2f77c),
     (0x6060606520a0a0a0a1256c75baa957c,0x520a0a0a0a0a0a1212528e371551f6fc),
     (0x3333030353030303035366cb5db1f6fc,0x7070707530b0b0b0b1356c75baa957c),
     (0x540c0c0c0c0c0c1414548db6d571f6fc,0x54040404040404141454963fd3b1e6f4),
     (0x35350505550505050515654a9fc9d574,0x550d0d0d0d0d0d1515558db6d571f6fc),
     (0x5606060606060616165694bf53b1f6fc,0x6060606560e0e0e0e167f45daea7574),
     (0x3030303570f0f0f0f176ec5daea7554,0x5707070707070717175794bf53b1f6fc),
     (0x80808085810101010187fc5daea757c,0x581010101010101818588b3594d1d6ec)]
    (by decide +kernel) s lo hi

private theorem batch216 (s : Nat) (lo : 216 ≤ s) (hi : s < 224) : ready s := by
  exact checked 216
    [(0x3939090959090909095962c95cb1d6ec,0x90909095911111111197fc5daea757c),
     (0x3a3a0a0a5a0a0a0a0a5a62c95cb1d6ec,0x5a0a0a0a0a0a0a1a1a5a923fd2f1c6e4),
     (0x1b0303030303030b0b1b52ab5fc97574,0x3b3b0b0b5b0b0b0b0b5b62c95cb1d6ec),
     (0x5c0c0c0c0c0c0c1c1c5c91bfd2f1b6dc,0x40404040c0c0c1c1c5c563f92d156ac),
     (0x151505051d050505055d6928955156ac,0x5d0d0d0d0d0d0d1d1d5d91bfd2f1b6dc),
     (0x60606060e0e0e1e1e5e54bed2f156ac,0x161606061e060606065e69289551f6fc),
     (0x1f1f03035f030303035f4ac65b31f6fc,0x70707070f0f0f1f1f5f54bed2f156ac),
     (0x202002026002020202604b451a91f6fc,0x808080810101020206052bed2b1e6f4)]
    (by decide +kernel) s lo hi

private theorem batch224 (s : Nat) (lo : 224 ≤ s) (hi : s < 232) : ready s := by
  exact checked 224
    [(0x210909090909091111214ea95f495554,0x220a0a0a0a0a0a1212224e291f494555),
     (0x220a0a0a0a0a0a1212224ea95f2957fc,0x220a0a0a0a0a0a1212224e291f494554),
     (0x131302022302020202637da4d571d6ec,0x230b0b0b0b0b0b1313234ea95f2957fc),
     (0x240c0c0c0c0c0c1414244da8df69355c,0x24030303030303640404492aa38dc7fc),
     (0x250303030303036505054bbf634da7f4,0x250d0d0d0d0d0d1515254da8df69355c),
     (0x260404040404046606064aa9632d97ec,0x60606060e0e0e1616266d27dee977f4),
     (0x30303030f0f0f17172754a7dee977d4,0x270505050505056707074aa9632d97ec),
     (0x808080810101018182867a7dee977fc,0x80808081010101818286aa79ec967d4)]
    (by decide +kernel) s lo hi

private theorem batch232 (s : Nat) (lo : 232 ≤ s) (hi : s < 240) : ready s := by
  exact checked 232
    [(0x19190505290505050569772395d156ac,0x909090911111119192967a7dee977fc),
     (0x6a0a0a0a0a0a0a1a1a2a8ab55de8f57c,0x2a0606060606066a0a0a472ba28d47fc),
     (0x2b0303030303036b0b0b4abf61cce7f4,0x6b0b0b0b0b0b0b1b1b2b8ab55de8f57c),
     (0x2c0808080808086c0c0c45aae26d37fc,0x6c0c0c0c0c0c0c1c1c2c87339de8f7f4),
     (0x2d0505050505051d1d2d493e9dc8e574,0x2d0909090909096d0d0d45aae26d37fc),
     (0x6e0e0e0e0e0e0e1e1e2e85b2dda8d7dc,0x2e0606060606061e1e2e493e9dc8e574),
     (0xf0303030303031f1f2f68bf5d48a554,0x6f0f0f0f0f0f0f1f1f2f85b2dda8d7dc),
     (0x30020202020202202030463e9de8f57c,0x7010101010101020203085b2dd48a7dc)]
    (by decide +kernel) s lo hi

private theorem batch240 (s : Nat) (lo : 240 ≤ s) (hi : s < 248) : ready s := by
  exact checked 240
    [(0x50505050909097111117f3d614ca7d4,0x60606060a0a0a7212127f3d214ca7d5),
     (0x60606060a0a0a7212127ebd612c97cc,0x60606060a0a0a7212127f3d214ca7d4),
     (0x20202022323033303037dbb51aad774,0x70707070b0b0b7313137ebd612c97cc),
     (0x80808080c0c0c7414147fbce16cb7dc,0x30303032424043404047d3b118ac774),
     (0x1503030303030325253563bddd48a554,0x90909090d0d0d7515157fbce16cb7dc),
     (0x40404042626063606067aba512a975c,0x60606060e0e0e7616165525e0ec77bc),
     (0x30303030f0f0f7717177ca5e0ec77bc,0x50505052727073707077aba512a975c),
     (0x20202021010107818187525e0ec77bc,0x808080810101078181852a5a0cc67b4)]
    (by decide +kernel) s lo hi

private theorem batch248 (s : Nat) (lo : 248 ≤ s) (hi : s < 256) : ready s := by
  exact checked 248
    [(0x50505052929093909097f3950aa5754,0x60606062a2a0a3a0a0a7f39108a4755),
     (0x60606062a2a0a3a0a0a7eb950aa57fc,0x60606062a2a0a3a0a0a7f39108a4754),
     (0x20202021313137b1b1b75a560ac57ac,0x70707072b2b0b3b0b0b7eb950aa57fc),
     (0x80808082c2c0c3c0c0c7db8d06a375c,0x141414047c1c041c04044a41188f47fc),
     (0x151515057d1d051d05054940984f27f4,0x90909092d2d0d3d0d0d7db8d06a375c),
     (0x161616067e1e061e060648c0582f17ec,0x161616067e1e061e06064940984f27f4),
     (0x2f2f0f033f0f030f030370a0542e97d4,0x171717077f1f071f070748c0582f17ec),
     (0x8020080220080208020280301e0fc7fc,0x303010044010041004047020140e87d4)]
    (by decide +kernel) s lo hi

private theorem batch256 (s : Nat) (lo : 256 ≤ s) (hi : s < 264) : ready s := by
  exact checked 256
    [(0x21090909090909111121c168b6b8ad52411111111111112121417d2e92aea550,0x220a0a0a0a0a0a121222c168b698ad53421212121212122222427d2e928ea551),
     (0x220a0a0a0a0a0a121222c0e876b89d4a421212121212122222427cae52ae9548,0x220a0a0a0a0a0a121222c168b698ad52421212121212122222427d2e928ea550),
     (0x230b0b0b0b0b0b131323c168b658ad52431313131313132323437daed26eb558,0x230b0b0b0b0b0b131323c06836988d42431313131313132323437cae52ae9548),
     (0x240c0c0c0c0c0c141424c0e876389d4a441414141414142424447daed26eb558,0x240c0c0c0c0c0c141424c168b658ad52441414141414142424447d2e924ea550),
     (0x250d0d0d0d0d0d151525bf6736984d22451515151515152525457badd2ee7538,0x250d0d0d0d0d0d151525c06836188d42451515151515152525457daed26eb558),
     (0x260e0e0e0e0e0e161626bee776b85d2a461616161616162626467aad52ae5528,0x260e0e0e0e0e0e161626bfe6f6783d1a461616161616162626467badd2ee7538),
     (0x270f0f0f0f0f0f171727bfe6b6582d12471717171717172727477badd2ee7538,0x270f0f0f0f0f0f171727bee736984d22471717171717172727477aad52ae5528),
     (0x28101010101010181828bee676381d0a481818181818182828487badd2ee7538,0x28101010101010181828bf66b6582d12481818181818182828487b2d92ce6530)]
    (by decide +kernel) s lo hi

private theorem batch264 (s : Nat) (lo : 264 ≤ s) (hi : s < 272) : ready s := by
  exact checked 264
    [(0x29020202020202191929c46a37389d4a0202020219191929294957af91cee570,0x29111111111111191929be6636180d02491919191919192929497badd2ee7538),
     (0x2a0606060606061a1a2ac4ea76f87d3a060606061a1a1a2a2a4a56afd1eef578,0x2a0303030303031a1a2ac5eaf7188d42030303031a1a1a2a2a4a55af91cee570),
     (0x2b1313131313131b1b2bbe663617ecb24b1b1b1b1b1b1b2b2b4b7aad52ae5528,0x2b0707070707071b1b2bc46a36d86d32070707071b1b1b2b2b4b56afd1eef578),
     (0x2c0404040404041c1c2cbee577389d4a040404041c1c1c2c2c4c4faed16eb558,0x2c0404040404041c1c2cbf65b6b85d2a040404041c1c1c2c2c4c522fd1eef578),
     (0x2d0505050505051d1d2dc0e876b85d2a050505051d1d1d2d2d4d512f91cee570,0x2d0505050505051d1d2dbe6537188d42050505051d1d1d2d2d4d4faed16eb558),
     (0x2e0606060606061e1e2ebde4f6b85d2a060606061e1e1e2e2e4e50af51aed568,0x2e0606060606061e1e2ec06836984d22060606061e1e1e2e2e4e512f91cee570),
     (0x2f0303030303031f1f2fc46a36f87d3a030303031f1f1f2f2f4f54ae914ea550,0x2f0707070707071f1f2fbd64b6984d22070707071f1f1f2f2f4f50af51aed568),
     (0x404040206060208020277371d0ea6fc,0x30080808080808202030bde4f6d86d32080808082020203030504eae914ea550)]
    (by decide +kernel) s lo hi

private theorem batch272 (s : Nat) (lo : 272 ≤ s) (hi : s < 280) : ready s := by
  exact checked 272
    [(0x502020202020203030577badd2ee754,0x60303030303030404065fbadd0ee755),
     (0x2020202320404040432d05df2f79c8a520404040404043232526ba5cfadd4e8,0x60303030303030404065fbadd0ee754),
     (0x23230303330303030333d8603417fc725303030303030333335376ab4fedf4f8,0x202020208030303030473af9d4dc6ed),
     (0x8020202020202040408763a1aebf75c,0x202020208030303030473af9d4dc6ec),
     (0x50202020202020303056db71ceda6ec,0x202020203030304040674b6dccda73d),
     (0xa0202020202020404065f3a9cad96ec,0x202020203030304040674b6dccda73c),
     (0x20202020707030b0303733557ae973c,0x80804040c04040404086a2f1d0d5735),
     (0x40404020606020802025f391b0dc73c,0x80804040c04040404086a2f1d0d5734)]
    (by decide +kernel) s lo hi

private theorem batch280 (s : Nat) (lo : 280 ≤ s) (hi : s < 288) : ready s := by
  exact checked 280
    [(0x50202020202020303055fb51aebe6ac,0x303030304040406060a69b597cd46bd),
     (0x2a2a0a0a3a0a0a0a0a3ad8e074377c4a5a0a0a0a0a0a0a3a3a5a72a94fadd4e8,0x303030304040406060a69b597cd46bc),
     (0x70702020b02020202035db4dace56bc,0x20202020803030303045eae9a4e46b5),
     (0x202020204040408080c5f37d76d36bc,0x20202020803030303045eae9a4e46b4),
     (0x502020202020203030571afd7ae25f4,0x20202020303030404066aafd78e25f5),
     (0xa0a02020e02020202065d349ace16bc,0x20202020303030404066aafd78e25f4),
     (0x70707030b0b030f03036eae5a2d55d4,0xc0c04041004040404085c341a8dd6ad),
     (0x10100202400202020240d35d31971c0a600202020202024040606a250fedf4f8,0xc0c04041004040404085c341a8dd6ac)]
    (by decide +kernel) s lo hi

private theorem batch288 (s : Nat) (lo : 288 ≤ s) (hi : s < 296) : ready s := by
  exact checked 288
    [(0x90303030303030505096fb5da4dd6ac,0xa04040404040406060a6f359a4dc6a5),
     (0xa04040404040406060a3fb5da2dd6ac,0xa04040404040406060a6f359a4dc6a4),
     (0x70702020b020202020367b6da6bd5f4,0xb05050505050507070b3fb5da2dd6ac),
     (0x202020204040408080c6a2dd9edb69c,0x80803030c030303030467369a4bc5f4),
     (0x15030303030303450505d267add81cea030303034545056505055e9e9b49a5f0,0xe04040404040406060e3f359747f6bd),
     (0x20202020e0404040406691f5aab95dc,0xe04040404040406060e3f359747f6bc),
     (0xb0b03030f030303030f66b65a27f6bc,0x30303030f0505050507679f5aab95dc),
     (0x80202020202020808105c2e95e7f6bc,0x100404040404040808106c3416a7e6b4)]
    (by decide +kernel) s lo hi

private theorem batch296 (s : Nat) (lo : 296 ≤ s) (hi : s < 304) : ready s := by
  exact checked 296
    [(0x90303030303030505095bae59cb55d4,0xa04040404040406060a5b2e19cb45d5),
     (0x202020204040406060a6b2dd9ab567c,0xa04040404040406060a5b2e19cb45d4),
     (0x20202020b0b031303035dab4fad5574,0x303030305050507070b69add9ab567c),
     (0x202020204040408080c671fd96b35dc,0xc0c040414040404040c561f1a8ae67c),
     (0x30303030d0d0515050566aa8f4d2674,0x40404040e0e06160606662a8f4d2675),
     (0xe0e060616060606060e549e5a2ab66c,0x40404040e0e06160606662a8f4d2674),
     (0x70707030b0b030f03033eb2562b9654,0xf0f070717070707070f549e5a2ab66c),
     (0x180808020808021002023c34154cc67c,0x10040404040404080810582e0faab654)]
    (by decide +kernel) s lo hi

private theorem batch304 (s : Nat) (lo : 304 ≤ s) (hi : s < 312) : ready s := by
  exact checked 304
    [(0x90303030303030505093faa55c7d554,0x40404040606060a0a12542b8f8aa3fd),
     (0x40404040606060a0a1253ab4faa957c,0x40404040606060a0a12542b8f8aa3fc),
     (0xb0b02021302020202033daacfccd3fc,0x50505050707070b0b1353ab4faa957c),
     (0x20202020404040c0c145731cf6ab3fc,0x20202020c0303030304569e954cc57c),
     (0xd0d03031503030303053ba9d5aca574,0x40404040606060e0e1656328eea7575),
     (0x20202020e04040404063f1d54ac956c,0x40404040606060e0e1656328eea7574),
     (0x170303030303030f0f17549f4eea7554,0x30303030f05050505073d9d54ac956c),
     (0x2020202080808101018562fceea757c,0x40404040808081010183e314eca6554)]
    (by decide +kernel) s lo hi

private theorem batch312 (s : Nat) (lo : 312 ≤ s) (hi : s < 320) : ready s := by
  exact checked 312
    [(0x9030303030303050509639fcf4c53ec,0xa04040404040406060a631f8f4c457d),
     (0x202020204040406060a571fcf2c53ec,0xa04040404040406060a631f8f4c457c),
     (0x131303031b030303030b3aa955abe574,0x303030305050507070b559fcf2c53ec),
     (0xc02020202020204040c621f14ec357c,0x141404041c040404040c3a29158be574),
     (0xd0d0d051515051d05055d1c944aa3ac,0xe0e0e061616061e06065d1c944aa3fd),
     (0x161606061e060606060e38a8552bb55c,0xe0e0e061616061e06065d1c944aa3fc),
     (0x20202020707030f03033f29582ad3fc,0x171707071f070707070f38a8552bb55c),
     (0x20080802080802100202502a174aa3fc,0x10040404040404080810602bd4abb55c)]
    (by decide +kernel) s lo hi

private theorem batch320 (s : Nat) (lo : 320 ≤ s) (hi : s < 328) : ready s := by
  exact checked 320
    [(0x110505050505050909115f2b94aba554,0x120606060606060a0a125f2b948ba555),
     (0x120606060606060a0a125eab54ab954c,0x120606060606060a0a125f2b948ba554),
     (0x70707020b0b0213020257a8d76ab3ec,0x130707070707070b0b135eab54ab954c),
     (0x40404040808080c0c143babd46bb55c,0xc0c0303140303030304512e9547c3ec),
     (0xd0d03031503030303054fadd4e7a3ec,0x50505050909090d0d153babd46bb55c),
     (0xe0e04041604040404064ead54a793ec,0x40404040606060e0e16531e93eb753c),
     (0x170303030303030f0f175caa53eb753c,0xf0f05051705050505074ead54a793ec),
     (0x20202020808081010183e1bd3eb753c,0x4040404080808101018579d53cb6534)]
    (by decide +kernel) s lo hi

private theorem batch328 (s : Nat) (lo : 328 ≤ s) (hi : s < 336) : ready s := by
  exact checked 328
    [(0x5020202020202030305579d0eeae3ac,0x303030304040406060a399d95c743bd),
     (0x202020204040406060a5317d5a7557c,0x303030304040406060a399d95c743bc),
     (0x131303031b030303030b4ead54a6e3bc,0x303030305050507070b5197d5a7557c),
     (0x202020204040408080c5727d56733bc,0x141404041c040404040c4e2d1486e57c),
     (0xd0d0d051515051d05053526964a2574,0x161606061e060606060e4d2c9445f575),
     (0x161606061e060606060e4cac5426b56c,0x161606061e060606060e4d2c9445f574),
     (0xb0b03030f030303030f549c4ea5f554,0x171707071f070707070f4cac5426b56c),
     (0x8080202100202020210501a9585f57c,0x10040404040404080810381d13a6b554)]
    (by decide +kernel) s lo hi

private theorem batch336 (s : Nat) (lo : 336 ≤ s) (hi : s < 344) : ready s := by
  exact checked 336
    [(0x11050505050505090911371c93a6a3ac,0x120606060606060a0a12371c9386a4fd),
     (0x120606060606060a0a12369c53a693ac,0x120606060606060a0a12371c9386a4fc),
     (0x1302020202020213030335a78baad4fc,0x130707070707070b0b13369c53a693ac),
     (0x40404040808080c0c14539bd366b4fc,0x303030314040404041439171585d4f4),
     (0x15030303030303150505339dcb4aa2ec,0x50505050909090d0d15539bd366b4fc),
     (0x40404041606060606163a965525d4fc,0x160606060606060e0e162d2a92e673bc),
     (0x170303030303030f0f1734a752e673bc,0x50505051707070707173a965525d4fc),
     (0x180202020202021010182e2792e673bc,0x180808080808081010182aa952c664ec)]
    (by decide +kernel) s lo hi

private theorem batch344 (s : Nat) (lo : 344 ≤ s) (hi : s < 352) : ready s := by
  exact checked 344
    [(0x30303030505051909094fa68aaa54ec,0x60606061a0a0a0a0a1a4d15148574e5),
     (0x40404040606061a0a0a4fa64aaa54ec,0x60606061a0a0a0a0a1a4d15148574e4),
     (0x20202021313031b03034da54ca752bc,0x50505050707071b0b0b4fa64aaa54ec),
     (0x80808081c0c0c0c0c1c3594d46574dc,0x141404041c040404041c4a190e8564ac),
     (0x30303031515051d05054fa48c4724ac,0x90909091d0d0d0d0d1d3594d46574dc),
     (0x161606061e060606061e48984e2574ac,0x40404041616061e06064f248c4724fc),
     (0x1f0f0f030f0f031f030328a84aa994fc,0x171707071f070707071f48984e2574ac),
     (0x20080802080802200202301c0ac944fc,0x200404040404040808202a260ba554f4)]
    (by decide +kernel) s lo hi

private theorem batch352 (s : Nat) (lo : 352 ≤ s) (hi : s < 360) : ready s := by
  exact checked 352
    [(0x90303030303030505092f95ca45d2ac,0x40404040606060a0a222b148b8542fd),
     (0x202020204040406060a4f15ca25d2ac,0x40404040606060a0a222b148b8542fc),
     (0xb0b02022302020202032d94cbc9d2fc,0x303030305050507070b4d95ca25d2ac),
     (0x40404040808080c0c244b93cb6532fc,0x80803030c030303030427168a49c2f4),
     (0x15150303250303030305d255f3d61cee,0x50505050909090d0d254b93cb6532fc),
     (0x2602020202020204040629178aa992fc,0x20202020303030404062ea3cac9a2bc),
     (0xb0b0b030f0f0327030326964a25d2bc,0x270303030303030505072796caa992fc),
     (0x60602020802020202082a260bc8f2bc,0x28040404040404080828281712a562ec)]
    (by decide +kernel) s lo hi

private theorem batch360 (s : Nat) (lo : 360 ≤ s) (hi : s < 368) : ready s := by
  exact checked 360
    [(0x30303032905050505092f938b4952ec,0x40404042a060606060a2f138b4942e5),
     (0x2a0606060606060a0a2a269652a4f2ec,0x40404042a060606060a2f138b4942e4),
     (0xb0202020202020b03034996d1a55474,0x2b0707070707070b0b2b269652a4f2ec),
     (0x2c02020202020208080c2717096932dc,0xc0404040404040c0c2c461511c4f2ac),
     (0x30303030d050505052d2fa28a44e2ac,0xe0606060606060e0e2e45148fe4e2fd),
     (0xe0606060606060e0e2e44945164d2ac,0xe0606060606060e0e2e45148fe4e2fc),
     (0xf0303030303030f0f2f48964fe4a2fc,0xf0707070707070f0f2f44945164d2ac),
     (0x3002020202020210103026150fe4f2fc,0x1004040404040410103048161164a2f4)]
    (by decide +kernel) s lo hi

private theorem batch368 (s : Nat) (lo : 368 ≤ s) (hi : s < 376) : ready s := by
  exact checked 368
    [(0x502020202020203030547a2d128e454,0x20202020303030404062ea2d108e455),
     (0x20202020404040606122f21d1a892fc,0x20202020303030404062ea2d108e454),
     (0x13131303232303330303b86829b5dcfe,0x30303030505050707132da1d1a892fc),
     (0x20202021414043404042f1dc8e5745c,0x141404043404040404143e130b87d2ec),
     (0x151505053505050505153d128b47d2ec,0x161606063606060606163d128b4872fd),
     (0x161606063606060606163c924b27d2ec,0x161606063606060606163d128b4872fc),
     (0x370703030703030303172295512872fc,0x171707073707070707173c924b27d2ec),
     (0x180202020202020808183e1709e872fc,0x181808083808080808183a914aa862f4)]
    (by decide +kernel) s lo hi

private theorem batch376 (s : Nat) (lo : 376 ≤ s) (hi : s < 384) : ready s := by
  exact checked 376
    [(0x390303030303031919392395cea452ac,0x1a1a0a0a3a0a0a0a0a1a3a110a8772bd),
     (0x1a0202020202021a1a3a43178ea452ac,0x1a1a0a0a3a0a0a0a0a1a3a110a8772bc),
     (0x1b0303030303030b0b1b4297c9c772bc,0x1b0303030303031b1b3b4196cea452ac),
     (0x1c1c0c0c3c0c0c0c0c1c3990ca6772bc,0x1c0404040404040c0c1c421789c762b4),
     (0x1d0202020202020d0d1d4196c94822d4,0x1d1d0d0d3d0d0d0d0d1d3990ca6772bc),
     (0x1e0606060606060e0e1e4097c96772bc,0x1e0202020202020e0e1e3a95494822d4),
     (0x1f1f0f0f3f0f0f0f0f1f38904a2752ac,0x1f0707070707070f0f1f4097c96772bc),
     (0x200808080808081010204017894762b4,0x200808080808081010203e97496752ac)]
    (by decide +kernel) s lo hi

private theorem batch384 (s : Nat) (lo : 384 ≤ s) (hi : s < 392) : ready s := by
  exact checked 384
    [(0x210909090909091111213e97494752ac,0x220a0a0a0a0a0a1212223e17094742a5),
     (0x220a0a0a0a0a0a1212223e97492752ac,0x220a0a0a0a0a0a1212223e17094742a4),
     (0x230b0b0b0b0b0b1313233d96c967329c,0x230b0b0b0b0b0b1313233e97492752ac),
     (0x240c0c0c0c0c0c1414243d96c967329c,0x240c0c0c0c0c0c1414243d1689472294),
     (0xd0d0d03151503250303afd1ec957c0e,0x250d0d0d0d0d0d1515253d96c967329c),
     (0x20202020e0e0e161626291748a752ac,0x40404040e0e0e1616262b17c8e772bc),
     (0x30303030f0f0f1717272897c8e772bc,0x30303030f0f0f171727279748a752ac),
     (0x20202021010101818282a17c8e772bc,0x4040404101010181828281788c762b4)]
    (by decide +kernel) s lo hi

private theorem batch392 (s : Nat) (lo : 392 ≤ s) (hi : s < 400) : ready s := by
  exact checked 392
    [(0x290202020202021919293793c7c6e274,0x2a0303030303031a1a2a3592c7c6e275),
     (0x2a0606060606061a1a2a369347e6f27c,0x2a0303030303031a1a2a3592c7c6e274),
     (0x20202021313131b1b2b259748a752fc,0x2b0707070707071b1b2b369347e6f27c),
     (0x20202020404041c1c2c2717c766b25c,0x2c0404040404041c1c2c3a1787e6f27c),
     (0x2d0505050505051d1d2d391487c6e274,0x2e0606060606061e1e2e391487c6e275),
     (0x2e0606060606061e1e2e3897c7a6d26c,0x2e0606060606061e1e2e391487c6e274),
     (0x2f0303030303031f1f2f34924746a254,0x2f0707070707071f1f2f3897c7a6d26c),
     (0x30020202020202202030361307e6f27c,0x404040408080820203024174746a254)]
    (by decide +kernel) s lo hi

private theorem batch400 (s : Nat) (lo : 400 ≤ s) (hi : s < 408) : ready s := by
  exact checked 400
    [(0x9030303030303050509afe1b035dc2e,0x202020203030304040a2696cbc5c2fd),
     (0x222202023202020202041f1b89c572ec,0x202020203030304040a2696cbc5c2fc),
     (0x20202022323033303032f0f4da4d2fc,0x232303033303030303051d9ac96572ec),
     (0x2424040434040404040c1b99c8e5b2fc,0x30303032424043404042d0f0d84c2f4),
     (0x20202020303032525352595c746a254,0x2525050535050505050d1b99c8e5b2fc),
     (0x40404042626063606062a8e4d2492fc,0x40404042626063606062b0e8d44a2bc),
     (0x370707030707030f030332914b25d2bc,0x50505052727073707072a8e4d2492fc),
     (0x3808020208020202020834120bc3f2bc,0x282808083808080808101a9948a562ec)]
    (by decide +kernel) s lo hi

private theorem batch408 (s : Nat) (lo : 408 ≤ s) (hi : s < 416) : ready s := by
  exact checked 408
    [(0x50505052929093909092d0d4ca452ec,0x60606062a2a0a3a0a0a2d0d0c8442e5),
     (0x60606062a2a0a3a0a0a2c8d4ca452ec,0x60606062a2a0a3a0a0a2d0d0c8442e4),
     (0xb0202020202020b03032196c7a551f4,0x70707072b2b0b3b0b0b2c8d4ca452ec),
     (0x20202022c2c0c3c0c0c2e0ccc6432dc,0x30303030c040404040c2d0f0a83e2ac),
     (0x20202020303030d05052a17c74522ac,0x30303030404040e06062997874522fd),
     (0x40404040e060606060e2e8e4a23b2ac,0x30303030404040e06062997874522fc),
     (0x2f2f0f033f0f030f03031898482592fc,0x50505050f070707070f2e8e4a23b2ac),
     (0x100808020808021002021c14074542fc,0x4010040410040404041030100b03b2f4)]
    (by decide +kernel) s lo hi

private theorem batch416 (s : Nat) (lo : 416 ≤ s) (hi : s < 424) : ready s := by
  exact checked 416
    [(0x50202020202020303051f8ec723e1d4,0x6030303030303040406178ec703e1d5),
     (0x20202020404040606122f0dc7a391fc,0x6030303030303040406178ec703e1d4),
     (0x23020202020202230303c55cb415dcfe,0x30303030505050707132d8dc7a391fc),
     (0x140202020202020404081c0f8ae2f1dc,0x20202020803030303041e8b8745c1fc),
     (0x20202021503030303051f8dc7a5a1f4,0x160404040404040606161b0f0b4371f5),
     (0xa020202020202040406170e86a591ec,0x160404040404040606161b0f0b4371f4),
     (0x70703030b03030303172a8b472371d4,0xc040404040404080818160e0aa361d5),
     (0x80202020202020808182c0f09e371fc,0xc040404040404080818160e0aa361d4)]
    (by decide +kernel) s lo hi

private theorem batch424 (s : Nat) (lo : 424 ≤ s) (hi : s < 432) : ready s := by
  exact checked 424
    [(0x502020202020203030517950ae2e2ac,0x303030304040406060a299585c541fd),
     (0x1a02020202020206060a1b0f85a5517c,0x303030304040406060a299585c541fc),
     (0xb0b03031b030303030b268d47a4e1f4,0x1b03030303030307070b198ec5a5517c),
     (0x202020204040408080c170dc56531fc,0x1c0404040404040c0c1c1a0f09c2f1f4),
     (0x30303030d0d051d050516928643a174,0x40404040e0e061e060616128643a175),
     (0x1e0606060606060e0e1e188e4962d1dc,0x40404040e0e061e060616128643a174),
     (0x70707030b0b030f03031a8a4a23d154,0x1f0707070707070f0f1f188e4962d1dc),
     (0x80808021010022002021c128583a17c,0x40404040808081010201f8d4962a1dc)]
    (by decide +kernel) s lo hi

private theorem batch432 (s : Nat) (lo : 432 ≤ s) (hi : s < 440) : ready s := by
  exact checked 432
    [(0x11050505050505090911270f86a4a1d4,0x120606060606060a0a12270f8684a1d5),
     (0x120606060606060a0a12268f46a491cc,0x120606060606060a0a12270f8684a1d4),
     (0xb0b02021302020202031992c762d174,0x130707070707070b0b13268f46a491cc),
     (0x40404040808080c0c14138fc664b1dc,0xc0c030314030303030419128742c174),
     (0x3030303252505350505abcab0361cee,0x50505050909090d0d15138fc664b1dc),
     (0x20202021604040404061f9146a2915c,0x16040404040404060616230d854471bc),
     (0xf0f03031703030303171892472471bc,0x30303031705050505071f9146a2915c),
     (0x60602020802020202181a0a054471bc,0x18040404040404080818240fc4a461b4)]
    (by decide +kernel) s lo hi

private theorem batch440 (s : Nat) (lo : 440 ≤ s) (hi : s < 448) : ready s := by
  exact checked 440
    [(0x9030303030303050509138a47c25154,0xa04040404040406060a130a07c24155),
     (0x202020204040406060a1b09c7a251fc,0xa04040404040406060a130a07c24154),
     (0x70702020b020202021b1d88c56451ac,0x303030305050507070b1989c7a251fc),
     (0xc02020202020208080c120f8762315c,0xc0303030303031c0404110a888341fc),
     (0x20202020303031d05051f8f484321f4,0x30303030404041e06061f8f084321f5),
     (0x20202020404041e06061509482311ec,0x30303030404041e06061f8f084321f4),
     (0x20202020b0b030f03031f8e442291d4,0x30303030c0c041004041f0e040281d5),
     (0x606060220080208020212100603c1fc,0x30303030c0c041004041f0e040281d4)]
    (by decide +kernel) s lo hi

private theorem batch448 (s : Nat) (lo : 448 ≤ s) (hi : s < 456) : ready s := by
  exact checked 448
    [(0x11050505050505090911c0e473585cae,0x120606060606060a0a12c06433584ca7),
     (0x60606060a0a0a121242c8e670b95bfe,0x120606060606060a0a12c06433584ca6),
     (0x70707020b0b02130202c766b0592b06,0x70707070b0b0b131343c86630994bf6),
     (0x40404040808080c0c14afe373381c8e,0xc0c0303140303030304cd60b2560bee),
     (0x15150303450303030305c2652fd5abee,0x50505050909090d0d15afe333180c86),
     (0xe0e0404160404040406cee172b5fbee,0x60606060e0e0e161646b066f0793be6),
     (0x30303030f0f0f171747c866b0592bfe,0xf0f0505170505050507ce6132960be6),
     (0x8080808101010181848a7e670391bce,0x8080808101010181848aee6b0592bf6)]
    (by decide +kernel) s lo hi

private theorem batch456 (s : Nat) (lo : 456 ≤ s) (hi : s < 464) : ready s := by
  exact checked 456
    [(0x5020202020202030305c4572c189aee,0x9090909111111191949a7e630190bc6),
     (0x202020204040406060abc57f135dc3e,0x303030304040406060aadd83115cbbe),
     (0x1b1b03034b030303030bc0642f14ebbe,0x303030305050507070bbd57f1160c36),
     (0x4c04040404040408080ccadf7135bbae,0x4c0404040404040c0c4cc85e29d85bb6),
     (0x151515051d1d054d0505cce072379c2e,0x4d05050505050509090dca5f31160ba6),
     (0x4e0606060606060e0e4ec8de69785bbe,0x1e1e06064e060606060ec0642f15fc26),
     (0xb0b03030f030303030fc4582e95fc3e,0x4f0707070707070f0f4fc85e29784bb6),
     (0x404040206060208020217070502a0fc,0x50080808080808101050c9deebd86bae)]
    (by decide +kernel) s lo hi

private theorem batch464 (s : Nat) (lo : 464 ≤ s) (hi : s < 472) : ready s := by
  exact checked 464
    [(0x5020202020202030305178ac522e154,0x20202020303030404060e8ac502e155),
     (0x6060606520a0a0a0a12b8e46f35fbae,0x20202020303030404060e8ac502e154),
     (0x2020202130303030353b9577018ebfe,0x7070707530b0b0b0b13b8642f15fba6),
     (0x6060202080202020204130b0501715c,0x14040404040404141454ae602bb8ebf6),
     (0x50202020202020303050d8704e1a0ec,0x20202020303030404061486c4c1a13d),
     (0x60202020202020404060b0a84a190ec,0x20202020303030404061486c4c1a13c),
     (0x570303030303030f0f17c65c3255fb96,0x30303030804040404080d0505015135),
     (0x58020202020202101018c55fb235fb8e,0x30303030804040404080d0505015134)]
    (by decide +kernel) s lo hi

private theorem batch472 (s : Nat) (lo : 472 ≤ s) (hi : s < 480) : ready s := by
  exact checked 472
    [(0x5050505190909090959b4d57058abee,0x202020203030304040a1284c2c140bd),
     (0x1a0a0a0a0a0a0a1a1a5aaae067f89b3e,0x202020203030304040a1284c2c140bc),
     (0x20202021313031b0303bd642c170abe,0x1b0b0b0b0b0b0b1b1b5baae027f88b36),
     (0x402020202020204040c110503e130bc,0x1c0404040404041c1c5cb05c2ad8fb2e),
     (0x1d0505050505051d1d5dad5c67d8eb2e,0x1d0d0d0d0d0d0d1d1d5da9e02af88bc6),
     (0x60602020e02020202060f0482c210bc,0x1e0606060606061e1e5eb05c27d83b26),
     (0x5f0303030303031f1f5fc45e27582b3e,0x80804041004040404080e040281d0ad),
     (0x60020202020202202060c65927f81b0e,0x80804041004040404080e040281d0ac)]
    (by decide +kernel) s lo hi

private theorem batch480 (s : Nat) (lo : 480 ≤ s) (hi : s < 488) : ready s := by
  exact checked 480
    [(0x90303030303030505090f85c241d0ac,0xa04040404040406060a0f058241c0a5),
     (0x202020204040406060ab055ea35daae,0xa04040404040406060a0f058241c0a4),
     (0x232303036303030303239ee02c13eafe,0x303030305050507070bb155ea35daae),
     (0xc02020202020208080c0e0501e1b09c,0x242404046404040404249e602c13eaf6),
     (0x2020202030303252565b055e7581b0e,0xa0a02020e02020202040686422160bd),
     (0x262606066606060606269ce06c33bafe,0xa0a02020e02020202040686422160bc),
     (0x20202020b0b030f03030b03432110bc,0x272707076707070707279ce02c13bafe),
     (0x2020202282808680808af4bf1369abe,0x282808086808080808289ae0ec756aee)]
    (by decide +kernel) s lo hi

private theorem batch488 (s : Nat) (lo : 488 ≤ s) (hi : s < 496) : ready s := by
  exact checked 488
    [(0x292909096909090909299ae0ac53aaee,0x2a2a0a0a6a0a0a0a0a2a9a60ac53aae7),
     (0x2a2a0a0a6a0a0a0a0a2a9ae06c34faee,0x2a2a0a0a6a0a0a0a0a2a9a60ac53aae6),
     (0xb0303030303032b2b6bb45565d87b3e,0x2b2b0b0b6b0b0b0b0b2b9ae02c14faee),
     (0x2c2c0c0c6c0c0c0c0c2c99e06c33bade,0x2c2c0c0c6c0c0c0c0c2c9761acd4faae),
     (0x50202020202020303050983c1a12074,0x20202020303030404060483c1812075),
     (0x2e2e0e0e6e0e0e0e0e2e95e1ecf4daae,0x20202020303030404060483c1812074),
     (0x2f0303030303030f0f2f9cd66e54aafe,0x2f2f0f0f6f0f0f0f0f2f95e1acd4daae),
     (0x30020202020202101030a6552e34fafe,0x3030101070101010103095e16cb4aaf6)]
    (by decide +kernel) s lo hi

private theorem batch496 (s : Nat) (lo : 496 ≤ s) (hi : s < 504) : ready s := by
  exact checked 496
    [(0x71050505050505313171c0d865585b2e,0x72060606060606323272c05825584b27),
     (0x3232121272121212123294e16cb2fafe,0x72060606060606323272c05825584b26),
     (0x73020202020202131333c158ae14daee,0x3333131373131313133394e12c92fafe),
     (0x34040404040404343474a3d5e5781b0e,0x34040404040404141434a6572df2faee),
     (0x35050505050505151535a556add2eaee,0x35050505050505353575a3d5e5780b06),
     (0x36060606060606161636a4d66db2daee,0x3636161676161616163693e0ec72eafe),
     (0x3737171777171717173793e0ac52aafe,0x37070707070707171737a4d66d92daee),
     (0x3838181878181818183893e06c32fafe,0x383818187818181818389360ac52aaf6)]
    (by decide +kernel) s lo hi

private theorem batch504 (s : Nat) (lo : 504 ≤ s) (hi : s < 512) : ready s := by
  exact checked 504
    [(0x39030303030303191939a3d5ee545aae,0x3939191979191919193993e02c12fafe),
     (0x3a0202020202021a1a3a9757ae345aae,0x3a0a0a0a0a0a0a1a1a3aa2552df2fabe),
     (0x3b0b0b0b0b0b0b1b1b3b9f53add2eabe,0x3b0303030303031b1b3b95d6ee145aae),
     (0x3c0c0c0c0c0c0c1c1c3ca1d4edb2fabe,0x3c0c0c0c0c0c0c1c1c3c9f53add2eab6),
     (0x3d3d1d1d7d1d1d1d1d3d91606c32aad6,0x3d0d0d0d0d0d0d1d1d3da1d4ed92fabe),
     (0x3e0e0e0e0e0e0e1e1e3e9dd2ed72babe,0x3e3e1e1e7e1e1e1e1e3e91602c12aad6),
     (0x3f0f0f0f0f0f0f1f1f3fa0d46d92daae,0x3f0f0f0f0f0f0f1f1f3f9dd2ed52babe),
     (0x401010101010102020409d52ad52aab6,0x401010101010102020409dd2ed72baae)]
    (by decide +kernel) s lo hi

private theorem allReady (s : Nat) (hs : s < 512) : ready s := by
  by_cases h256 : s < 256
  · by_cases h128 : s < 128
    · by_cases h64 : s < 64
      · by_cases h32 : s < 32
        · by_cases h16 : s < 16
          · by_cases h8 : s < 8
            · exact batch0 s (by omega) (by omega)
            · exact batch8 s (by omega) (by omega)
          · by_cases h24 : s < 24
            · exact batch16 s (by omega) (by omega)
            · exact batch24 s (by omega) (by omega)
        · by_cases h48 : s < 48
          · by_cases h40 : s < 40
            · exact batch32 s (by omega) (by omega)
            · exact batch40 s (by omega) (by omega)
          · by_cases h56 : s < 56
            · exact batch48 s (by omega) (by omega)
            · exact batch56 s (by omega) (by omega)
      · by_cases h96 : s < 96
        · by_cases h80 : s < 80
          · by_cases h72 : s < 72
            · exact batch64 s (by omega) (by omega)
            · exact batch72 s (by omega) (by omega)
          · by_cases h88 : s < 88
            · exact batch80 s (by omega) (by omega)
            · exact batch88 s (by omega) (by omega)
        · by_cases h112 : s < 112
          · by_cases h104 : s < 104
            · exact batch96 s (by omega) (by omega)
            · exact batch104 s (by omega) (by omega)
          · by_cases h120 : s < 120
            · exact batch112 s (by omega) (by omega)
            · exact batch120 s (by omega) (by omega)
    · by_cases h192 : s < 192
      · by_cases h160 : s < 160
        · by_cases h144 : s < 144
          · by_cases h136 : s < 136
            · exact batch128 s (by omega) (by omega)
            · exact batch136 s (by omega) (by omega)
          · by_cases h152 : s < 152
            · exact batch144 s (by omega) (by omega)
            · exact batch152 s (by omega) (by omega)
        · by_cases h176 : s < 176
          · by_cases h168 : s < 168
            · exact batch160 s (by omega) (by omega)
            · exact batch168 s (by omega) (by omega)
          · by_cases h184 : s < 184
            · exact batch176 s (by omega) (by omega)
            · exact batch184 s (by omega) (by omega)
      · by_cases h224 : s < 224
        · by_cases h208 : s < 208
          · by_cases h200 : s < 200
            · exact batch192 s (by omega) (by omega)
            · exact batch200 s (by omega) (by omega)
          · by_cases h216 : s < 216
            · exact batch208 s (by omega) (by omega)
            · exact batch216 s (by omega) (by omega)
        · by_cases h240 : s < 240
          · by_cases h232 : s < 232
            · exact batch224 s (by omega) (by omega)
            · exact batch232 s (by omega) (by omega)
          · by_cases h248 : s < 248
            · exact batch240 s (by omega) (by omega)
            · exact batch248 s (by omega) (by omega)
  · by_cases h384 : s < 384
    · by_cases h320 : s < 320
      · by_cases h288 : s < 288
        · by_cases h272 : s < 272
          · by_cases h264 : s < 264
            · exact batch256 s (by omega) (by omega)
            · exact batch264 s (by omega) (by omega)
          · by_cases h280 : s < 280
            · exact batch272 s (by omega) (by omega)
            · exact batch280 s (by omega) (by omega)
        · by_cases h304 : s < 304
          · by_cases h296 : s < 296
            · exact batch288 s (by omega) (by omega)
            · exact batch296 s (by omega) (by omega)
          · by_cases h312 : s < 312
            · exact batch304 s (by omega) (by omega)
            · exact batch312 s (by omega) (by omega)
      · by_cases h352 : s < 352
        · by_cases h336 : s < 336
          · by_cases h328 : s < 328
            · exact batch320 s (by omega) (by omega)
            · exact batch328 s (by omega) (by omega)
          · by_cases h344 : s < 344
            · exact batch336 s (by omega) (by omega)
            · exact batch344 s (by omega) (by omega)
        · by_cases h368 : s < 368
          · by_cases h360 : s < 360
            · exact batch352 s (by omega) (by omega)
            · exact batch360 s (by omega) (by omega)
          · by_cases h376 : s < 376
            · exact batch368 s (by omega) (by omega)
            · exact batch376 s (by omega) (by omega)
    · by_cases h448 : s < 448
      · by_cases h416 : s < 416
        · by_cases h400 : s < 400
          · by_cases h392 : s < 392
            · exact batch384 s (by omega) (by omega)
            · exact batch392 s (by omega) (by omega)
          · by_cases h408 : s < 408
            · exact batch400 s (by omega) (by omega)
            · exact batch408 s (by omega) (by omega)
        · by_cases h432 : s < 432
          · by_cases h424 : s < 424
            · exact batch416 s (by omega) (by omega)
            · exact batch424 s (by omega) (by omega)
          · by_cases h440 : s < 440
            · exact batch432 s (by omega) (by omega)
            · exact batch440 s (by omega) (by omega)
      · by_cases h480 : s < 480
        · by_cases h464 : s < 464
          · by_cases h456 : s < 456
            · exact batch448 s (by omega) (by omega)
            · exact batch456 s (by omega) (by omega)
          · by_cases h472 : s < 472
            · exact batch464 s (by omega) (by omega)
            · exact batch472 s (by omega) (by omega)
        · by_cases h496 : s < 496
          · by_cases h488 : s < 488
            · exact batch480 s (by omega) (by omega)
            · exact batch488 s (by omega) (by omega)
          · by_cases h504 : s < 504
            · exact batch496 s (by omega) (by omega)
            · exact batch504 s (by omega) (by omega)

/-- A uniform polynomial lower bound for all starting positions and all lengths. -/
theorem period_set_polynomial (k n : Nat) (hn : 512 ^ k < n) : 5 ^ k ≤ rho n :=
  bound allReady k n hn

end D5.S1.Words.Complexity.ThueMorsePolynomial
