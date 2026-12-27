/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/CornerCubes
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/CornerCubes
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cubes of side 2^k in the upper corner of a cube of side 2^L correspond to the zeros of the iterates of z^2 + z in a field of characteristic two. -/

/-
admission_basis: escape-witness
bits, cornerMap, cornerCube, cornerStep: definitions; consumers: the statements of this module.
gray_bits: content.  escape_witness: the halving `x ↦ x / 2` is the shift on binary digits, so the
  frozen `GrayCodeBinaryRecurrenceClosedForm.gray` is `w ↦ w + S w`.  Consumers: `cornerMap_image`,
  `exists_corner_matching_iff`, `corner_matching_pow`.
cornerCube_shell: content.  escape_witness: the difference of consecutive corner cubes is a
  translate of the frozen `BareChair.cell`.
cornerMap_image: content.  escape_witness: complementing the coordinates turns corner cubes into
  layers of the shift.
exists_corner_matching_iff: content.  escape_witness: the period of the point whose complemented
  coordinates are `2 ^ (k - 1)` divides the degree of the field.
corner_matching_pow: content.  escape_witness: the `2 ^ j`-th iterate of the step is the identity on
  the corner cube of side `2 ^ k` when `k ≤ 2 ^ j`.
-/

import D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm
import D5.S3.Combinatorics.Polycubes.BareChair
import D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card

/-!
# Corner cubes and the map `z ↦ z ^ 2 + z`

The cube of side `2 ^ L` contains, for `k ≤ L`, the cube of side `2 ^ k` in its upper corner.
Consecutive corner cubes differ by a chair, a cube with one octant removed.  Writing the
complemented coordinates in binary digits and applying a linear bijection onto a field with `2 ^ L`
elements that turns the Gray code into squaring, the corner cubes become the zeros of the iterates
of `z ↦ z ^ 2 + z` in each coordinate.  For fields of other degrees the same matching is possible
exactly on the corner cubes whose side is at most `2 ^ ν`, with `ν` the largest power of two
dividing the degree.  The dimension of the cube is arbitrary; chairs occur in dimension three.
-/

set_option autoImplicit false

open Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes

open FrobeniusLattice ShiftWords
open D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm (gray)

/-- The lowest `L` binary digits of `x`, the digit of weight `2 ^ i` at position `i`. -/
def bits (L x : ℕ) : Fin L → ZMod 2 := fun i => if x.testBit i then 1 else 0

/-- For a function `φ` on words of length `L`, the map `(x i) ↦ (φ (bits of 2 ^ L - 1 - x i))` on
the points of a cube of side `2 ^ L` with coordinates indexed by `ι`. -/
def cornerMap {ι F : Type*} {L : ℕ} (φ : (Fin L → ZMod 2) → F) (x : ι → Fin (2 ^ L)) : ι → F :=
  fun i => φ (bits L (x i).rev)

/-- The cube of side `2 ^ k` in the upper corner of the cube of side `2 ^ L`. -/
def cornerCube (ι : Type*) (L k : ℕ) : Set (ι → Fin (2 ^ L)) :=
  {x | ∀ i, 2 ^ L - 2 ^ k ≤ (x i : ℕ)}

/-- The step `x ↦ x XOR ((2 ^ L - 1 - x) / 2)` in every coordinate. -/
def cornerStep {ι : Type*} {L : ℕ} (x : ι → Fin (2 ^ L)) : ι → Fin (2 ^ L) := fun i =>
  ⟨(x i : ℕ) ^^^ (((x i).rev : ℕ) / 2),
    Nat.xor_lt_two_pow (x i).2 ((Nat.div_le_self _ _).trans_lt (x i).rev.2)⟩

/-! ### Binary digits -/

section Bits
variable {L : ℕ}

private lemma bits_xor (x y : ℕ) : bits L (x ^^^ y) = bits L x + bits L y := by
  funext i
  simp only [bits, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

private lemma bits_div_two {x : ℕ} (hx : x < 2 ^ L) :
    bits L (x / 2) = shift (ZMod 2) L (bits L x) := by
  funext i
  change (if (x / 2).testBit i then (1 : ZMod 2) else 0) =
    if h : (i : ℕ) + 1 < L then bits L x ⟨i + 1, h⟩ else 0
  rw [Nat.testBit_div_two]
  split_ifs with h1 h2 h2
  · simp [bits, h1]
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h1
    exact absurd h1 (by simp)
  · simp [bits, h1]
  · rfl

private lemma bits_injOn {x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L) (h : bits L x = bits L y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · have := congr_fun h ⟨i, hi⟩
    simp only [bits] at this
    revert this
    cases x.testBit i <;> cases y.testBit i <;> simp
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private lemma bits_zero : bits L 0 = 0 := by funext i; simp [bits]

private lemma shift_pow_bits (k : ℕ) {x : ℕ} (hx : x < 2 ^ L) :
    (shift (ZMod 2) L ^ k) (bits L x) = bits L (x / 2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← bits_div_two ((Nat.div_le_self _ _).trans_lt hx),
      Nat.div_div_eq_div_mul, ← pow_succ]

private lemma testBit_rev (x : Fin (2 ^ L)) {i : ℕ} (hi : i < L) :
    (x.rev : ℕ).testBit i = !(x : ℕ).testBit i := by
  rw [Fin.val_rev, Nat.testBit_two_pow_sub_succ x.2]
  simp [hi]

private lemma rev_cornerStep {ι : Type*} (x : ι → Fin (2 ^ L)) (i : ι) :
    ((cornerStep x i).rev : ℕ) = gray (x i).rev := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L
  · rw [testBit_rev _ hj, gray, Nat.testBit_xor, testBit_rev _ hj]
    change (!((x i : ℕ) ^^^ (((x i).rev : ℕ) / 2)).testBit j) = _
    rw [Nat.testBit_xor]
    cases (x i : ℕ).testBit j <;> cases (((x i).rev : ℕ) / 2).testBit j <;> rfl
  · have h : ∀ y : ℕ, y < 2 ^ L → y.testBit j = false := fun y hy =>
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h _ (Fin.is_lt _), h]
    exact Nat.xor_lt_two_pow (Fin.is_lt _) ((Nat.div_le_self _ _).trans_lt (Fin.is_lt _))

/-- **Binary digits, the Gray code and the shift.**  The words of the numbers below `2 ^ L` run once
through all words of length `L` over the field with two elements.  The Gray code
`gray x = x XOR (x / 2)` corresponds to `w ↦ w + S w`, and `x < 2 ^ k` corresponds to
`S ^ k w = 0`.  In the complemented coordinates `2 ^ L - 1 - x i` the step `cornerStep` is the
Gray code. -/
theorem gray_bits (ι : Type*) (L : ℕ) :
    (Function.Bijective fun x : Fin (2 ^ L) => bits L x) ∧
      (∀ x < 2 ^ L, gray x < 2 ^ L ∧
        bits L (gray x) = bits L x + shift (ZMod 2) L (bits L x)) ∧
      (∀ x < 2 ^ L, ∀ k, (shift (ZMod 2) L ^ k) (bits L x) = 0 ↔ x < 2 ^ k) ∧
      ∀ (x : ι → Fin (2 ^ L)) (i : ι), ((cornerStep x i).rev : ℕ) = gray (x i).rev := by
  refine ⟨?_, fun x hx => ⟨?_, ?_⟩, fun x hx k => ?_, rev_cornerStep⟩
  · have hinj : Function.Injective fun x : Fin (2 ^ L) => bits L x := fun x y h =>
      Fin.ext (bits_injOn x.2 y.2 h)
    refine hinj.bijective_of_nat_card_le ?_
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_fin]
  · exact Nat.xor_lt_two_pow hx ((Nat.div_le_self _ _).trans_lt hx)
  · rw [gray, bits_xor, bits_div_two hx]
  · rw [shift_pow_bits k hx, ← bits_zero]
    constructor
    · intro h
      have := bits_injOn ((Nat.div_le_self _ _).trans_lt hx) (by positivity) h
      exact (Nat.div_eq_zero_iff.1 this).resolve_left (by positivity)
    · intro h; rw [Nat.div_eq_of_lt h]

end Bits

/-! ### Chairs -/

private lemma ncard_cornerCube (ι : Type*) [Finite ι] {L k : ℕ} (hk : k ≤ L) :
    (cornerCube ι L k).ncard = (2 ^ k) ^ Nat.card ι := by
  have hpow : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hk
  let g : (ι → Fin (2 ^ k)) → ι → Fin (2 ^ L) := fun y i =>
    ⟨2 ^ L - 2 ^ k + y i, by have := (y i).2; omega⟩
  have hg : Function.Injective g := fun y z h => by
    funext i
    have : 2 ^ L - 2 ^ k + (y i : ℕ) = 2 ^ L - 2 ^ k + z i := congrArg Fin.val (congr_fun h i)
    exact Fin.ext (by omega)
  have : cornerCube ι L k = Set.range g := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i => ⟨x i - (2 ^ L - 2 ^ k), by have := (x i).2; have := hx i; omega⟩, ?_⟩
      funext i
      have := hx i
      exact Fin.ext (show 2 ^ L - 2 ^ k + ((x i : ℕ) - (2 ^ L - 2 ^ k)) = x i by omega)
    · rintro ⟨y, rfl⟩ i; exact Nat.le_add_right _ _
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_fun,
    Nat.card_fin]

/-- **Corner cubes and chairs.**  Let `k < L`.  In dimension three the corner cube of side
`2 ^ (k + 1)` without the corner cube of side `2 ^ k` has `7 * 8 ^ k` points, and its translate by
`2 ^ L - 2 ^ (k + 1)` in every coordinate is the chair `BareChair.cell (2 ^ k)`. -/
theorem cornerCube_shell {L k : ℕ} (hk : k < L) :
    (cornerCube (Fin 3) L (k + 1) \ cornerCube (Fin 3) L k).ncard = 7 * 8 ^ k ∧
      ∀ u : ℤ × ℤ × ℤ, BareChair.cell (2 ^ k) u ↔
        ∃ x ∈ cornerCube (Fin 3) L (k + 1) \ cornerCube (Fin 3) L k,
          (x 0 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.1 ∧ (x 1 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.2.1 ∧
            (x 2 : ℤ) = 2 ^ L - 2 ^ (k + 1) + u.2.2 := by
  have h1 : 2 ^ (k + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have h3 : 0 < 2 ^ k := by positivity
  constructor
  · have hsub : cornerCube (Fin 3) L k ⊆ cornerCube (Fin 3) L (k + 1) := fun x hx i => by
      have := hx i; omega
    rw [Set.ncard_sdiff hsub, ncard_cornerCube _ hk, ncard_cornerCube _ hk.le, Nat.card_fin, h2]
    have : (2 * 2 ^ k) ^ 3 = 8 * 8 ^ k ∧ (2 ^ k) ^ 3 = 8 ^ k := by
      rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul]; norm_num
    omega
  · have hc : (2 : ℤ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℤ) := by push_cast; rfl
    have hd : (2 : ℤ) ^ L = ((2 ^ L : ℕ) : ℤ) := by push_cast; rfl
    have he : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    have hthree : ∀ q : Fin 3 → Prop, (∀ i, q i) ↔ q 0 ∧ q 1 ∧ q 2 := fun q => by
      simp [Fin.forall_fin_succ]
    rintro ⟨a, b, c⟩
    simp only [BareChair.cell, cornerCube, Set.mem_sdiff, Set.mem_ofPred_eq, hthree, hc, hd, he]
    constructor
    · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc0, hc'⟩, hn⟩
      refine ⟨![⟨2 ^ L - 2 ^ (k + 1) + a.toNat, by omega⟩,
        ⟨2 ^ L - 2 ^ (k + 1) + b.toNat, by omega⟩,
        ⟨2 ^ L - 2 ^ (k + 1) + c.toNat, by omega⟩], ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    · rintro ⟨x, ⟨⟨hx0, hx1, hx2⟩, hn⟩, e0, e1, e2⟩
      have := (x 0).2; have := (x 1).2; have := (x 2).2
      omega

/-! ### The matching with a field -/

section Matching
variable {ι F : Type*} [Field F] [Algebra (ZMod 2) F] {L : ℕ}

omit [Algebra (ZMod 2) F] in
private lemma pow_sub_self_eq [CharP F 2] :
    (fun z : F => z ^ Nat.card (ZMod 2) - z) = fun z => z ^ 2 + z := by
  funext z
  rw [Nat.card_zmod, CharTwo.sub_eq_add]

private lemma le_iff_shift (k : ℕ) (x : Fin (2 ^ L)) :
    2 ^ L - 2 ^ k ≤ (x : ℕ) ↔ (shift (ZMod 2) L ^ k) (bits L x.rev) = 0 := by
  rw [(gray_bits Unit L).2.2.1 _ x.rev.2, Fin.val_rev]
  have := x.2
  have : 0 < 2 ^ k := by positivity
  omega

private lemma bits_rev_cornerStep (x : ι → Fin (2 ^ L)) (i : ι) :
    bits L (cornerStep x i).rev =
      bits L (x i).rev + shift (ZMod 2) L (bits L (x i).rev) := by
  rw [rev_cornerStep, ((gray_bits ι L).2.1 _ (x i).rev.2).2]

/-- **Corner cubes in a field.**  Let `F` be a field over the field with two elements, and let `φ`
be a linear bijection from the words of length `L` to `F` with `φ (w + S w) = φ w ^ 2`.  Let `Φ` be
the map `x ↦ (φ (bits of 2 ^ L - 1 - x i))` on the cube of side `2 ^ L` with coordinates indexed by
`ι`.  Then `Φ` is a bijection onto the functions from `ι` to `F`, and in each coordinate it is the
linear map `φ` on the digits of `x i` followed by a translation.  For every `k` the image of the
corner cube of side `2 ^ k` consists of the points whose coordinates are zeros of the `k`-th iterate
of `z ↦ z ^ 2 + z`.  For `k = 2 ^ j` these are the points with coordinates in the subfield
`{z | z ^ (2 ^ 2 ^ j) = z}`, and for `k = L - 1` the points with coordinates of trace zero.  The map
`Φ` carries the step `x i ↦ x i XOR ((2 ^ L - 1 - x i) / 2)` to squaring. -/
theorem cornerMap_image (φ : (Fin L → ZMod 2) →ₗ[ZMod 2] F) (hbij : Function.Bijective φ)
    (hφ : ∀ w, φ (w + shift (ZMod 2) L w) = φ w ^ 2) :
    Function.Bijective (cornerMap (ι := ι) φ) ∧
      (∀ (x : ι → Fin (2 ^ L)) (i : ι),
        cornerMap φ x i = φ (bits L (x i)) + φ fun _ => 1) ∧
      (∀ k, cornerMap φ '' cornerCube ι L k =
        {z | ∀ i, (fun z : F => z ^ 2 + z)^[k] (z i) = 0}) ∧
      (∀ j, cornerMap φ '' cornerCube ι L (2 ^ j) = {z | ∀ i, z i ^ 2 ^ 2 ^ j = z i}) ∧
      cornerMap φ '' cornerCube ι L (L - 1) = {z | ∀ i, Algebra.trace (ZMod 2) F (z i) = 0} ∧
      ∀ x : ι → Fin (2 ^ L), cornerMap φ (cornerStep x) = cornerMap φ x ^ 2 := by
  have : Finite F := Finite.of_surjective φ hbij.2
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hL : finrank (ZMod 2) F = L := by
    rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_fin_fun]
  have hS : ∀ (k : ℕ) (w : Fin L → ZMod 2),
      φ ((shift (ZMod 2) L ^ k) w) = (fun z : F => z ^ 2 + z)^[k] (φ w) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      have h := hφ ((shift (ZMod 2) L ^ k) w)
      rw [map_add] at h
      rw [← h, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have hb : Function.Bijective (cornerMap (ι := ι) φ) :=
    Function.Bijective.piMap fun _ =>
      hbij.comp ((gray_bits ι L).1.comp Fin.rev_bijective)
  have himg : ∀ (k : ℕ) (P : F → Prop), (∀ z, (fun z : F => z ^ 2 + z)^[k] z = 0 ↔ P z) →
      cornerMap φ '' cornerCube ι L k = {z | ∀ i, P (z i)} := by
    intro k P hP
    ext z
    obtain ⟨x, rfl⟩ := hb.2 z
    rw [hb.1.mem_set_image]
    refine forall_congr' fun i => ?_
    rw [← hP, le_iff_shift]
    change _ ↔ (fun z : F => z ^ 2 + z)^[k] (φ _) = 0
    rw [← hS, map_eq_zero_iff φ hbij.1]
  have hzeros := zeros_iterate_pow_sub_self 2 (K := ZMod 2) (L := F)
  rw [pow_sub_self_eq] at hzeros
  refine ⟨hb, fun x i => ?_, fun k => himg k _ fun z => Iff.rfl,
    fun j => himg _ (fun z => z ^ 2 ^ 2 ^ j = z) fun z => ?_,
    himg _ (fun z => Algebra.trace (ZMod 2) F z = 0) fun z => ?_, fun x => ?_⟩
  · have : bits L (x i).rev = bits L (x i) + fun _ => 1 := by
      funext j
      simp only [bits, Pi.add_apply, testBit_rev _ j.2]
      cases (x i : ℕ).testBit j <;> decide
    rw [← map_add, ← this]; rfl
  · rw [hzeros.2.1 j z, Nat.card_zmod]
  · obtain ⟨-, a, ha⟩ := (exists_injective_equivariant_iff 2 (ZMod 2) F L).2.2.1
      ⟨Equiv.ofBijective φ hbij, fun w => by rw [Nat.card_zmod]; exact hφ w⟩
    rw [← hL, ← hzeros.2.2.1 ⟨a, hL.trans ha⟩ z, map_eq_zero]
  · funext i
    change φ (bits L (cornerStep x i).rev) = φ (bits L (x i).rev) ^ 2
    rw [bits_rev_cornerStep, hφ]

private lemma cornerStep_mem {k : ℕ} {x : ι → Fin (2 ^ L)} (hx : x ∈ cornerCube ι L k) :
    cornerStep x ∈ cornerCube ι L k := fun i => by
  have h := (le_iff_shift k (x i)).1 (hx i)
  rw [le_iff_shift, bits_rev_cornerStep, map_add, h, ← Module.End.mul_apply, ← pow_succ,
    pow_succ', Module.End.mul_apply, h, map_zero, zero_add]

private lemma iterate_cornerStep {M : Type*} [Monoid M] {k : ℕ} {Ψ : (ι → Fin (2 ^ L)) → M}
    (hΨ : ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = Ψ x ^ 2) {x : ι → Fin (2 ^ L)}
    (hx : x ∈ cornerCube ι L k) (t : ℕ) :
    cornerStep^[t] x ∈ cornerCube ι L k ∧ Ψ (cornerStep^[t] x) = Ψ x ^ 2 ^ t ∧
      ∀ i, bits L (cornerStep^[t] x i).rev =
        (fun w => w + shift (ZMod 2) L w)^[t] (bits L (x i).rev) := by
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨cornerStep_mem h1, ?_, fun i => ?_⟩
    · rw [hΨ _ h1, h2, ← pow_mul, pow_succ]
    · rw [bits_rev_cornerStep, h3]

/-- **Values on a corner cube.**  Let `M` be a monoid, let `k ≤ 2 ^ j`, and let `Ψ` be a map from
the cube of side `2 ^ L` to `M` with `Ψ (step x) = Ψ x ^ 2` for all points `x` of the corner cube of
side `2 ^ k`.  Then `Ψ x ^ (2 ^ 2 ^ j) = Ψ x` for all these points. -/
theorem corner_matching_pow {M : Type*} [Monoid M] {k j : ℕ} (hkj : k ≤ 2 ^ j)
    (Ψ : (ι → Fin (2 ^ L)) → M) (hΨ : ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = Ψ x ^ 2)
    {x : ι → Fin (2 ^ L)} (hx : x ∈ cornerCube ι L k) : Ψ x ^ 2 ^ 2 ^ j = Ψ x := by
  obtain ⟨-, h2, h3⟩ := iterate_cornerStep hΨ hx (2 ^ j)
  rw [← h2]
  congr 1
  funext i
  have hw := (le_iff_shift k (x i)).1 (hx i)
  have hw' : (shift (ZMod 2) L ^ 2 ^ j) (bits L (x i).rev) = 0 := by
    rw [← Nat.sub_add_cancel hkj, pow_add, Module.End.mul_apply, hw, map_zero]
  have := (h3 i).trans (((periods_add_end 2 (shift (ZMod 2) L) (bits L (x i).rev)).1 j).2 hw')
  exact Fin.rev_injective ((gray_bits ι L).1.1 this)

/-- **Corner cubes that match a field.**  Let `F` be a field of degree `n` over the field with two
elements, let `ν` be the largest power of two dividing `n`, let `k ≤ L`, and let `ι` be a nonempty
index set.  There is a map `Ψ` from the cube of side `2 ^ L` with coordinates indexed by `ι` to the
functions from `ι` to `F` that is injective on the corner cube of side `2 ^ k` and carries the step
to squaring there, if and only if `k ≤ ν`.  In that case `Ψ` can be taken as `cornerMap χ` for a
linear map `χ` from the words of length `L` to `F`.  For `k ≥ L` the corner cube is the whole cube,
which is the case `k = L`. -/
theorem exists_corner_matching_iff [Finite F] [Nonempty ι] {k : ℕ} (hk : k ≤ L) :
    ((∃ Ψ : (ι → Fin (2 ^ L)) → ι → F, Set.InjOn Ψ (cornerCube ι L k) ∧
        ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = Ψ x ^ 2) ↔
      k ≤ ordProj[2] (finrank (ZMod 2) F)) ∧
    ((∃ χ : (Fin L → ZMod 2) →ₗ[ZMod 2] F, Set.InjOn (cornerMap χ) (cornerCube ι L k) ∧
        ∀ x ∈ cornerCube ι L k, cornerMap χ (cornerStep x) = cornerMap χ x ^ 2) ↔
      k ≤ ordProj[2] (finrank (ZMod 2) F)) := by
  have hset : (∃ Ψ : (ι → Fin (2 ^ L)) → ι → F, Set.InjOn Ψ (cornerCube ι L k) ∧
      ∀ x ∈ cornerCube ι L k, Ψ (cornerStep x) = Ψ x ^ 2) →
      k ≤ ordProj[2] (finrank (ZMod 2) F) := by
    rintro ⟨Ψ, hinj, hΨ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Nat.zero_le _
    have hlt : 2 ^ (k - 1) < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
    let x : ι → Fin (2 ^ L) := fun _ => Fin.rev ⟨2 ^ (k - 1), hlt⟩
    have hrev : ∀ i, ((x i).rev : ℕ) = 2 ^ (k - 1) := fun i => by
      change (Fin.rev (Fin.rev (⟨2 ^ (k - 1), hlt⟩ : Fin (2 ^ L))) : ℕ) = _
      rw [Fin.rev_rev]
    have hx : x ∈ cornerCube ι L k := fun i => by
      rw [le_iff_shift, (gray_bits ι L).2.2.1 _ (x i).rev.2, hrev i]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨h1, h2, h3⟩ := iterate_cornerStep hΨ hx (finrank (ZMod 2) F)
    have hfix : cornerStep^[finrank (ZMod 2) F] x = x := by
      apply hinj h1 hx
      rw [h2]
      funext i
      have := Fintype.ofFinite F
      have hcard : Nat.card F = 2 ^ finrank (ZMod 2) F := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
      rw [Pi.pow_apply, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hper : Function.IsPeriodicPt (fun w => w + shift (ZMod 2) L w) (finrank (ZMod 2) F)
        (bits L (2 ^ (k - 1))) := by
      have := h3 i
      rw [hfix, hrev i] at this
      exact this.symm
    have hmin := (periods_add_end 2 (shift (ZMod 2) L) (bits L (2 ^ (k - 1)))).2 (k - 1)
      (by rw [Ne, (gray_bits ι L).2.2.1 _ hlt]; exact lt_irrefl _)
      (by rw [(gray_bits ι L).2.2.1 _ hlt]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hdvd := hper.minimalPeriod_dvd
    rw [hmin, Nat.sub_add_cancel hk0] at hdvd
    calc k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
      _ ≤ ordProj[2] (finrank (ZMod 2) F) := Nat.pow_le_pow_right (by norm_num)
        ((Nat.prime_two.pow_dvd_iff_le_factorization finrank_pos.ne').1 hdvd)
  have hlin : k ≤ ordProj[2] (finrank (ZMod 2) F) →
      ∃ χ : (Fin L → ZMod 2) →ₗ[ZMod 2] F, Set.InjOn (cornerMap χ) (cornerCube ι L k) ∧
        ∀ x ∈ cornerCube ι L k, cornerMap χ (cornerStep x) = cornerMap χ x ^ 2 := by
    intro h
    obtain ⟨ψ, hinj, hψ⟩ := (exists_injective_equivariant_iff 2 (ZMod 2) F k).2.1.2 h
    have hlow : ∀ {x : ι → Fin (2 ^ L)}, x ∈ cornerCube ι L k → ∀ i, ((x i).rev : ℕ) < 2 ^ k :=
      fun {x} hx i => ((gray_bits ι L).2.2.1 _ (x i).rev.2 k).1 ((le_iff_shift k (x i)).1 (hx i))
    refine ⟨ψ ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE hk), fun x hx y hy hxy => ?_,
      fun x hx => ?_⟩
    · funext i
      have h1 : bits k (x i).rev = bits k (y i).rev := hinj (congr_fun hxy i)
      exact Fin.rev_injective (Fin.ext (bits_injOn (hlow hx i) (hlow hy i) h1))
    · funext i
      change ψ (bits k (cornerStep x i).rev) = ψ (bits k (x i).rev) ^ 2
      rw [rev_cornerStep, ((gray_bits ι k).2.1 _ (hlow hx i)).2, hψ, Nat.card_zmod]
  exact ⟨⟨hset, fun h => let ⟨χ, hχ⟩ := hlin h; ⟨_, hχ⟩⟩, fun ⟨χ, hχ⟩ => hset ⟨_, hχ⟩, hlin⟩

end Matching

end D5.S3.LinearAlgebra.GaloisSubspaces.CornerCubes
