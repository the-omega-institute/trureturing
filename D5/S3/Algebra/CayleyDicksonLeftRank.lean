/- GID: D5/S3/Algebra/CayleyDicksonLeftRank
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonLeftRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ranks of two-term left multiplication in the octonions and sedenions. -/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
/-!
Use the ordered basis of the Cayley–Dickson doubling
`(a,b)(c,d) = (ac - conj(d)b, da + b conj(c))` over the rationals.
For the two-term left multipliers, each column has two signed entries.
The rank proof pairs columns with the same two output rows, selects orthogonal
columns and reconstructs every original column. A three-bit determinant
detects the singular pairs at the fourth doubling.
-/

namespace CayleyDicksonRank

open Matrix
open scoped TensorProduct

/-- Sign of the basis product, whose index is the XOR of the two indices.
The four cases are respectively ac, da, b conj(c), and -conj(d)b. -/
def sign : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, a, b =>
    let h := 2 ^ n
    if a < h then
      if b < h then sign n a b else sign n (b-h) a
    else
      if b < h then (if b = 0 then 1 else -1) * sign n (a-h) b
      else (if b = h then -1 else 1) * sign n (b-h) (a-h)

abbrev Index (n : Nat) := Fin (2 ^ n)

def xor {n : Nat} (a b : Index n) : Index n :=
  (BitVec.xor ⟨a⟩ ⟨b⟩).toFin

def basisCoeff {n : Nat} (a k r : Index n) : Int :=
  if r = xor a k then sign n a.val k.val else 0

def entry {n : Nat} (a b r k : Index n) : Int :=
  basisCoeff a k r + basisCoeff b k r

/-- Extend the doubling basis product bilinearly to rational vectors. -/
def multiply {n : Nat} (x y : Index n → ℚ) : Index n → ℚ :=
  fun r => ∑ i, x i * ∑ k, (basisCoeff i k r : ℚ) * y k

def axis {n : Nat} (i : Index n) : Index n → ℚ :=
  fun j => if j = i then 1 else 0

/-- The matrix of left multiplication by the sum of the two basis vectors,
in the ordered basis of the iterated doubling. -/
def left {n : Nat} (a b : Index n) : Matrix (Index n) (Index n) ℚ :=
  fun r k => entry a b r k

theorem left_is_multiply {n : Nat} (a b : Index n) (y : Index n → ℚ) :
    left a b *ᵥ y = multiply (axis a + axis b) y := by
  funext r
  change (∑ k, (entry a b r k : ℚ) * y k) = _
  simp [entry, multiply, axis, add_mul, Finset.sum_add_distrib, ite_mul,
    Finset.sum_ite_eq']

private def dot {n : Nat} (a b k l : Index n) : Int :=
  sign n a.val k.val * entry a b (xor a k) l +
  sign n b.val k.val * entry a b (xor b k) l

private def partner {n : Nat} (a b k : Index n) : Index n := xor a (xor b k)

private def keep {n : Nat} (a b k : Index n) : Bool :=
  let p := partner a b k
  decide (k ≤ p ∨ (dot a b k p ≠ 2 ∧ dot a b k p ≠ -2))

private def scale {n : Nat} (a b k : Index n) : Int :=
  sign n a.val k.val * sign n b.val (partner a b k).val

private def target {n : Nat} (a b k : Index n) : Index n :=
  if keep a b k then k else partner a b k

private def coefficient {n : Nat} (a b k : Index n) : Int :=
  if keep a b k then 1 else scale a b k

private def mask {n : Nat} (a b : Index n) : Index n → ℚ :=
  fun k => if keep a b k then 1 else 0

private def retained {n : Nat} (a b : Index n) : Finset (Index n) :=
  Finset.univ.filter (fun k => keep a b k = true)

private theorem actual_dot {n : Nat} (a b k l : Index n) :
    ((left a b)ᵀ * left a b) k l = (dot a b k l : ℚ) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, left, entry, basisCoeff, dot, Int.cast_add,
    Int.cast_mul, Int.cast_ite, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_mul]

private theorem rank_certificate {n : Nat} (a b : Index n)
    (hDot : ∀ k l, keep a b k = true → keep a b l = true →
      dot a b k l = if k = l then 2 else 0)
    (hRecover : ∀ r k, keep a b (target a b k) = true ∧
      entry a b r k = coefficient a b k * entry a b r (target a b k)) :
    (left a b).rank = (retained a b).card := by
  classical
  let D := Matrix.diagonal (mask a b)
  let C := left a b * D
  let H : Matrix (Index n) (Index n) ℚ :=
    fun r k => if r = target a b k then coefficient a b k else 0
  have hC (r k) : C r k = left a b r k * mask a b k := by
    exact Matrix.mul_diagonal (mask a b) (left a b) r k
  have hGram : Cᵀ * C = Matrix.diagonal (fun k => if keep a b k then (2 : ℚ) else 0) := by
    ext k l
    have h : (Cᵀ * C) k l = mask a b k * mask a b l * ((left a b)ᵀ * left a b) k l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [h, actual_dot]
    simp only [Matrix.diagonal_apply]
    cases hk : keep a b k <;> cases hl : keep a b l
    · simp [mask, hk, hl]
    · simp [mask, hk, hl]
    · by_cases he : k = l
      · subst l
        simp [hk] at hl
      · simp [mask, hk, hl, he]
    · have hc := hDot k l hk hl
      by_cases he : k = l <;> simp [mask, hk, hl, he] at hc ⊢ <;> simp [hc]
  have hRestore : C * H = left a b := by
    ext r k
    obtain ⟨hm, hv⟩ := hRecover r k
    rw [Matrix.mul_apply]
    simp only [H, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hC,
      mask, hm, mul_one]
    simpa [left, mul_comm] using
      (congrArg (fun z : Int => (z : ℚ)) hv).symm
  have hCard (f : Index n → ℚ) (hf : ∀ k, f k ≠ 0 ↔ keep a b k = true) :
      (Matrix.diagonal f).rank = (retained a b).card := by
    rw [Matrix.rank_diagonal]
    let e : {k // f k ≠ 0} ≃ ↥(retained a b) := Equiv.subtypeEquivRight fun k => by
      simpa [retained] using hf k
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hD : D.rank = (retained a b).card := by
    apply hCard
    intro k
    cases hk : keep a b k <;> simp [mask, hk]
  have hLower : (retained a b).card ≤ (left a b).rank := by
    have hx := Matrix.rank_mul_le_right Cᵀ C
    have hy := Matrix.rank_mul_le_left (left a b) D
    rw [hGram, hCard _ (fun k => by cases keep a b k <;> simp)] at hx
    exact hx.trans hy
  have hUpper : (left a b).rank ≤ (retained a b).card := by
    rw [← hRestore, ← hD]
    exact (Matrix.rank_mul_le_left C H).trans (Matrix.rank_mul_le_right (left a b) D)
  exact Nat.le_antisymm hUpper hLower

def low {n : Nat} (i : Index n) : Index (n+1) :=
  ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

def high {n : Nat} (j : Index n) : Index (n+1) :=
  ⟨2 ^ n + j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩

def exceptional (i j : Index 3) : Bool := decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)

private theorem sign_unit (n a b : ℕ) : sign n a b = 1 ∨ sign n a b = -1 := by
  induction n generalizing a b with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [sign]
    split
    · split <;> exact ih _ _
    · split
      · split <;> obtain hs | hs := ih (a - 2^n) b <;> simp [hs]
      · split <;> obtain hs | hs := ih (b - 2^n) (a - 2^n) <;> simp [hs]

private theorem xor_left_cancel {n : Nat} (a b c : Index n) :
    xor a b = xor a c ↔ b = c := by
  unfold xor
  rw [BitVec.toFin_inj]
  constructor
  · intro h
    change (⟨a⟩ : BitVec n) ^^^ (⟨b⟩ : BitVec n) =
      (⟨a⟩ : BitVec n) ^^^ (⟨c⟩ : BitVec n) at h
    have h' := congrArg (fun d : BitVec n => (⟨a⟩ : BitVec n) ^^^ d) h
    have h'' : (⟨b⟩ : BitVec n) = (⟨c⟩ : BitVec n) := by
      simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h'
    exact congrArg BitVec.toFin h''
  · rintro rfl
    rfl

private theorem xor_commute {n : Nat} (a b : Index n) : xor a b = xor b a :=
  congrArg BitVec.toFin (BitVec.xor_comm _ _)

private theorem xor_cancel {n : Nat} (a b : Index n) : xor a (xor a b) = b := by
  change ((⟨a⟩ : BitVec n) ^^^ ((⟨a⟩ : BitVec n) ^^^ (⟨b⟩ : BitVec n))).toFin = b
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem paired_rows {n : Nat} (a b k : Index n) :
    xor a (partner a b k) = xor b k ∧ xor b (partner a b k) = xor a k := by
  constructor
  · exact xor_cancel _ _
  · unfold partner xor
    change ((⟨b⟩ : BitVec n) ^^^ ((⟨a⟩ : BitVec n) ^^^
        ((⟨b⟩ : BitVec n) ^^^ (⟨k⟩ : BitVec n)))).toFin =
      ((⟨a⟩ : BitVec n) ^^^ (⟨k⟩ : BitVec n)).toFin
    rw [← BitVec.xor_assoc, BitVec.xor_comm (⟨b⟩ : BitVec n) ⟨a⟩,
      BitVec.xor_assoc, ← BitVec.xor_assoc (⟨b⟩ : BitVec n), BitVec.xor_self,
      BitVec.zero_xor]

private theorem paired_column {n : Nat} (a b k : Index n) :
    partner a b (partner a b k) = k := by
  change xor a (xor b (partner a b k)) = k
  rw [(paired_rows a b k).2, xor_cancel]

private theorem partner_symm {n : Nat} (a b k : Index n) : partner a b k = partner b a k := by
  apply (xor_left_cancel b _ _).mp
  rw [(paired_rows a b k).2, (paired_rows b a k).1]

private theorem pair_cross {n : Nat} (a b k l : Index n) :
    xor a k = xor b l ↔ l = partner a b k := by
  rw [← (paired_rows a b k).2, xor_left_cancel, eq_comm]

private theorem two_signs {x y u v : Int}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    (x*u+y*v = 2 ∨ x*u+y*v = -2 ∨ x*u+y*v = 0) ∧
      ((x*u+y*v = 2 ∨ x*u+y*v = -2) → x = (x*u)*u ∧ y = (x*u)*v) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

private theorem distinct_rows {n : Nat} (a b k : Index n) (hab : a ≠ b) :
    xor a k ≠ xor b k := by
  rw [xor_commute a k, xor_commute b k]
  exact (xor_left_cancel k a b).not.mpr hab

private theorem pair_dot {n : Nat} (a b k : Index n) (hab : a ≠ b) :
    dot a b k (partner a b k) =
      sign n a.val k.val * sign n b.val (partner a b k).val +
        sign n b.val k.val * sign n a.val (partner a b k).val := by
  have hr := distinct_rows a b k hab
  rw [dot, entry, entry]
  simp [basisCoeff, (paired_rows a b k).1, (paired_rows a b k).2, hr, Ne.symm hr]

private theorem sym_dot {n : Nat} (a b k l : Index n) : dot a b k l = dot a b l k := by
  apply (Int.cast_injective (α := ℚ))
  rw [← actual_dot, ← actual_dot]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem sparse_pair_geometry {n : Nat} (a b : Index n) (hab : a ≠ b) :
    (∀ k l, keep a b k = true → keep a b l = true →
      dot a b k l = if k = l then 2 else 0) ∧
    (∀ r k, keep a b (target a b k) = true ∧
      entry a b r k = coefficient a b k * entry a b r (target a b k)) := by
  have rows (k : Index n) := distinct_rows a b k hab
  have pair_signs (k : Index n) :=
    two_signs (sign_unit n a.val k.val) (sign_unit n b.val k.val)
      (sign_unit n b.val (partner a b k).val) (sign_unit n a.val (partner a b k).val)
  have keep_iff (k : Index n) : keep a b k = true ↔
      k ≤ partner a b k ∨ (dot a b k (partner a b k) ≠ 2 ∧
        dot a b k (partner a b k) ≠ -2) := by
    simp only [keep, decide_eq_true_eq]
  constructor
  · intro k l hk hl
    by_cases he : k = l
    · subst l
      simp only [dot, entry, basisCoeff]
      simp [rows k, Ne.symm (rows k)]
      rcases sign_unit n a.val k.val with h | h <;>
        rcases sign_unit n b.val k.val with h' | h' <;> norm_num [h,h']
    simp only [he, ↓reduceIte]
    by_cases hp : l = partner a b k
    · subst l
      have hn : dot a b k (partner a b k) ≠ 2 ∧
          dot a b k (partner a b k) ≠ -2 := by
        rcases (keep_iff k).mp hk with h | h
        · rcases (keep_iff _).mp hl with h' | h'
          · rw [paired_column] at h'
            exact (he (le_antisymm h h')).elim
          · rwa [paired_column, sym_dot a b (partner a b k) k] at h'
        · exact h
      rw [pair_dot _ _ _ hab] at hn ⊢
      exact (pair_signs k).1.resolve_left hn.1 |>.resolve_left hn.2
    · have hcross := (pair_cross a b k l).not.mpr hp
      have hcross' := (pair_cross b a k l).not.mpr (by simpa [← partner_symm a b k] using hp)
      simp [dot, entry, basisCoeff, hcross, hcross',
        (xor_left_cancel a k l).not.mpr he, (xor_left_cancel b k l).not.mpr he]
  · intro r k
    cases hk : keep a b k
    · have hn : ¬ keep a b k = true := by simp [hk]
      have hlt : partner a b k < k := lt_of_not_ge (fun h => hn ((keep_iff k).mpr (Or.inl h)))
      have hp : keep a b (partner a b k) = true :=
        (keep_iff _).mpr (Or.inl (by rw [paired_column]; exact hlt.le))
      have hd : dot a b k (partner a b k) = 2 ∨ dot a b k (partner a b k) = -2 := by
        by_contra h
        exact hn ((keep_iff k).mpr (Or.inr ⟨fun e => h (.inl e), fun e => h (.inr e)⟩))
      rw [pair_dot _ _ _ hab] at hd
      obtain ⟨s1, s2⟩ := (pair_signs k).2 hd
      exact ⟨by simpa [target, hk] using hp, by
        simp only [target, coefficient, hk, Bool.false_eq_true, ↓reduceIte, scale,
          entry, basisCoeff, (paired_rows a b k).1, (paired_rows a b k).2]
        rw [mul_add]
        have h1 : (if r = xor a k then sign n a.val k.val else 0) =
            (sign n a.val k.val * sign n b.val (partner a b k).val) *
              (if r = xor a k then sign n b.val (partner a b k).val else 0) := by
          split <;> first | exact s1 | simp
        have h2 : (if r = xor b k then sign n b.val k.val else 0) =
            (sign n a.val k.val * sign n b.val (partner a b k).val) *
              (if r = xor b k then sign n a.val (partner a b k).val else 0) := by
          split <;> first | exact s2 | simp
        rw [← h1, ← h2, add_comm]⟩
    · simp [target, coefficient, hk]

private theorem low_ne_high {n : Nat} (i j : Index n) : low i ≠ high j := by
  intro h
  have hval := congrArg Fin.val h
  change i.val = 2 ^ n + j.val at hval
  have := i.isLt
  omega

private theorem partner_low {n : Nat} (i j k : Index n) :
    partner (low i) (high j) (low k) = high (xor i (xor j k)) := by
  have lo (x : Index n) : BitVec.ofFin (low x) = (BitVec.ofFin x).cons false := by
    apply BitVec.eq_of_toNat_eq
    change x.val = _
    rw [BitVec.toNat_cons']
    change x.val = 0 <<< n + x.val
    rw [Nat.shiftLeft_eq, zero_mul]
    exact (Nat.zero_add _).symm
  have hi (x : Index n) : BitVec.ofFin (high x) = (BitVec.ofFin x).cons true := by
    apply BitVec.eq_of_toNat_eq
    change 2^n + x.val = _
    rw [BitVec.toNat_cons', Nat.shiftLeft_eq]
    simp
  apply congrArg BitVec.toFin
  change BitVec.ofFin (low i) ^^^ (BitVec.ofFin (high j) ^^^ BitVec.ofFin (low k)) =
    BitVec.ofFin (high (xor i (xor j k)))
  rw [lo, lo, hi, hi]
  simp
  rfl

private theorem card_retained {n : Nat} (i j : Index n) :
    (retained (low i) (high j)).card =
      2^n + (Finset.univ.filter (fun k : Index n =>
        dot (low i) (high j) (low k) (partner (low i) (high j) (low k)) = 0)).card := by
  let a := low i
  let b := high j
  let S := Finset.univ.filter (fun k : Index n => dot a b (low k) (partner a b (low k)) = 0)
  have injLow : Function.Injective (low (n := n)) := fun _ _ h =>
    Fin.ext (congrArg (fun x : Index (n+1) => x.val) h)
  have injPair : Function.Injective (partner a b) := by
    intro k l h
    simpa only [paired_column] using congrArg (partner a b) h
  have lower (k l : Index n) : low k < high l := by
    change k.val < 2^n + l.val
    have := k.isLt
    omega
  have keepLow (k : Index n) : keep a b (low k) = true := by
    have h : low k ≤ partner a b (low k) := by
      rw [show partner a b (low k) = high (xor i (xor j k)) from partner_low i j k]
      exact (lower _ _).le
    simp [keep, h]
  have keepPartner (k : Index n) :
      keep a b (partner a b (low k)) = true ↔ dot a b (low k) (partner a b (low k)) = 0 := by
    have hn : ¬ partner a b (low k) ≤ low k := by
      rw [show partner a b (low k) = high (xor i (xor j k)) from partner_low i j k]
      exact not_le_of_gt (lower _ _)
    simp only [keep, paired_column, hn, false_or, sym_dot a b (partner a b (low k)) (low k),
      decide_eq_true_eq, pair_dot a b (low k) (low_ne_high i j)]
    have h := (two_signs
      (sign_unit (n+1) a.val (low k).val) (sign_unit (n+1) b.val (low k).val)
      (sign_unit (n+1) b.val (partner a b (low k)).val)
      (sign_unit (n+1) a.val (partner a b (low k)).val)).1
    omega
  have cover (v : Index (n+1)) : (∃ k : Index n, low k = v) ∨
      ∃ k : Index n, partner a b (low k) = v := by
    by_cases ht : v.val < 2^n
    · exact Or.inl ⟨⟨v.val,ht⟩, Fin.ext rfl⟩
    · have hbound : v.val < 2^n * 2 := by simpa only [← Nat.pow_succ] using v.isLt
      let k : Index n := ⟨v.val - 2^n, by omega⟩
      have hv : high k = v := Fin.ext (by change 2^n + (v.val - 2^n) = v.val; omega)
      refine Or.inr ⟨xor j (xor i k), ?_⟩
      rw [show partner a b (low (xor j (xor i k))) = high (xor i (xor j (xor j (xor i k)))) from
        partner_low _ _ _, xor_cancel, xor_cancel, hv]
  let L := Finset.univ.image (low (n := n))
  let H := S.image (fun k => partner a b (low k))
  have hsets : retained a b = L ∪ H := by
    ext v
    rcases cover v with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · simp [retained, keepLow, L]
    · have hnot : partner a b (low k) ∉ L := by
        intro hmem
        obtain ⟨u,_,hEq⟩ := Finset.mem_image.mp hmem
        exact (low_ne_high u (xor i (xor j k))) (hEq.trans (partner_low i j k))
      have hp (u : Index n) : partner a b (low u) = partner a b (low k) ↔ u = k :=
        (injPair.comp injLow).eq_iff
      simp [retained, S, H, hnot, keepPartner, hp]
  have disj : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro v hvl hvh
    obtain ⟨u,_,e⟩ := Finset.mem_image.mp hvl
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hvh
    exact (low_ne_high u (xor i (xor j k))) (e.trans (partner_low i j k))
  rw [hsets, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ injLow]
  change Finset.univ.card + (S.image (partner a b ∘ low)).card = 2^n + S.card
  rw [
    Finset.card_image_of_injective _ (injPair.comp injLow), Finset.card_univ, Fintype.card_fin]

namespace CDParity

private abbrev F := ZMod 2
private abbrev Bits := F × F × F

private def twist (a b : Bits) : F :=
  a.1 * b.1 + a.2.1 * b.1 + a.2.1 * b.2.1 +
    b.2.2 * (a.2.1 * b.1 + a.1 * b.2.1) +
    a.2.2 * (b.1 + b.2.1 + b.1 * b.2.1) + a.2.2 * b.2.2

private def det (a b c : Bits) : F :=
  a.1 * (b.2.1 * c.2.2 + b.2.2 * c.2.1) +
    a.2.1 * (b.1 * c.2.2 + b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 + b.2.1 * c.1)

private theorem paired_exponent (a b p : Bits) :
    let r := a + b + p
    1 + twist a p + twist b p + twist r a + twist r b + twist p p + twist r r =
      1 + det p a b := by
  dsimp only
  simp only [twist, det, Prod.fst_add, Prod.snd_add]
  ring_nf
  simp [CharTwo.two_eq_zero, show (3 : F) = 1 by decide,
    show (4 : F) = 0 by decide, show (6 : F) = 0 by decide]

open CayleyDicksonRank (sign)

private theorem bit_cases (a : F) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · exact Or.inl ((ZMod.val_eq_zero a).mp h)
  · exact Or.inr (ZMod.val_injective 2 (h.trans (ZMod.val_one'' (by decide)).symm))

private def pm (a : F) : Int := if a = 0 then 1 else -1

private theorem pm_add (a b : F) : pm (a + b) = pm a * pm b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> decide

private def enc2 (a0 a1 : F) : ℕ := a0.val + 2 * a1.val

private def enc (a : Bits) : ℕ := enc2 a.1 a.2.1 + 4 * a.2.2.val

private def nz2 (a0 a1 : F) : F := a0 + a1 + a0 * a1

private theorem pm_nz2 (a0 a1 : F) : pm (nz2 a0 a1) = if enc2 a0 a1 = 0 then 1 else -1 := by
  rcases bit_cases a0 with rfl | rfl <;> rcases bit_cases a1 with rfl | rfl <;> decide

private theorem sign1 (a b : F) : sign 1 a.val b.val = pm (a*b) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> decide

private theorem sign2 (a0 a1 b0 b1 : F) :
    sign 2 (enc2 a0 a1) (enc2 b0 b1) = pm (a0*b0 + a1*b0 + a1*b1) := by
  have ha := ZMod.val_lt a0
  have hb := ZMod.val_lt b0
  rcases bit_cases a1 with rfl | rfl <;> rcases bit_cases b1 with rfl | rfl
  · simpa only [enc2, show (0 : F).val = 0 by rfl, mul_zero, add_zero, zero_mul,
      sign, ha, hb, ↓reduceIte, show (2 : ℕ)^1 = 2 by rfl] using sign1 a0 b0
  · simp only [enc2, show (0 : F).val = 0 by rfl, show (1 : F).val = 1 by rfl,
      mul_zero, mul_one, add_zero, zero_mul]
    rw [sign]
    simp only [show (2 : ℕ)^1 = 2 by rfl, ha, ↓reduceIte,
      show ¬ b0.val + 2 < 2 by omega, show b0.val + 2 - 2 = b0.val by omega]
    rw [sign1, mul_comm]
  · simp only [enc2, show (0 : F).val = 0 by rfl, show (1 : F).val = 1 by rfl,
      mul_zero, mul_one, add_zero, one_mul]
    rw [sign]
    simp only [show (2 : ℕ)^1 = 2 by rfl, hb, ↓reduceIte,
      show ¬ a0.val + 2 < 2 by omega, show a0.val + 2 - 2 = a0.val by omega]
    have hn : (if b0.val = 0 then (1 : Int) else -1) = pm b0 := by
      simp [pm, ZMod.val_eq_zero]
    rw [hn, sign1, pm_add, mul_comm]
  · simp only [enc2, show (1 : F).val = 1 by rfl, mul_one, one_mul]
    rw [sign]
    simp only [show (2 : ℕ)^1 = 2 by rfl,
      show ¬ a0.val + 2 < 2 by omega, show ¬ b0.val + 2 < 2 by omega,
      ↓reduceIte, show a0.val + 2 - 2 = a0.val by omega,
      show b0.val + 2 - 2 = b0.val by omega]
    have hc : (if b0.val + 2 = 2 then (-1 : Int) else 1) = pm (b0 + 1) := by
      rcases bit_cases b0 with rfl | rfl <;> decide
    simp only [hc, sign1, pm_add]
    ac_rfl

private theorem sign3 (a b : Bits) : sign 3 (enc a) (enc b) = pm (twist a b) := by
  rcases a with ⟨a0,a1,a2⟩
  rcases b with ⟨b0,b1,b2⟩
  have lo (x y : F) : enc2 x y < 4 := by
    have := ZMod.val_lt x
    have := ZMod.val_lt y
    unfold enc2
    omega
  have hi (x y : F) : ¬enc2 x y + 4 < 4 := by omega
  have cancel (x y : F) : enc2 x y + 4 - 4 = enc2 x y := by omega
  have comp : (if enc2 b0 b1 + 4 = 4 then (-1 : Int) else 1) = pm (nz2 b0 b1 + 1) := by
    rcases bit_cases b0 with rfl | rfl <;> rcases bit_cases b1 with rfl | rfl <;> decide
  rcases bit_cases a2 with rfl | rfl <;> rcases bit_cases b2 with rfl | rfl
  all_goals
    simp only [enc, show (0 : F).val = 0 by rfl,
      show (1 : F).val = 1 by rfl, mul_zero, mul_one, add_zero]
    rw [sign]
    simp only [show (2 : ℕ)^2 = 4 by rfl, lo, hi, ↓reduceIte, cancel]
  · simpa [twist] using sign2 a0 a1 b0 b1
  · rw [sign2]
    congr 1
    simp only [twist, one_mul, zero_mul, add_zero]
    ring_nf
    simp [CharTwo.two_eq_zero]
  · rw [← pm_nz2, sign2, ← pm_add]
    congr 1
    simp only [twist, nz2, one_mul, zero_mul, add_zero, mul_zero]
    ring
  · rw [comp, sign2, ← pm_add]
    congr 1
    simp only [twist, nz2, one_mul, mul_one]
    ring_nf
    simp [CharTwo.two_eq_zero]

private theorem enc_lt (a : Bits) : enc a < 8 := by
  have := ZMod.val_lt a.1
  have := ZMod.val_lt a.2.1
  have := ZMod.val_lt a.2.2
  unfold enc enc2
  omega

private theorem twist_self (a : Bits) :
    twist a a = nz2 a.1 a.2.1 + a.2.2 + nz2 a.1 a.2.1 * a.2.2 := by
  have sq (x : F) : x ^ 2 = x := by
    rcases bit_cases x with rfl | rfl <;> decide
  simp only [twist, nz2]
  ring_nf
  simp only [sq, show (3 : F) = 1 by decide]
  ring

private theorem pm_diagonal (a : Bits) : pm (twist a a) = if enc a = 0 then 1 else -1 := by
  rw [twist_self]
  rcases a with ⟨a0,a1,a2⟩
  rcases bit_cases a2 with h | h
  · simp only [h, mul_zero, add_zero, enc, show (0 : F).val = 0 by rfl]
    exact pm_nz2 _ _
  · simp only [h, mul_one, enc, show (1 : F).val = 1 by rfl]
    rw [add_comm (nz2 a0 a1) 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp [pm]

private theorem paired_sign (a b p : Bits) :
    let r := a + b + p
    sign 4 (enc a) (enc p) * sign 4 (8 + enc b) (enc p) *
      sign 4 (8 + enc b) (8 + enc r) * sign 4 (enc a) (8 + enc r) =
      pm (1 + det p a b) := by
  dsimp only
  let r := a + b + p
  change sign 4 (enc a) (enc p) * sign 4 (8 + enc b) (enc p) *
      sign 4 (8 + enc b) (8 + enc r) * sign 4 (enc a) (8 + enc r) = _
  have hi (x : Bits) : ¬8 + enc x < 8 := by omega
  have canon (x : Bits) : 8 + enc x - 8 = enc x := by omega
  have comp : (if 8 + enc r = 8 then (-1 : Int) else 1) = pm (1 + twist r r) := by
    rw [pm_add, pm_diagonal]
    have he : (8 + enc r = 8) ↔ enc r = 0 := by omega
    simp only [he]
    split <;> decide
  have unfold4 (x y : ℕ) : sign 4 x y =
      if x < 8 then
        if y < 8 then sign 3 x y else sign 3 (y-8) x
      else if y < 8 then (if y = 0 then 1 else -1) * sign 3 (x-8) y
      else (if y = 8 then -1 else 1) * sign 3 (y-8) (x-8) := rfl
  simp only [unfold4, enc_lt, hi, ↓reduceIte, canon, comp,
    ← pm_diagonal, sign3, ← pm_add]
  apply congrArg pm
  rw [← paired_exponent a b p]
  dsimp only [r]
  abel

private theorem det_add (a b p q : Bits) : det (p + q) a b = det p a b + det q a b := by
  simp only [det, Prod.fst_add, Prod.snd_add]
  ring

private theorem det_nonzero {a b : Bits} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ p, det p a b = 1 := by
  by_contra! h
  have hzero (p) : det p a b = 0 := (bit_cases _).resolve_right (h p)
  rcases a with ⟨a0,a1,a2⟩
  rcases b with ⟨b0,b1,b2⟩
  have e01 := hzero (0,0,1)
  have e02 := hzero (0,1,0)
  have e12 := hzero (1,0,0)
  simp [det] at e01 e02 e12
  have prodEq {x y : F} (e : x + y = 0) : x = y := by
    have := congrArg (fun z => z + y) e
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  have allzero (x y z : F) (hx : x = 0) (hy : y = 0) (hz : z = 0) :
      (x,y,z) = (0 : Bits) := by simp [hx, hy, hz]
  rcases bit_cases a0 with h0 | h0
  · rcases bit_cases a1 with h1 | h1
    · have h2 := (bit_cases a2).resolve_left (fun h2 => ha (allzero _ _ _ h0 h1 h2))
      simp [h0,h1,h2] at e01 e02 e12
      rcases bit_cases b2 with g2 | g2
      · exact hb (allzero _ _ _ e02 e12 g2)
      · exact hab (by simp [h0,h1,h2,e02,e12,g2])
    · simp [h0,h1] at e01 e02 e12
      have e := prodEq e12
      rcases bit_cases b1 with g1 | g1
      · simp [g1] at e
        exact hb (allzero _ _ _ e01 g1 e)
      · simp [g1] at e
        exact hab (by simp [h0,h1,e01,g1,e])
  · simp [h0] at e01 e02 e12
    have e := prodEq e01
    have f := prodEq e02
    rcases bit_cases b0 with g0 | g0
    · simp [g0] at e f
      exact hb (allzero _ _ _ g0 e f)
    · simp [g0] at e f
      exact hab (by simp [h0,g0,e,f])

private theorem det_zero_fiber (a b : Bits) :
    (Finset.univ.filter fun p : Bits => det p a b = 0).card =
      if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then 4 else 8 := by
  classical
  let S := Finset.univ.filter fun p : Bits => det p a b = 0
  let T := Finset.univ.filter fun p : Bits => det p a b = 1
  change S.card = _
  have htotal : Fintype.card Bits = 8 := by simp
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
  · obtain ⟨v,hv⟩ := det_nonzero h.1 h.2.1 h.2.2
    let e : Bits ↪ Bits := ⟨(· + v), fun _ _ he => add_right_cancel he⟩
    have hmap : S.map e = T := by
      ext p
      simp only [S, T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x,hx,rfl⟩
        change det (x + v) a b = 1
        rw [det_add, hx, hv, zero_add]
      · intro hp
        refine ⟨p + v, ?_, ?_⟩
        · rw [det_add, hp, hv, CharTwo.add_self_eq_zero]
        · change p + v + v = p
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have eqcard : S.card = T.card := by rw [← hmap, Finset.card_map]
    have hc : T = Finset.univ \ S := by
      ext p
      have hbit := bit_cases (det p a b)
      rcases hbit with e0 | e1
      · simp [S,T,e0]
      · simp [S,T,e1]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [← hc, Finset.card_univ, htotal, ← eqcard] at hsum
    simpa [h] using (show S.card = 4 by omega)
  · have hz (p : Bits) : det p a b = 0 := by
      by_cases ha : a = 0
      · simp [ha, det]
      by_cases hb : b = 0
      · simp [hb, det]
      have hab : a = b := not_ne_iff.mp (fun e => h ⟨ha,hb,e⟩)
      subst b
      simp only [det]
      ring_nf
      simp [CharTwo.two_eq_zero]
    have he : S = Finset.univ := by ext p; simp [S,hz]
    rw [he, Finset.card_univ, htotal]
    simp [h]

private def bitBool (a : F) : Bool := decide (a = 1)

private theorem bitBool_toNat (a : F) : (bitBool a).toNat = a.val := by
  rcases bit_cases a with rfl | rfl <;> rfl

private theorem bitBool_add (a b : F) : bitBool (a + b) = (bitBool a ^^ bitBool b) := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> rfl

private def encBV (a : Bits) : BitVec 3 :=
  .cons (bitBool a.2.2) (.cons (bitBool a.2.1) (.ofBool (bitBool a.1)))

private theorem encBV_toNat (a : Bits) : (encBV a).toNat = enc a := by
  simp only [encBV, BitVec.toNat_cons', BitVec.toNat_ofBool, Nat.shiftLeft_eq,
    bitBool_toNat, enc, enc2]
  omega

private theorem encBV_add (a b : Bits) : encBV (a + b) = (encBV a ^^^ encBV b) := by
  simp [encBV, bitBool_add]

private theorem enc_injective : Function.Injective enc := by
  rintro ⟨a0,a1,a2⟩ ⟨b0,b1,b2⟩ he
  have h0 := ZMod.val_lt a0
  have h1 := ZMod.val_lt a1
  have h0' := ZMod.val_lt b0
  have h1' := ZMod.val_lt b1
  change a0.val + 2*a1.val + 4*a2.val = b0.val + 2*b1.val + 4*b2.val at he
  have e0 : a0.val = b0.val := by omega
  have e1 : a1.val = b1.val := by omega
  have e2 : a2.val = b2.val := by omega
  exact Prod.ext (ZMod.val_injective 2 e0)
    (Prod.ext (ZMod.val_injective 2 e1) (ZMod.val_injective 2 e2))

private noncomputable def encEquiv : Bits ≃ CayleyDicksonRank.Index 3 :=
  Equiv.ofBijective (fun a => ⟨enc a, enc_lt a⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨fun _ _ h => enc_injective (congrArg Fin.val h), ?_⟩
    simp)

private theorem encode_pair {n : ℕ} {A : Type} [Add A] (e : A ≃ Index n)
    (code : A → BitVec n) (hval : ∀ x, BitVec.ofFin (e x) = code x)
    (hadd : ∀ x y, code (x+y) = code x ^^^ code y) (a b p : A) :
    partner (low (e a)) (high (e b)) (low (e p)) = high (e (a+b+p)) := by
  rw [partner_low]
  congr 1
  apply congrArg BitVec.toFin
  change BitVec.ofFin (e a) ^^^ (BitVec.ofFin (e b) ^^^ BitVec.ofFin (e p)) =
    BitVec.ofFin (e (a+b+p))
  simp [hval, hadd, BitVec.xor_assoc]

private abbrev TwoBits := F × F

private def enc2Pair (a : TwoBits) := enc2 a.1 a.2

private def pad (a : TwoBits) : Bits := (a.1,a.2,0)

private theorem paired_sign2 (a b p : TwoBits) :
    let r := a+b+p
    sign 3 (enc2Pair a) (enc2Pair p) * sign 3 (4 + enc2Pair b) (enc2Pair p) *
      sign 3 (4 + enc2Pair b) (4 + enc2Pair r) * sign 3 (enc2Pair a) (4 + enc2Pair r) =
      -1 := by
  dsimp only
  let r := a+b+p
  change sign 3 (enc2Pair a) (enc2Pair p) * sign 3 (4 + enc2Pair b) (enc2Pair p) *
      sign 3 (4 + enc2Pair b) (4 + enc2Pair r) * sign 3 (enc2Pair a) (4 + enc2Pair r) = _
  have lo (x : TwoBits) : enc2Pair x < 4 := by
    have := ZMod.val_lt x.1
    have := ZMod.val_lt x.2
    unfold enc2Pair enc2
    omega
  have hi (x : TwoBits) : ¬4 + enc2Pair x < 4 := by omega
  have canon (x : TwoBits) : 4 + enc2Pair x - 4 = enc2Pair x := by omega
  have unfold3 (x y : ℕ) : sign 3 x y =
      if x < 4 then
        if y < 4 then sign 2 x y else sign 2 (y-4) x
      else if y < 4 then (if y = 0 then 1 else -1) * sign 2 (x-4) y
      else (if y = 4 then -1 else 1) * sign 2 (y-4) (x-4) := rfl
  have sz (x : TwoBits) : enc (pad x) = enc2Pair x := by simp [pad, enc, enc2Pair]
  have ds (x : TwoBits) : (if enc2Pair x = 0 then (1 : Int) else -1) =
      pm (twist (pad x) (pad x)) := by rw [pm_diagonal, sz]
  have comp : (if 4 + enc2Pair r = 4 then (-1 : Int) else 1) =
      pm (1 + twist (pad r) (pad r)) := by
    rw [pm_add, pm_diagonal, sz]
    simp only [show (4 + enc2Pair r = 4) ↔ enc2Pair r = 0 by omega]
    split <;> decide
  have tw (x y : TwoBits) : sign 2 (enc2Pair x) (enc2Pair y) = pm (twist (pad x) (pad y)) := by
    simpa [twist, pad, enc2Pair] using sign2 x.1 x.2 y.1 y.2
  simp only [unfold3, lo, hi, ↓reduceIte, canon, ds, comp, tw, ← pm_add]
  have ph : pad (a+b+p) = pad a + pad b + pad p := by simp [pad]
  have hh := paired_exponent (pad a) (pad b) (pad p)
  dsimp only at hh
  rw [← ph] at hh
  have hdet : det (pad p) (pad a) (pad b) = 0 := by simp [det, pad]
  rw [hdet, add_zero] at hh
  have hfinal : pm (1 : F) = -1 := rfl
  rw [← hfinal]
  apply congrArg pm
  dsimp only [r]
  convert hh using 1
  abel

private def encBV2 (a : TwoBits) : BitVec 2 := .cons (bitBool a.2) (.ofBool (bitBool a.1))

private theorem encBV2_toNat (a : TwoBits) : (encBV2 a).toNat = enc2Pair a := by
  simp only [encBV2, BitVec.toNat_cons', BitVec.toNat_ofBool, Nat.shiftLeft_eq,
    bitBool_toNat, enc2Pair, enc2]
  omega

private theorem encBV2_add (a b : TwoBits) : encBV2 (a + b) = (encBV2 a ^^^ encBV2 b) := by
  simp [encBV2, bitBool_add]

private noncomputable def encEquiv2 : TwoBits ≃ CayleyDicksonRank.Index 2 :=
  Equiv.ofBijective (fun a => ⟨enc2Pair a, by
    have := ZMod.val_lt a.1
    have := ZMod.val_lt a.2
    unfold enc2Pair enc2
    omega⟩) (by
      apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_, by simp⟩
      rintro ⟨a0,a1⟩ ⟨b0,b1⟩ he
      have ha := ZMod.val_lt a0
      have hb := ZMod.val_lt b0
      have h := congrArg Fin.val he
      change a0.val + 2*a1.val = b0.val + 2*b1.val at h
      have e0 : a0.val = b0.val := by omega
      have e1 : a1.val = b1.val := by omega
      exact Prod.ext (ZMod.val_injective 2 e0) (ZMod.val_injective 2 e1))


end CDParity

private theorem paired_dot_zero_iff {n : Nat} (a b k : Index n) (hab : a ≠ b) :
    let p := partner a b k
    dot a b k p = 0 ↔
      sign n a.val k.val * sign n b.val k.val * sign n b.val p.val * sign n a.val p.val = -1 :=
  by
    dsimp only
    rw [pair_dot a b k hab]
    rcases sign_unit n a.val k.val with h₁ | h₁ <;>
      rcases sign_unit n b.val k.val with h₂ | h₂ <;>
      rcases sign_unit n b.val (partner a b k).val with h₃ | h₃ <;>
      rcases sign_unit n a.val (partner a b k).val with h₄ | h₄ <;>
      norm_num [h₁,h₂,h₃,h₄]

open CDParity in
private theorem oct_dot_zero (i j k : Index 2) :
    dot (low i) (high j) (low k) (partner (low i) (high j) (low k)) = 0 := by
  obtain ⟨a,rfl⟩ := encEquiv2.surjective i
  obtain ⟨b,rfl⟩ := encEquiv2.surjective j
  obtain ⟨p,rfl⟩ := encEquiv2.surjective k
  apply (paired_dot_zero_iff _ _ _ (low_ne_high _ _)).2
  rw [encode_pair encEquiv2 encBV2 (fun x => BitVec.eq_of_toNat_eq (encBV2_toNat x).symm)
    encBV2_add]
  exact paired_sign2 a b p

private theorem card_oct (i j : Index 2) : (retained (low i) (high j)).card = 8 := by
  rw [card_retained]
  simp [oct_dot_zero]

open CDParity in
private theorem sed_dot_zero (a b p : Bits) :
    dot (low (encEquiv a)) (high (encEquiv b)) (low (encEquiv p))
      (partner (low (encEquiv a)) (high (encEquiv b)) (low (encEquiv p))) = 0 ↔
    det p a b = 0 := by
  apply Iff.trans (paired_dot_zero_iff (low (encEquiv a)) (high (encEquiv b))
    (low (encEquiv p)) (low_ne_high _ _))
  rw [encode_pair encEquiv encBV (fun x => BitVec.eq_of_toNat_eq (encBV_toNat x).symm)
    encBV_add]
  change sign 4 (enc a) (enc p) * sign 4 (8 + enc b) (enc p) *
      sign 4 (8 + enc b) (8 + enc (a+b+p)) * sign 4 (enc a) (8 + enc (a+b+p)) = -1 ↔
    det p a b = 0
  rw [paired_sign]
  rcases bit_cases (det p a b) with h | h <;> simp [h, pm, CharTwo.add_self_eq_zero]

open CDParity in
private theorem card_sed (i j : Index 3) :
    (retained (low i) (high j)).card = if exceptional i j then 12 else 16 := by
  obtain ⟨a,rfl⟩ := encEquiv.surjective i
  obtain ⟨b,rfl⟩ := encEquiv.surjective j
  rw [card_retained]
  let S := Finset.univ.filter fun p : Bits => det p a b = 0
  have hs : S.map encEquiv.toEmbedding = Finset.univ.filter (fun k : Index 3 =>
      dot (low (encEquiv a)) (high (encEquiv b)) (low k)
        (partner (low (encEquiv a)) (high (encEquiv b)) (low k)) = 0) := by
    ext k
    obtain ⟨p,rfl⟩ := encEquiv.surjective k
    simp [S, sed_dot_zero]
  rw [← hs, Finset.card_map, det_zero_fiber]
  have hzero : encEquiv 0 = 0 := by
    apply Fin.ext
    rfl
  have haux (p : Bits) : encEquiv p = 0 ↔ p = 0 := by
    rw [← hzero, encEquiv.apply_eq_iff_eq]
  have hn : exceptional (encEquiv a) (encEquiv b) = true ↔
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
    simp [exceptional, haux]
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
  · simp [hn.mpr h, h]
  · have hf : exceptional (encEquiv a) (encEquiv b) = false :=
      Bool.eq_false_of_not_eq_true (h ∘ hn.mp)
    simp [hf, h]

theorem octonion_rank (i j : Index 2) : (left (low i) (high j)).rank = 8 := by
  obtain ⟨hDot, hRecover⟩ := sparse_pair_geometry _ _ (low_ne_high i j)
  exact (rank_certificate _ _ hDot hRecover).trans (card_oct i j)

theorem sedenion_rank (i j : Index 3) :
    (left (low i) (high j)).rank = if exceptional i j then 12 else 16 := by
  obtain ⟨hDot, hRecover⟩ := sparse_pair_geometry _ _ (low_ne_high i j)
  exact (rank_certificate _ _ hDot hRecover).trans (card_sed i j)

private theorem sedenion_count :
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2)).card = 42 ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => !exceptional ij.1 ij.2)).card = 22 := by
  let nonzero : Finset (Index 3) := Finset.univ.erase 0
  have nonzero_card : nonzero.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  let predicate (ij : Index 3 × Index 3) := exceptional ij.1 ij.2 = true
  have filter_eq : Finset.univ.filter predicate = nonzero.offDiag := by
    ext ij
    simp [predicate, exceptional, nonzero, Finset.mem_offDiag]
  have hex : (Finset.univ.filter predicate).card = 42 := by
    rw [filter_eq, Finset.offDiag_card, nonzero_card]
  refine ⟨hex, ?_⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) predicate
  rw [hex, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
  change 42 + (Finset.univ.filter (fun ij => ¬ predicate ij)).card = 64 at hpart
  have hrest : (Finset.univ.filter (fun ij => ¬ predicate ij)).card = 22 := by omega
  simpa [predicate] using hrest

private theorem sedenion_nullity (i j : Index 3) :
    Module.finrank ℚ (LinearMap.ker (left (low i) (high j)).mulVecLin) =
      if exceptional i j then 4 else 0 := by
  have h := (left (low i) (high j)).mulVecLin.finrank_range_add_finrank_ker
  change (left (low i) (high j)).rank + _ = _ at h
  rw [sedenion_rank, Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_fin] at h
  cases he : exceptional i j <;> simp_all
  omega

private theorem discarded_column_kernel {n : Nat} (a b k : Index n) (hab : a ≠ b)
    (hk : keep a b k = false) :
    multiply (axis a + axis b) ((scale a b k : ℚ) • axis (partner a b k) - axis k) = 0 := by
  have haxis (j : Index n) : axis j = Pi.single j (1 : ℚ) := by
    ext r
    simp [axis, Pi.single_apply]
  rw [← left_is_multiply, haxis, haxis, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  funext r
  apply sub_eq_zero.mpr
  have h := ((sparse_pair_geometry a b hab).2 r k).2
  simp only [coefficient, target, hk, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, left]
  exact_mod_cast h.symm

private theorem tensor_rank
    {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module ℚ M] [Module ℚ N] [Module ℚ P] [Module ℚ Q]
    (f : M →ₗ[ℚ] P) (g : N →ₗ[ℚ] Q) :
    Module.finrank ℚ (LinearMap.range (TensorProduct.map f g)) =
      Module.finrank ℚ (LinearMap.range f) * Module.finrank ℚ (LinearMap.range g) := by
  let A := LinearMap.range f
  let B := LinearMap.range g
  obtain ⟨r, hr⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  obtain ⟨s, hs⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  have hi : Function.Injective (TensorProduct.mapIncl A B) := by
    apply Function.LeftInverse.injective (g := TensorProduct.map r s)
    intro z
    change (TensorProduct.map r s) ((TensorProduct.map A.subtype B.subtype) z) = z
    rw [TensorProduct.map_map r s A.subtype B.subtype, hr, hs, TensorProduct.map_id]
    rfl
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj hi, Module.finrank_tensorProduct]

private theorem tensor_cube_rank (i j : Index 3) :
    let f := (left (low i) (high j)).mulVecLin
    Module.finrank ℚ (LinearMap.range (TensorProduct.map (TensorProduct.map f f) f)) =
      (if exceptional i j then 1728 else 4096) := by
  dsimp only
  rw [tensor_rank, tensor_rank]
  change (left (low i) (high j)).rank * (left (low i) (high j)).rank *
    (left (low i) (high j)).rank = (if exceptional i j then 1728 else 4096)
  rw [sedenion_rank]
  split <;> rfl

private theorem tensor_cube_nullity (i j : Index 3) :
    let f := (left (low i) (high j)).mulVecLin
    Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f)) =
      (if exceptional i j then 2368 else 0) := by
  dsimp only
  let V := Index 4 → ℚ
  let T := (V ⊗[ℚ] V) ⊗[ℚ] V
  have dimension : Module.finrank ℚ T = 4096 := by
    norm_num [T, V, Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card]
  have : Module.Finite ℚ T := Module.finite_of_finrank_eq_succ (n := 4095) dimension
  let f : V →ₗ[ℚ] V := (left (low i) (high j)).mulVecLin
  let triple : T →ₗ[ℚ] T := TensorProduct.map (TensorProduct.map f f) f
  change Module.finrank ℚ triple.ker = _
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℚ) (V := T) (V₂ := T) triple
  have hr : Module.finrank ℚ triple.range = _ := tensor_cube_rank i j
  rw [hr, dimension] at h
  cases hcase : exceptional i j <;> simp only [hcase, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    omega

/-- Rank, nullity, signed zero product and tensor rank in the sixteen-dimensional
doubling. The indices 0 and the equal-index pairs are the full-rank cases. -/
theorem sedenion_statistics :
    (∀ i j : Index 3,
      let f := (left (low i) (high j)).mulVecLin
      Module.finrank ℚ (LinearMap.ker f) = (if exceptional i j then 4 else 0) ∧
      Module.finrank ℚ (LinearMap.range (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 1728 else 4096) ∧
      Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 2368 else 0)) ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2 = true)).card = 42 ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => !exceptional ij.1 ij.2 = true)).card = 22 ∧
    multiply (axis (1 : Index 4) + axis 10) (axis 4 - axis 15) = 0 := by
  refine ⟨fun i j => ⟨sedenion_nullity i j, tensor_cube_rank i j, tensor_cube_nullity i j⟩,
    sedenion_count.1, sedenion_count.2, ?_⟩
  have h := discarded_column_kernel (1 : Index 4) 10 15 (by decide) rfl
  simpa only [show partner (1 : Index 4) 10 15 = 4 by rfl,
    show (scale (1 : Index 4) 10 15 : ℚ) = 1 by rfl, one_smul] using h

end CayleyDicksonRank
