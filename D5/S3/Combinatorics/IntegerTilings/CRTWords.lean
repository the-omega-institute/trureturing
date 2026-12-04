/- GID: D5/S3/Combinatorics/IntegerTilings/CRTWords
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/CRTWords
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Identify common-prefix lengths of CRT digit strings with prime-power difference depths. -/
import D5.S3.Combinatorics.IntegerTilings.TilingChineseRemainder
import D5.S3.Combinatorics.IntegerTilings.DigitDeletion
import Mathlib.Logic.Equiv.Fin.Basic

namespace BKT

open DigitDeletion

def digit (p x i : ℕ) : ℕ := x / p ^ i % p

private theorem digit_mod (p x n i : ℕ) (hi : i < n) :
    digit p (x % p ^ n) i = digit p x i := by
  have hd : p ^ (i + 1) ∣ p ^ n := pow_dvd_pow p (by omega)
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, Nat.mod_mod_of_dvd _ hd,
    pow_succ, Nat.mod_mul_right_div_self]

theorem lowDigits_iff (p x y n : ℕ) :
    (∀ i < n, digit p x i = digit p y i) ↔ x % p ^ n = y % p ^ n := by
  constructor
  · induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      intro h
      have hl := ih fun i hi => h i (by omega)
      have hh := h n (Nat.lt_succ_self _)
      have splitMod (z : ℕ) :
          z % p ^ (n + 1) = z % p ^ n + p ^ n * digit p z n := by
        conv_lhs => rw [← Nat.mod_add_div (z % p ^ (n + 1)) (p ^ n)]
        simp [pow_succ, Nat.mod_mul_right_div_self, digit]
      rw [splitMod x, splitMod y, hl, hh]
  · intro h i hi
    rw [← digit_mod p x n i hi, ← digit_mod p y n i hi, h]

/-- The least-significant-first base-`p` digits of a residue. -/
def digits (p : ℕ) (hp : 0 < p) (n : ℕ) (x : Fin (p ^ n)) (i : Fin n) : Fin p :=
  ⟨digit p x.val i.val, Nat.mod_lt _ hp⟩

noncomputable def digitsEquiv (p : ℕ) (hp : 0 < p) (n : ℕ) :
    Fin (p ^ n) ≃ (Fin n → Fin p) :=
  Equiv.ofBijective (digits p hp n) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y h => Fin.ext (by
      have hmod := (lowDigits_iff p x.val y.val n).mp fun i hi =>
        congrArg Fin.val (congrFun h ⟨i, hi⟩)
      simpa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hmod),
    by simp⟩

theorem prefix_ge_iff (p : ℕ) (hp : 0 < p) {n d : ℕ} (hd : d ≤ n)
    (x y : Fin (p ^ n)) :
    d ≤ commonPrefixLength (digits p hp n x) (digits p hp n y) ↔
      x.val % p ^ d = y.val % p ^ d := by
  rw [← lowDigits_iff]
  have h := commonPrefixLength_eq_iff.mp (rfl :
    commonPrefixLength (digits p hp n x) (digits p hp n y) = _)
  refine ⟨fun hle i hi => congrArg Fin.val (h.2.1 ⟨i, hi.trans_le hd⟩ (hi.trans_le hle)), ?_⟩
  intro he
  by_contra! hlt
  let i : Fin n := ⟨_, hlt.trans_le hd⟩
  exact h.2.2 i rfl (Fin.ext (he i.val hlt))

def divisorLabel {N : ℕ} (z : ZMod N) (p : ℕ) : ℕ :=
  (BKTCyclic.differenceGcd z).factorization p

private theorem finEquiv_val {m : ℕ} [NeZero m] (z : ZMod m) :
    ((ZMod.finEquiv m).symm z).val = z.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

private theorem prefix_ge_iff_dvd {N : ℕ} (hN : N ≠ 0) (p : N.primeFactors)
    {d : ℕ} (hd : d ≤ N.factorization p) (x y : ZMod N) :
    let hp := (Nat.prime_of_mem_primeFactors p.property)
    let n := N.factorization p
    letI : NeZero ((p : ℕ) ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    d ≤ commonPrefixLength
        (digits p hp.pos n ((ZMod.finEquiv _).symm (ZMod.equivPi N hN x p)))
        (digits p hp.pos n ((ZMod.finEquiv _).symm (ZMod.equivPi N hN y p))) ↔
      (p : ℕ) ^ d ∣ BKTCyclic.differenceGcd (x - y) := by
  dsimp only
  let hp := Nat.prime_of_mem_primeFactors p.property
  let : NeZero N := ⟨hN⟩
  let : NeZero ((p : ℕ) ^ N.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [prefix_ge_iff _ _ hd]
  have hpow : (p : ℕ) ^ d ∣ (p : ℕ) ^ N.factorization p := pow_dvd_pow _ hd
  have hmod : (p : ℕ) ^ d ∣ N := hpow.trans (Nat.ordProj_dvd N p)
  have hcoord (z : ZMod N) :
      ((ZMod.finEquiv _).symm (ZMod.equivPi N hN z p)).val % (p : ℕ) ^ d =
        z.val % (p : ℕ) ^ d := by
    rw [finEquiv_val, BKTCyclic.prime_power_coordinate, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.val_natCast, Nat.mod_mod_of_dvd _ hpow]
  rw [hcoord, hcoord, BKTCyclic.differenceGcd, Nat.dvd_gcd_iff, and_iff_left hmod]
  change Nat.ModEq ((p : ℕ) ^ d) x.val y.val ↔ _
  let red := ZMod.castHom hmod (ZMod ((p : ℕ) ^ d))
  have valRed (z : ZMod N) : red z = (z.val : ZMod ((p : ℕ) ^ d)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [← ZMod.natCast_eq_natCast_iff, ← valRed, ← valRed, ← sub_eq_zero, ← map_sub,
    valRed, ZMod.natCast_eq_zero_iff]

noncomputable def crtWords {N : ℕ} (hN : N ≠ 0) :
    ZMod N ≃ ((p : N.primeFactors) → Fin (N.factorization p) → Fin (p : ℕ)) :=
  (ZMod.equivPi N hN).toEquiv.trans (Equiv.piCongrRight fun p =>
    let hp := Nat.prime_of_mem_primeFactors p.property
    letI : NeZero ((p : ℕ) ^ N.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (ZMod.finEquiv _).toEquiv.symm.trans (digitsEquiv p hp.pos _))

theorem crtWords_prefix {N : ℕ} (hN : N ≠ 0) (x y : ZMod N) (p : N.primeFactors) :
    commonPrefixLength (crtWords hN x p) (crtWords hN y p) = divisorLabel (x - y) p := by
  have hpos := Nat.gcd_pos_of_pos_right (x - y).val (Nat.pos_of_ne_zero hN)
  have hle : divisorLabel (x - y) p ≤ N.factorization p :=
    (Nat.factorization_le_iff_dvd hpos.ne' hN).mpr (Nat.gcd_dvd_right ..) p
  have hprefix : commonPrefixLength (crtWords hN x p) (crtWords hN y p) ≤ N.factorization p :=
    (commonPrefixLength_eq_iff.mp rfl).1
  have test (d : ℕ) (hd : d ≤ N.factorization p) :
      d ≤ commonPrefixLength (crtWords hN x p) (crtWords hN y p) ↔ d ≤ divisorLabel (x - y) p :=
    (prefix_ge_iff_dvd hN p hd x y).trans
      ((Nat.prime_of_mem_primeFactors p.property).pow_dvd_iff_le_factorization hpos.ne')
  exact le_antisymm ((test _ hprefix).mp le_rfl) ((test _ hle).mpr le_rfl)

end BKT
