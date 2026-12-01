/- GID: D5/S3/Combinatorics/Permutation/GravelPanarioThomsonEvenComposition
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/GravelPanarioThomsonEvenComposition
   mirror-E: none(waiver:theorem-has-no-separate-numeric-evidence)
   anchors: []
   utility: none
   digest: The prescribed residue composition in even dimension has multiple cycles. -/

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.AdjoinRoot

/-!
# Even-dimensional compositions of Gravel, Panario, and Thomson

The result addresses Conjecture 1 of *Unicyclic strong permutations*,
arXiv:1809.03551v3, §4.1, with the rounds of §2.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Equiv.Perm Polynomial
open scoped Polynomial
noncomputable section

namespace D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private def square : Equiv.Perm K :=
  Equiv.ofBijective (frobenius K 2)
    (Finite.injective_iff_bijective.mp (RingHom.injective (frobenius K 2)))

private theorem square_pow_apply (k : ℕ) (x : K) : (square ^ k : Equiv.Perm K) x = x ^ 2 ^ k := by
  rw [Equiv.Perm.coe_pow]
  exact iterate_frobenius (R := K) (p := 2) (n := k) (x := x)

private def round (b : K) (k : ℕ) : Equiv.Perm K :=
  square ^ k * Equiv.inv K * Equiv.addRight b

private def composition (b : K) : ℕ → Equiv.Perm K
  | 0 => 1
  | k + 1 => round b k * composition b k

private theorem round_apply {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hc : Fintype.card K = 2 ^ n) (b x : K) :
    round b k x = (x + b) ^ (2 ^ n - 2 ^ k - 1) := by
  classical
  change (square ^ k : Equiv.Perm K) (x + b)⁻¹ = _
  rw [square_pow_apply, inv_pow]
  have he : 2 ^ k < (2 : ℕ) ^ n - 1 := by
    have hk1 : k + 1 ≤ n := by omega
    have hle : (2 : ℕ) ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk1
    have hn2 : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    rw [pow_succ] at hle
    omega
  have hm : (2 : ℕ) ^ k ≠ 0 := by positivity
  generalize hq : (2 : ℕ) ^ n = q at *
  generalize hkpow : (2 : ℕ) ^ k = m at *
  have hPos : q - m - 1 ≠ 0 := by omega
  have hSum : q - m - 1 + m = q - 1 := by omega
  rcases eq_or_ne (x + b) 0 with hy | hy
  · rw [hy, zero_pow hm, inv_zero, zero_pow hPos]
  · let u : Kˣ := Units.mk0 (x + b) hy
    have hu : u ^ (q - 1) = 1 := by
      rw [← hc, ← Fintype.card_units]
      exact pow_card_eq_one
    have hp : (x + b) ^ (q - 1) = 1 :=
      congrArg (fun v : Kˣ => (v : K)) hu
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, hSum, hp]

private theorem sign_at_even_length [DecidableEq K] (b : K) (h : ℕ) :
    sign (composition b (2 * h)) = sign (square ^ h : Equiv.Perm K) := by
  induction h with
  | zero => simp [composition]
  | succ h ih =>
      rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega, composition, composition,
        sign_mul, sign_mul, ih]
      have hr : round b (2 * h + 1) = square * round b (2 * h) := by
        simp only [round, pow_succ', mul_assoc]
      rw [hr, sign_mul, pow_succ', map_mul]
      have hs : sign (round b (2 * h)) * sign (round b (2 * h)) = 1 := by
        simpa only [← pow_two] using Int.units_sq (sign (round b (2 * h)))
      calc
        _ = sign (square : Equiv.Perm K) *
            (sign (round b (2 * h)) * sign (round b (2 * h))) *
            sign (square ^ h : Equiv.Perm K) := by ac_rfl
        _ = _ := by rw [hs, mul_one]

private theorem fixed_card {h : ℕ} (hc : Fintype.card K = 2 ^ (2 * h)) :
    Nat.card (Function.fixedPoints (square ^ h : Equiv.Perm K)) = 2 ^ h := by
  classical
  let S := (iterateFrobenius K 2 h).eqLocusField (RingHom.id K)
  have hmem (x : K) : x ∈ S ↔ x ^ 2 ^ h = x := Iff.rfl
  have e : Function.fixedPoints (square ^ h : Equiv.Perm K) ≃ S :=
    Equiv.subtypeEquivRight fun x => by
      change (square ^ h : Equiv.Perm K) x = x ↔ x ∈ S
      rw [square_pow_apply, hmem]
  let d := (2 : ℕ) ^ h - 1
  have hd : d + 1 = 2 ^ h := by
    have : 0 < (2 : ℕ) ^ h := by positivity
    dsimp [d]
    omega
  let H := (powMonoidHom d : Kˣ →* Kˣ).ker
  have hu (u : Kˣ) : u ∈ H ↔ (u : K) ∈ S := by
    rw [hmem, ← hd, pow_succ]
    change u ∈ (powMonoidHom d : Kˣ →* Kˣ).ker ↔ (u : K) ^ d * u = u
    rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff]
    change (u : K) ^ d = 1 ↔ (u : K) ^ d * u = u
    constructor
    · intro hu
      rw [hu, one_mul]
    · intro hu
      apply mul_right_cancel₀ u.ne_zero
      simpa only [one_mul] using hu
  let eU : Sˣ ≃ H := {
    toFun u :=
      let v := Units.map S.subtype.toMonoidHom u
      ⟨v, (hu v).2 u.val.property⟩
    invFun v :=
      Units.mk0 (⟨(v.val : K), (hu v.val).1 v.property⟩ : S)
        (fun hz => v.val.ne_zero (congrArg Subtype.val hz))
    left_inv u := by apply Units.ext; rfl
    right_inv v := by apply Subtype.ext; apply Units.ext; rfl }
  have hU : Nat.card Kˣ = 2 ^ (2 * h) - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hc]
  have hdvd : d ∣ 2 ^ (2 * h) - 1 := by
    refine ⟨(2 : ℕ) ^ h + 1, ?_⟩
    rw [mul_comm 2 h, pow_mul]
    dsimp [d]
    rw [pow_two, Nat.sub_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hpos : 0 < (2 : ℕ) ^ h := by positivity
    have hle : (2 : ℕ) ^ h ≤ 2 ^ h * 2 ^ h :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  rw [Nat.card_congr e, Nat.card_eq_card_units_add_one, Nat.card_congr eU]
  change Nat.card (powMonoidHom d : Kˣ →* Kˣ).ker + 1 = _
  rw [IsCyclic.card_powMonoidHom_ker, hU, Nat.gcd_eq_right_iff_dvd.mpr hdvd, hd]

private theorem sign_square_half [DecidableEq K] {h : ℕ}
    (hh : 2 ≤ h) (hc : Fintype.card K = 2 ^ (2 * h)) :
    sign (square ^ h : Equiv.Perm K) = 1 := by
  classical
  have hinv : ((square ^ h : Equiv.Perm K) ^ 2) = 1 := by
    rw [← pow_mul, mul_comm h 2]
    ext x
    rw [square_pow_apply, ← hc]
    change x ^ Fintype.card K = x
    by_cases hx : x = 0
    · simp [hx, zero_pow (ne_of_gt Fintype.card_pos)]
    · let u := Units.mk0 x hx
      have hp : u ^ (Fintype.card K - 1) = 1 := by
        rw [← Fintype.card_units]
        exact pow_card_eq_one
      have hp' : x ^ (Fintype.card K - 1) = 1 :=
        congrArg (fun v : Kˣ => (v : K)) hp
      have hcard : 0 < Fintype.card K := Fintype.card_pos
      rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card K by omega), pow_succ, hp', one_mul]
  rw [sign_of_pow_two_eq_one hinv]
  have hf : Fintype.card (Function.fixedPoints (square ^ h : Equiv.Perm K)) = 2 ^ h := by
    rw [← Nat.card_eq_fintype_card]
    exact fixed_card hc
  rw [hc, hf]
  apply Even.neg_one_pow
  have h1 : (4 : ℕ) ∣ (2 : ℕ) ^ h := @pow_dvd_pow ℕ _ 2 h 2 hh
  have h2 : (4 : ℕ) ∣ (2 : ℕ) ^ (2 * h) := @pow_dvd_pow ℕ _ 2 (2 * h) 2 (by omega)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc'⟩ := h2
  exact ⟨c - a, by omega⟩

private theorem not_full_cycle {n : ℕ} (hn : 2 ≤ n) (hev : Even n)
    (hc : Fintype.card K = 2 ^ n) (b : K) :
    ¬ (composition b n).IsCycleOn Set.univ := by
  classical
  obtain ⟨h, rfl⟩ := hev
  rw [← two_mul] at hn hc ⊢
  by_cases hh : h = 1
  · subst h
    intro hcyl
    have hc4 : Fintype.card K = 2 ^ 2 := hc
    have hz : b + b = 0 := by
      rw [← two_mul]
      have ht : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [ht, zero_mul]
    have hfix : composition b 2 b = b := by
      rw [composition, Equiv.Perm.mul_apply, composition, Equiv.Perm.mul_apply, composition]
      change round b 1 (round b 0 b) = b
      rw [round_apply (n := 2) (by decide) (by decide) hc4,
        round_apply (n := 2) (by decide) (by decide) hc4, hz]
      simp
    exact hcyl.apply_ne Set.nontrivial_univ (Set.mem_univ b) hfix
  · have hs := sign_square_half (h := h) (K := K) (by omega) hc
    have hs' : sign (composition b (2 * h)) = 1 := (sign_at_even_length b h).trans hs
    intro hcyl
    have hcycle : (composition b (2 * h)).IsCycle :=
      ⟨b, hcyl.apply_ne Set.nontrivial_univ (Set.mem_univ b),
        fun x _ => hcyl.2 (Set.mem_univ b) (Set.mem_univ x)⟩
    have hsupport : (composition b (2 * h)).support = Finset.univ :=
      Finset.eq_univ_of_forall fun x =>
        mem_support.mpr (hcyl.apply_ne Set.nontrivial_univ (Set.mem_univ x))
    have hcard_even : Even (Fintype.card K) := by
      rw [hc]
      exact even_two.pow_of_ne_zero (by omega)
    have hsign := hcycle.sign
    rw [hsupport, Finset.card_univ, hcard_even.neg_one_pow, hs'] at hsign
    exact (by decide : (1 : ℤˣ) ≠ -1) hsign

end FiniteField

section PolynomialModel

variable {Q : (ZMod 2)[X]}

/-- Coefficient vectors ordered from the constant coefficient upwards. -/
private abbrev Bits (n : ℕ) := Fin n → ZMod 2

private def polynomialOfBits {n : ℕ} (a : Bits n) : (ZMod 2)[X] :=
  ∑ i : Fin n, Polynomial.monomial i (a i)

private theorem monic_of_irreducible (hQ : Irreducible Q) : Q.Monic := by
  change Q.leadingCoeff = 1
  have hne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ.ne_zero
  have hval := ZMod.val_lt Q.leadingCoeff
  have hval0 : Q.leadingCoeff.val ≠ 0 := fun h => hne (by
    simpa [h] using (ZMod.natCast_zmod_val Q.leadingCoeff).symm)
  have hval1 : Q.leadingCoeff.val = 1 := by omega
  simpa [hval1] using (ZMod.natCast_zmod_val Q.leadingCoeff).symm

/-- The canonical degree-bounded representative map into the quotient. -/
private def encode (hQ : Q.Monic) : Bits Q.natDegree ≃ AdjoinRoot Q :=
  (AdjoinRoot.powerBasisAux' hQ).equivFun.toEquiv.symm

private theorem encode_apply (hQ : Q.Monic) (a : Bits Q.natDegree) :
    encode hQ a = AdjoinRoot.mk Q (polynomialOfBits a) := by
  unfold encode AdjoinRoot.powerBasisAux'
  rw [Module.Basis.equivFun_ofEquivFun]
  rfl

private theorem decode_apply (hQ : Q.Monic) (p : (ZMod 2)[X]) (i : Fin Q.natDegree) :
    (encode hQ).symm (AdjoinRoot.mk Q p) i = (p %ₘ Q).coeff i := by
  change (AdjoinRoot.powerBasisAux' hQ).equivFun (AdjoinRoot.mk Q p) i = _
  rw [Module.Basis.equivFun_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]

/-- One round with its remainder taken modulo Q. -/
private def polynomialRound (Q : (ZMod 2)[X]) (b : Bits Q.natDegree) (k : ℕ)
    (a : Bits Q.natDegree) : Bits Q.natDegree :=
  fun i => (((polynomialOfBits a + polynomialOfBits b) ^
    (2 ^ Q.natDegree - 2 ^ k - 1)) %ₘ Q).coeff i

/-- Equation (3) on coefficient vectors. Round zero acts first. -/
def polynomialComposition (Q : (ZMod 2)[X]) (b : Bits Q.natDegree) :
    ℕ → Bits Q.natDegree → Bits Q.natDegree
  | 0 => id
  | k + 1 => polynomialRound Q b k ∘ polynomialComposition Q b k

@[instance_reducible] private def quotientFintype (hQ : Q.Monic) : Fintype (AdjoinRoot Q) :=
  Fintype.ofEquiv _ (encode hQ)

private theorem quotient_card (hQ : Q.Monic) :
    @Fintype.card (AdjoinRoot Q) (quotientFintype hQ) = 2 ^ Q.natDegree := by
  let := quotientFintype hQ
  rw [← Fintype.card_congr (encode hQ), Fintype.card_fun, Fintype.card_fin, ZMod.card]

variable [Fact (Irreducible Q)]

private local instance quotientCharP : CharP (AdjoinRoot Q) 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of Q).injective 2

private theorem encode_round (hQ : Q.Monic) (hn : 2 ≤ Q.natDegree)
    (b a : Bits Q.natDegree) (k : ℕ) (hk : k < Q.natDegree) :
    encode hQ (polynomialRound Q b k a) =
      @round (AdjoinRoot Q) _ (quotientFintype hQ) _ (encode hQ b) k (encode hQ a) := by
  let := quotientFintype hQ
  rw [round_apply hn hk (quotient_card hQ)]
  apply (encode hQ).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  rw [encode_apply, encode_apply, ← map_add, ← map_pow, decode_apply]
  rfl

private theorem encode_composition (hQ : Q.Monic) (hn : 2 ≤ Q.natDegree)
    (b : Bits Q.natDegree) (m : ℕ) (hle : m ≤ Q.natDegree) :
    Function.Semiconj (encode hQ) (polynomialComposition Q b m)
      (@composition (AdjoinRoot Q) _ (quotientFintype hQ) _ (encode hQ b) m) := by
  let := quotientFintype hQ
  induction m with
  | zero => intro a; rfl
  | succ m ih =>
    intro a
    rw [polynomialComposition, Function.comp_apply, encode_round hQ hn b _ m (by omega),
      ih (by omega) a, composition, Equiv.Perm.mul_apply]

omit [Fact (Irreducible Q)] in
private theorem degree_ge_two (hQ : Irreducible Q) (he : Even Q.natDegree) :
    2 ≤ Q.natDegree := by
  have hn := hQ.natDegree_pos
  obtain ⟨h, hh⟩ := he
  omega

/-- A permutation with no forward orbit covering its whole carrier. -/
def IsNonUnicyclicPermutation {A : Type} (f : A → A) : Prop :=
  Function.Bijective f ∧ ¬ ∃ a : A, ∀ c : A, ∃ j : ℕ, f^[j] a = c

/-- The paper's coefficient composition is bijective and no forward orbit visits every vector. -/
theorem result (Q : (ZMod 2)[X]) (hQ : Irreducible Q)
    (he : Even Q.natDegree) (b : Fin Q.natDegree → ZMod 2) :
    IsNonUnicyclicPermutation (polynomialComposition Q b Q.natDegree) := by
  classical
  let : Fact (Irreducible Q) := ⟨hQ⟩
  have hm := monic_of_irreducible hQ
  let := quotientFintype hm
  let s := composition (encode hm b) Q.natDegree
  have hn := degree_ge_two hQ he
  have hconj := encode_composition hm hn b _ le_rfl
  have hperm : polynomialComposition Q b Q.natDegree = (encode hm).symm.permCongr s := by
    funext a
    apply (encode hm).injective
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hconj a
  refine ⟨hperm.symm ▸ (Equiv.bijective _), ?_⟩
  rintro ⟨a, ha⟩
  have horbit (x : AdjoinRoot Q) : s.SameCycle (encode hm a) x := by
    obtain ⟨j, hj⟩ := ha ((encode hm).symm x)
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, ← hconj.iterate_right j, hj, Equiv.apply_symm_apply]
  exact not_full_cycle hn he (quotient_card hm) (encode hm b)
    ⟨s.bijective.bijOn_univ, fun x _ y _ => (horbit x).symm.trans (horbit y)⟩

end PolynomialModel

end D5.S3.Combinatorics.Permutation.GravelPanarioThomsonEvenComposition
