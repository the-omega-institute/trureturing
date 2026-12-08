/- GID: D5/S3/Algebra/EllipticCurves/Klein64SplitCubic
   generality: I
   mirror-B: D5/B/S3/Algebra/EllipticCurves/Klein64SplitCubic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Algebra/EllipticCurves/Klein64SplitCubic.rational_abscissas; instance=D5/S3/Algebra/EllipticCurves/Klein64SplitCubic.finite_signature_certificate
   digest: The split descent and rational abscissas used by the two-output experiment. -/
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Squarefree
import D5.S3.Algebra.EllipticCurves.SelmerGroup
import D5.S3.Algebra.EllipticCurves.MordellWeil
import Mathlib.LinearAlgebra.Lagrange
import D5.S3.Algebra.EllipticCurves.ReductionAtPrime
import D5.S3.Algebra.EllipticCurves.Mathlib.EllipticCurvePoint
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Data.ZMod.Basic

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators

namespace D5.S3.Algebra.EllipticCurves.PrimitiveCubic

private theorem denominator_cube (x y : ℚ) (u v : ℤ)
    (eqn : y ^ 2 = x * (x - u) * (x - v)) :
    y.den ^ 2 = x.den ^ 3 := by
  let a := x.num
  let b : ℤ := x.den
  let rhs := a * (a - u*b) * (a - v*b)
  have bpos : 0 < b := Int.natCast_pos.mpr x.pos
  have bRat : (b : ℚ) ≠ 0 := by exact_mod_cast bpos.ne'
  have reduced : IsCoprime a b := x.isCoprime_num_den
  have reduced_sub (c : ℤ) : IsCoprime (a - c*b) b := by
    rw [sub_eq_add_neg, ← neg_mul]
    exact reduced.add_mul_right_left (-c)
  have primitive : IsCoprime rhs (b ^ 3) :=
    ((reduced.mul_left (reduced_sub u)).mul_left (reduced_sub v)).pow_right
  have primitiveNat : Nat.Coprime rhs.natAbs (b ^ 3).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp primitive
  have xf : (a : ℚ) / b = x := by
    rw [← Rat.divInt_eq_div]
    exact x.num_divInt_den
  have expression : y ^ 2 = (rhs : ℚ) / (b ^ 3 : ℤ) := by
    rw [eqn, ← xf]
    push_cast [rhs]
    field_simp
  have den := congrArg (fun z : ℚ => (z.den : ℤ)) expression
  rw [Rat.den_pow, Rat.den_div_eq_of_coprime (pow_pos bpos 3) primitiveNat] at den
  dsimp [b] at den
  exact_mod_cast den

private theorem denominator_square (x y : ℚ) (u v : ℤ)
    (eqn : y ^ 2 = x * (x - u) * (x - v)) :
    IsSquare x.den := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p _
  have expo := congrArg (fun n : ℕ => n.factorization p) (denominator_cube x y u v eqn)
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at expo
  exact ⟨x.den.factorization p / 2, by omega⟩

/-- Clear the denominators of the split monic cubic using a coprime square denominator. -/
theorem primitive_square_denominator (x y : ℚ) (u v : ℤ)
    (eqn : y ^ 2 = x * (x - u) * (x - v)) :
    ∃ (a z : ℤ) (k : ℕ), 0 < k ∧ IsCoprime a (k : ℤ) ∧
      x = (a : ℚ) / (k : ℚ) ^ 2 ∧
      z ^ 2 = a * (a - u * (k : ℤ) ^ 2) * (a - v * (k : ℤ) ^ 2) := by
  obtain ⟨k, hk⟩ := denominator_square x y u v eqn
  rw [← pow_two] at hk
  have kpos : 0 < k := by
    by_contra! h
    have kz : k = 0 := by omega
    simp [kz, x.den_nz] at hk
  have kn : (k : ℚ) ≠ 0 := by exact_mod_cast kpos.ne'
  have hy : y.den = k ^ 3 := by
    have hc := denominator_cube x y u v eqn
    rw [hk, ← pow_mul] at hc
    have hpow : y.den ^ 2 = (k ^ 3) ^ 2 := by
      rw [hc, ← pow_mul]
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hpow
  have xrepr : x = (x.num : ℚ) / (k : ℚ) ^ 2 := by
    calc
      x = Rat.divInt x.num x.den := x.num_divInt_den.symm
      _ = _ := by rw [Rat.divInt_eq_div, Int.cast_natCast, hk, Nat.cast_pow]
  have yrepr : y = (y.num : ℚ) / (k : ℚ) ^ 3 := by
    calc
      y = Rat.divInt y.num y.den := y.num_divInt_den.symm
      _ = _ := by rw [Rat.divInt_eq_div, Int.cast_natCast, hy, Nat.cast_pow]
  refine ⟨x.num,y.num,k,kpos,?_,xrepr,?_⟩
  · apply (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp
    have h := x.isCoprime_num_den
    simpa only [hk,Nat.cast_pow] using h
  · rw [xrepr,yrepr] at eqn
    field_simp at eqn
    have intEq : ((y.num ^ 2 : ℤ) : ℚ) =
        ((x.num * (x.num - u * (k : ℤ) ^ 2) * (x.num - v * (k : ℤ) ^ 2) : ℤ) : ℚ) := by
      push_cast
      linear_combination eqn
    exact_mod_cast intEq

end D5.S3.Algebra.EllipticCurves.PrimitiveCubic

namespace D5.S3.Algebra.EllipticCurves.PrimitiveClasses

private theorem prime_dvd_of_exponent_pos {p n : ℕ} (h : 0 < n.factorization p) :
    p.Prime ∧ p ∣ n := by
  have z := mt (Nat.factorization_eq_zero_iff n p).mpr h.ne'
  push Not at z
  exact ⟨z.1,z.2.1⟩

/-- Odd prime powers in the first factor must occur in at least one of the other factors. -/
private theorem shared_prime_of_square_product
    {p : ℕ} {a b c z : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eqn : z ^ 2 = a*b*c) (odd : Odd (a.natAbs.factorization p)) :
    p ∣ b.natAbs ∨ p ∣ c.natAbs := by
  by_contra! h
  have an := Int.natAbs_ne_zero.mpr ha
  have bn := Int.natAbs_ne_zero.mpr hb
  have cn := Int.natAbs_ne_zero.mpr hc
  have squareEq : z.natAbs ^ 2 = a.natAbs * b.natAbs * c.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs eqn
  have exponent := congrArg (fun n : ℕ => n.factorization p) squareEq
  simp only [Nat.factorization_pow, Nat.factorization_mul an bn,
    Nat.factorization_mul (Nat.mul_ne_zero an bn) cn, Finsupp.add_apply, Finsupp.smul_apply,
    nsmul_eq_mul, Nat.factorization_eq_zero_of_not_dvd h.1, Nat.factorization_eq_zero_of_not_dvd h.2,
    add_zero] at exponent
  obtain ⟨q,hq⟩ := odd
  omega

private theorem root_difference_multiple {a k u : ℤ} {p : ℕ} (prime : p.Prime)
    (primitive : IsCoprime a k) (dividesA : p ∣ a.natAbs)
    (dividesShift : p ∣ (a-u*k^2).natAbs) :
    (p : ℤ) ∣ u := by
  have ia : (p : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using dividesA)
  have ib : (p : ℤ) ∣ a-u*k^2 := Int.natAbs_dvd_natAbs.mp (by simpa using dividesShift)
  have prod : (p : ℤ) ∣ u*k^2 := by
    convert dvd_sub ia ib using 1
    ring
  have hk : ¬(p : ℤ) ∣ k := by
    intro d
    have unit : IsUnit (p : ℤ) := primitive.isUnit_of_dvd' ia d
    have ab : ((p : ℤ).natAbs) = 1 := Int.isUnit_iff_natAbs_eq.mp unit
    exact prime.ne_one (by simpa using ab)
  have pc : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime)
  exact (pc.dvd_mul.mp prod).resolve_right (fun d => hk (pc.dvd_of_dvd_pow d))

/-- The signed squarefree part of an integral first factor is supported on the root differences. -/
theorem square_class_first_dvd {a k u v z e d : ℤ} (primitive : IsCoprime a k)
    (ha : a ≠ 0) (hb : a-u*k^2 ≠ 0) (hc : a-v*k^2 ≠ 0)
    (eqn : z ^ 2 = a*(a-u*k^2)*(a-v*k^2)) (classEq : e^2*d = a)
    (sqfree : Squarefree d) :
    d.natAbs ∣ (u*v).natAbs := by
  by_cases dz : (u*v).natAbs = 0
  · simp [dz]
  have dpos := (Int.squarefree_natAbs.mpr sqfree).ne_zero
  have en : e ≠ 0 := by
    intro h
    simp [h] at classEq
    exact ha classEq.symm
  have exponentEq : e.natAbs ^ 2 * d.natAbs = a.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs classEq
  apply (Nat.factorization_le_iff_dvd dpos dz).mp
  rw [Finsupp.le_def]
  intro p
  by_cases h : d.natAbs.factorization p = 0
  · simp [h]
  have p1 : d.natAbs.factorization p = 1 := by
    have le := (Int.squarefree_natAbs.mpr sqfree).natFactorization_le_one p
    omega
  have expo := congrArg (fun n : ℕ => n.factorization p) exponentEq
  simp only [Nat.factorization_mul (pow_ne_zero _ (Int.natAbs_ne_zero.mpr en)) dpos,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply, p1] at expo
  have ap : 0 < a.natAbs.factorization p := by omega
  obtain ⟨prime, dividesA⟩ := prime_dvd_of_exponent_pos ap
  have odd : Odd (a.natAbs.factorization p) := ⟨e.natAbs.factorization p, expo.symm⟩
  have other := shared_prime_of_square_product ha hb hc eqn odd
  have prod : (p : ℤ) ∣ u*v := by
    rcases other with hb' | hc'
    · exact dvd_mul_of_dvd_left (root_difference_multiple prime primitive dividesA hb') _
    · exact dvd_mul_of_dvd_right (root_difference_multiple prime primitive dividesA hc') _
  have absDvd : p ∣ (u*v).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr prod
  rw [p1]
  exact prime.factorization_pos_of_dvd dz absDvd

private def firstClass : Fin 8 → ℤ := ![1,3,5,15,41,123,205,615]
private def secondClass : Fin 16 → ℤ :=
  ![1,2,3,6,41,82,123,246,-1,-2,-3,-6,-41,-82,-123,-246]
private def thirdClass : Fin 8 → ℤ := ![1,2,5,10,-1,-2,-5,-10]

private def square (n : ℤ) : Bool := n.sqrt * n.sqrt == n

private def residues (m : ℕ) (d : ℤ) : List ℤ :=
  (List.range m).map fun i : ℕ => (d * (i : ℤ) ^ 2) % (m : ℤ)

private def compatibleAt (m p : ℕ) (d e f : ℤ) : Bool :=
  let second := residues m e
  let third := residues m f
  (List.range m).any fun k =>
    (residues m d).any fun x =>
      let kSq := (k : ℤ) ^ 2
      (k % p != 0 || x % (p : ℤ) != 0) &&
      second.contains ((x - 369 * kSq) % (m : ℤ)) &&
      third.contains ((x - 625 * kSq) % (m : ℤ))

private def survivors : List (ℤ × ℤ × ℤ) :=
  (List.finRange 8).flatMap fun i =>
    (List.finRange 16).flatMap fun j =>
      (List.finRange 8).filterMap fun k =>
        let d := firstClass i
        let e := secondClass j
        let f := thirdClass k
        if square (d * e * f) && compatibleAt 32 2 d e f && compatibleAt 5 5 d e f
        then some (d, e, f)
        else none

set_option maxHeartbeats 3000000 in
/-- Split descent leaves exactly four possible triples after the local tests. -/
theorem _root_.D5.S3.Algebra.EllipticCurves.Klein64SplitCubic.finite_signature_certificate :
    survivors = [(1,1,1),(1,-1,-1),(41,41,1),(41,-41,-1)] := by
  decide +kernel

private theorem first_class_of_dvd (d : ℤ) (dpos : 0 < d)
    (sqfree : Squarefree d) (support : d.natAbs ∣ (369 * 625 : ℕ)) :
    d ∈ Set.range firstClass := by
  have radicalDvd : d.natAbs ∣ 615 := by
    apply ((Int.squarefree_natAbs.mpr sqfree).dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
    exact support.trans (by decide : 369 * 625 ∣ 615 ^ 4)
  have table : ∀ a ∈ Nat.divisors 615,
      ∃ i : Fin 8, firstClass i = (a : ℤ) := by decide +kernel
  obtain ⟨i,hi⟩ := table _ (Nat.mem_divisors.mpr ⟨radicalDvd, by decide⟩)
  exact ⟨i,hi.trans (Int.natAbs_of_nonneg dpos.le)⟩

private theorem second_class_of_dvd (d : ℤ)
    (sqfree : Squarefree d) (support : d.natAbs ∣ (369 * 256 : ℕ)) :
    d ∈ Set.range secondClass := by
  have radicalDvd : d.natAbs ∣ 246 := by
    apply ((Int.squarefree_natAbs.mpr sqfree).dvd_pow_iff_dvd (by decide : 8 ≠ 0)).mp
    exact support.trans (by decide : 369 * 256 ∣ 246 ^ 8)
  have table : ∀ a ∈ Nat.divisors 246,
      (∃ i : Fin 16, secondClass i = (a : ℤ)) ∧
      (∃ i : Fin 16, secondClass i = -(a : ℤ)) := by decide +kernel
  obtain ⟨positive,negative⟩ := table _ (Nat.mem_divisors.mpr ⟨radicalDvd,by decide⟩)
  rcases le_total 0 d with h | h
  · obtain ⟨i,hi⟩ := positive
    exact ⟨i,hi.trans (Int.natAbs_of_nonneg h)⟩
  · obtain ⟨i,hi⟩ := negative
    exact ⟨i,hi.trans (by rw [Int.ofNat_natAbs_of_nonpos h, neg_neg])⟩

private theorem third_class_of_dvd (d : ℤ)
    (sqfree : Squarefree d) (support : d.natAbs ∣ (625 * 256 : ℕ)) :
    d ∈ Set.range thirdClass := by
  have radicalDvd : d.natAbs ∣ 10 := by
    apply ((Int.squarefree_natAbs.mpr sqfree).dvd_pow_iff_dvd (by decide : 8 ≠ 0)).mp
    exact support.trans (by decide : 625 * 256 ∣ 10 ^ 8)
  have table : ∀ a ∈ Nat.divisors 10,
      (∃ i : Fin 8, thirdClass i = (a : ℤ)) ∧
      (∃ i : Fin 8, thirdClass i = -(a : ℤ)) := by decide +kernel
  obtain ⟨positive,negative⟩ := table _ (Nat.mem_divisors.mpr ⟨radicalDvd,by decide⟩)
  rcases le_total 0 d with h | h
  · obtain ⟨i,hi⟩ := positive
    exact ⟨i,hi.trans (Int.natAbs_of_nonneg h)⟩
  · obtain ⟨i,hi⟩ := negative
    exact ⟨i,hi.trans (by rw [Int.ofNat_natAbs_of_nonpos h, neg_neg])⟩

/-- List the possible signed squarefree factors before imposing local solvability. -/
theorem primitive_signed_classes {a k z : ℤ} (primitive : IsCoprime a k)
    (ha : a ≠ 0) (hb : a-369*k^2 ≠ 0) (hc : a-625*k^2 ≠ 0)
    (eqn : z^2 = a*(a-369*k^2)*(a-625*k^2)) :
    ∃ p q r d e f : ℤ, p^2*d = a ∧ q^2*e = a-369*k^2 ∧ r^2*f = a-625*k^2 ∧
      d ∈ Set.range firstClass ∧ e ∈ Set.range secondClass ∧ f ∈ Set.range thirdClass := by
  obtain ⟨p,d,hd,sd⟩ := exists_sq_mul_squarefree a
  obtain ⟨q,e,he,se⟩ := exists_sq_mul_squarefree (a-369*k^2)
  obtain ⟨r,f,hf,sf⟩ := exists_sq_mul_squarefree (a-625*k^2)
  have aPos : 0 < a := by
    by_contra! na
    have aNeg : a < 0 := lt_of_le_of_ne na ha
    have bNeg : a-369*k^2 < 0 := by nlinarith [sq_nonneg k]
    have cNeg : a-625*k^2 < 0 := by nlinarith [sq_nonneg k]
    have : a*(a-369*k^2)*(a-625*k^2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg aNeg bNeg) cNeg
    rw [← eqn] at this
    exact (not_lt_of_ge (sq_nonneg z)) this
  have dpos : 0 < d := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) h)) (hd.symm ▸ aPos)
  have primitive_shift (u : ℤ) : IsCoprime (a-u*k^2) k := by
    convert primitive.add_mul_right_left (-u*k) using 1
    ring
  have hdvd := square_class_first_dvd primitive ha hb hc eqn hd sd
  have hd' : d.natAbs ∣ 369*625 := by simpa using hdvd
  have eA : a-369*k^2 - (-369)*k^2 = a := by ring
  have eC : a-369*k^2 - 256*k^2 = a-625*k^2 := by ring
  have eEq : z^2 = (a-369*k^2)*(a-369*k^2 - (-369)*k^2)*(a-369*k^2 - 256*k^2) := by
    rw [eA,eC,eqn]
    ring
  have hevd := square_class_first_dvd (primitive_shift 369) hb
    (by rw [eA]; exact ha) (by rw [eC]; exact hc) eEq he se
  have he' : e.natAbs ∣ 369*256 := by simpa using hevd
  have fA : a-625*k^2 - (-625)*k^2 = a := by ring
  have fB : a-625*k^2 - (-256)*k^2 = a-369*k^2 := by ring
  have fEq : z^2 = (a-625*k^2)*(a-625*k^2 - (-625)*k^2)*(a-625*k^2 - (-256)*k^2) := by
    rw [fA,fB,eqn]
    ring
  have hfvd := square_class_first_dvd (primitive_shift 625) hc
    (by rw [fA]; exact ha) (by rw [fB]; exact hb) fEq hf sf
  have hf' : f.natAbs ∣ 625*256 := by simpa using hfvd
  exact ⟨p,q,r,d,e,f,hd,he,hf,first_class_of_dvd d dpos sd hd',
    second_class_of_dvd e se he',third_class_of_dvd f sf hf'⟩


private theorem residue_mem (m : ℕ) (mpos : 0 < m) (d j : ℤ) :
    ((d*j^2) % (m : ℤ)) ∈ residues m d := by
  have castPos : (0 : ℤ) < m := Int.natCast_pos.mpr mpos
  have nonneg := Int.emod_nonneg j castPos.ne'
  have lt := Int.emod_lt_of_pos j castPos
  have toNat : (((j % (m : ℤ)).toNat : ℕ) : ℤ) = j % (m : ℤ) :=
    Int.toNat_of_nonneg nonneg
  unfold residues
  apply (List.mem_map (f := fun i : ℕ => (d * (i : ℤ)^2) % (m : ℤ))).mpr
  refine ⟨(j % (m : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩
  · exact_mod_cast (show (((j % (m : ℤ)).toNat : ℕ) : ℤ) < m from toNat ▸ lt)
  · rw [toNat]
    exact ((Int.mod_modEq j m).pow 2).mul_left d

private theorem compatible_primitive {a k d e f j l n : ℤ}
    (primitive : IsCoprime a k) (hA : j^2*d = a)
    (hB : l^2*e = a-369*k^2) (hC : n^2*f = a-625*k^2)
    {m p : ℕ} (mpos : 0 < m) (prime : p.Prime) (divides : p ∣ m) :
    compatibleAt m p d e f = true := by
  have castPos : (0 : ℤ) < m := Int.natCast_pos.mpr mpos
  let kr : ℕ := (k % (m : ℤ)).toNat
  have krEq : (kr : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ castPos.ne')
  have krLt : kr < m := by
    have lt := Int.emod_lt_of_pos k castPos
    exact_mod_cast (show (kr : ℤ) < m from krEq ▸ lt)
  let ar : ℤ := a % (m : ℤ)
  have castDvd : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast divides
  have krMod : (kr : ℤ) ≡ k [ZMOD (m : ℤ)] := krEq.symm ▸ Int.mod_modEq k m
  have arMod : ar ≡ a [ZMOD (m : ℤ)] := Int.mod_modEq a m
  have coprimeCheck : kr % p ≠ 0 ∨ ar % (p : ℤ) ≠ 0 := by
    by_contra! h
    have dk : (p : ℤ) ∣ (kr : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h.1
    have da : (p : ℤ) ∣ ar := Int.dvd_of_emod_eq_zero h.2
    have pu := primitive.isUnit_of_dvd' ((arMod.of_dvd castDvd).dvd_iff.mp da)
      ((krMod.of_dvd castDvd).dvd_iff.mp dk)
    exact prime.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp pu)
  have first : ar ∈ residues m d := by
    have h : d*j^2 = a := by linarith only [hA, mul_comm d (j^2)]
    simpa only [h, ar] using residue_mem m mpos d j
  have second : (ar-369*(kr : ℤ)^2) % (m : ℤ) ∈ residues m e := by
    have h : e*l^2 = a-369*k^2 := by rw [mul_comm, hB]
    have bridge := arMod.sub ((krMod.pow 2).mul_left 369)
    change (ar-369*(kr : ℤ)^2) % (m : ℤ) = (a-369*k^2) % (m : ℤ) at bridge
    rw [bridge]
    simpa only [h] using residue_mem m mpos e l
  have third : (ar-625*(kr : ℤ)^2) % (m : ℤ) ∈ residues m f := by
    have h : f*n^2 = a-625*k^2 := by rw [mul_comm, hC]
    have bridge := arMod.sub ((krMod.pow 2).mul_left 625)
    change (ar-625*(kr : ℤ)^2) % (m : ℤ) = (a-625*k^2) % (m : ℤ) at bridge
    rw [bridge]
    simpa only [h] using residue_mem m mpos f n
  unfold compatibleAt
  apply List.any_eq_true.mpr
  refine ⟨kr,List.mem_range.mpr krLt,List.any_eq_true.mpr ⟨ar,first,?_⟩⟩
  simpa only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem] using
    And.intro (And.intro coprimeCheck second) third

private theorem product_class_square {a k z d e f j l n : ℤ}
    (eqn : z^2 = a*(a-369*k^2)*(a-625*k^2))
    (hA : j^2*d = a) (hB : l^2*e = a-369*k^2) (hC : n^2*f = a-625*k^2)
    (ha : a ≠ 0) (hb : a-369*k^2 ≠ 0) (hc : a-625*k^2 ≠ 0) :
    square (d*e*f) = true := by
  have jnz : j ≠ 0 := fun eq => ha (by rw [← hA,eq]; simp)
  have lnz : l ≠ 0 := fun eq => hb (by rw [← hB,eq]; simp)
  have nnz : n ≠ 0 := fun eq => hc (by rw [← hC,eq]; simp)
  have qnz : (j : ℚ)*(l : ℚ)*(n : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast jnz) (by exact_mod_cast lnz)) (by exact_mod_cast nnz)
  have relation : z^2 = (j*l*n)^2*(d*e*f) := by
    rw [eqn, ← hC, ← hB, ← hA]
    ring
  have qrel : (z : ℚ)^2 = ((j : ℚ)*(l : ℚ)*(n : ℚ))^2 * ((d : ℚ)*e*f) := by
    exact_mod_cast relation
  have ratSquare : IsSquare (((d*e*f : ℤ) : ℚ)) := by
    refine ⟨(z : ℚ)/((j : ℚ)*l*n), ?_⟩
    push_cast
    rw [← pow_two, div_pow, qrel, mul_div_cancel_left₀ _ (pow_ne_zero _ qnz)]
  obtain ⟨u, hu⟩ := Rat.isSquare_intCast_iff.mp ratSquare
  unfold square
  exact beq_iff_eq.mpr ((Int.exists_mul_self _).mp ⟨u,hu.symm⟩)

/-- For an abscissa away from the three roots, the split cubic permits exactly the listed candidate square classes. -/
theorem primitive_four_signatures {a k z : ℤ} (primitive : IsCoprime a k)
    (ha : a ≠ 0) (hb : a-369*k^2 ≠ 0) (hc : a-625*k^2 ≠ 0)
    (eqn : z^2 = a*(a-369*k^2)*(a-625*k^2)) :
    ∃ j l n d e f : ℤ, j^2*d = a ∧ l^2*e = a-369*k^2 ∧ n^2*f = a-625*k^2 ∧
      (d,e,f) ∈ ([(1,1,1),(1,-1,-1),(41,41,1),(41,-41,-1)] : List (ℤ × ℤ × ℤ)) := by
  obtain ⟨j,l,n,d,e,f,hA,hB,hC,⟨i,hi⟩,⟨q,hq⟩,⟨r,hr⟩⟩ :=
    primitive_signed_classes primitive ha hb hc eqn
  subst d e f
  have goodSquare := product_class_square eqn hA hB hC ha hb hc
  have good32 := compatible_primitive primitive hA hB hC
    (m := 32) (p := 2) (by decide) (by decide) (by decide)
  have good5 := compatible_primitive primitive hA hB hC
    (m := 5) (p := 5) (by decide) (by decide) (by decide)
  refine ⟨j,l,n,firstClass i,secondClass q,thirdClass r,hA,hB,hC,?_⟩
  rw [← D5.S3.Algebra.EllipticCurves.Klein64SplitCubic.finite_signature_certificate]
  unfold survivors
  refine List.mem_flatMap.mpr ⟨i, by simp, List.mem_flatMap.mpr ⟨q, by simp, ?_⟩⟩
  exact List.mem_filterMap.mpr ⟨r, by simp, by simp [goodSquare,good32,good5]⟩

end D5.S3.Algebra.EllipticCurves.PrimitiveClasses

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators

namespace D5.S3.Algebra.EllipticCurves.SplitCubicDescent

def curve : WeierstrassCurve.Affine ℚ := ⟨0,-994,0,230625,0⟩

private instance : curve.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private instance : curve.IsCharNeTwoNF := by
  constructor <;> rfl

private def roots : Fin 3 → ℚ := ![0,369,625]

private theorem roots_injective : Function.Injective roots := by decide

private theorem curve_polynomial :
    curve.f = ∏ i : Fin 3, (X - C (roots i)) := by
  rw [Fin.prod_univ_three]
  norm_num [WeierstrassCurve.Affine.f,curve,roots]
  have first : (C (994 : ℚ) : ℚ[X]) = C (369 : ℚ) + C (625 : ℚ) := by
    rw [← map_add]
    norm_num
  have second : (C (230625 : ℚ) : ℚ[X]) = C (369 : ℚ) * C (625 : ℚ) := by
    rw [← map_mul]
    norm_num
  rw [first,second]
  ring

private theorem cubic_at_root (i : Fin 3) : curve.f.eval (roots i) = 0 := by
  rw [curve_polynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem cubic_at_root₂ (i : Fin 3) :
    curve.f.eval₂ (RingHom.id ℚ) (roots i) = 0 := by
  rw [eval₂_id]
  exact cubic_at_root i

private noncomputable def evalAtRoots : curve.A →+* (Fin 3 → ℚ) :=
  RingHom.pi fun i => AdjoinRoot.lift (RingHom.id ℚ) (roots i) (cubic_at_root₂ i)

private theorem evalAtRoots_mk (q : ℚ[X]) (i : Fin 3) :
    evalAtRoots (AdjoinRoot.mk curve.f q) i = q.eval (roots i) := by
  change AdjoinRoot.lift (RingHom.id ℚ) (roots i) (cubic_at_root₂ i)
    (AdjoinRoot.mk curve.f q) = _
  rw [AdjoinRoot.lift_mk, eval₂_id]

private theorem evalAtRoots_injective : Function.Injective evalAtRoots := by
  apply (injective_iff_map_eq_zero evalAtRoots).mpr
  intro z h
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
  apply AdjoinRoot.mk_eq_zero.mpr
  rw [curve_polynomial]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne
    exact pairwise_coprime_X_sub_C roots_injective ne
  · intro i _
    rw [dvd_iff_isRoot, IsRoot, ← evalAtRoots_mk, h]
    rfl

private theorem evalAtRoots_surjective : Function.Surjective evalAtRoots := by
  intro f
  refine ⟨AdjoinRoot.mk curve.f (Lagrange.interpolate Finset.univ roots f), ?_⟩
  funext i
  rw [evalAtRoots_mk]
  exact Lagrange.eval_interpolate_at_node f roots_injective.injOn (Finset.mem_univ i)

private noncomputable def evalEquiv : curve.A ≃+* (Fin 3 → ℚ) :=
  RingEquiv.ofBijective evalAtRoots ⟨evalAtRoots_injective,evalAtRoots_surjective⟩

noncomputable def classEquiv : curve.M ≃* (Fin 3 → Units.modPow ℚ 2) :=
  (Units.modPow.congr evalEquiv.toMulEquiv 2).trans (Units.modPow.piEquiv (fun _ : Fin 3 => ℚ) 2)

private theorem classEquiv_val (u : curve.Aˣ) (i : Fin 3) :
    classEquiv (QuotientGroup.mk u) i =
      QuotientGroup.mk (Units.map ((Pi.evalRingHom (fun _ : Fin 3 => ℚ) i).comp evalAtRoots) u) := by
  simp only [classEquiv, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv_mk]
  rfl


noncomputable def rationalClass (x : ℚ) : Units.modPow ℚ 2 :=
  if h : x = 0 then 1 else QuotientGroup.mk (Units.mk0 x h)

@[simp] private theorem rationalClass_one : rationalClass 1 = 1 := by
  norm_num [rationalClass]

private theorem rationalClass_unit (u : ℚˣ) : rationalClass (u : ℚ) = QuotientGroup.mk u := by
  rw [rationalClass, dite_eq_right (Units.ne_zero u)]
  congr 1
  ext
  rfl

private theorem rationalClass_square_factor {s t : ℚ} (hs : s ≠ 0) (ht : t ≠ 0) :
    rationalClass (s^2*t) = rationalClass t := by
  rw [rationalClass, dite_eq_right (mul_ne_zero (pow_ne_zero _ hs) ht),
    rationalClass, dite_eq_right ht]
  apply (Units.modPow.mk_eq_mk_iff 2).mpr
  refine ⟨(Units.mk0 s hs)⁻¹, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp

private theorem curve_eval_at (x : ℚ) :
    curve.f.eval x = x * (x-369) * (x-625) := by
  rw [curve_polynomial, Fin.prod_univ_three, eval_mul, eval_mul]
  norm_num [roots,eval_sub]

private theorem class_nonroot (x : ℚ) (hx : curve.f.eval x ≠ 0) (i : Fin 3) :
    classEquiv (curve.μX x) i = rationalClass (x - roots i) := by
  rw [μX_of_eval_f_ne_zero hx, classEquiv_val, ← rationalClass_unit]
  congr 1
  change evalAtRoots ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit : curve.A) i = _
  rw [IsUnit.unit_spec, evalAtRoots_mk]
  simp

private theorem class_root (i j : Fin 3) :
    classEquiv (curve.μX (roots i)) j =
      rationalClass ((roots i - roots j) + (curve.fCofactor (roots i)).eval (roots j)) := by
  rw [μX_of_eval_f_eq_zero (cubic_at_root i), classEquiv_val, ← rationalClass_unit]
  congr 1
  change evalAtRoots ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero
    (cubic_at_root i)).unit : curve.A) j = _
  rw [IsUnit.unit_spec, evalAtRoots_mk]
  simp

private def coefficients (t : ℤ × ℤ × ℤ) : Fin 3 → ℚ :=
  ![(t.1 : ℚ),(t.2.1 : ℚ),(t.2.2 : ℚ)]

noncomputable def signature (t : ℤ × ℤ × ℤ) : Fin 3 → Units.modPow ℚ 2 :=
  fun i => rationalClass (coefficients t i)

private theorem class_at_roots :
    classEquiv (curve.μX (roots 0)) = signature (41,-41,-1) ∧
    classEquiv (curve.μX (roots 1)) = signature (41,-41,-1) ∧
    classEquiv (curve.μX (roots 2)) = signature (1,1,1) := by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;>
    rw [class_root] <;>
    norm_num [roots,signature,coefficients,WeierstrassCurve.Affine.fCofactor,curve]
  · convert rationalClass_square_factor (show (75 : ℚ) ≠ 0 by norm_num)
      (show (41 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (3 : ℚ) ≠ 0 by norm_num)
      (show (-41 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (25 : ℚ) ≠ 0 by norm_num)
      (show (-1 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (3 : ℚ) ≠ 0 by norm_num)
      (show (41 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (48 : ℚ) ≠ 0 by norm_num)
      (show (-41 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (16 : ℚ) ≠ 0 by norm_num)
      (show (-1 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (25 : ℚ) ≠ 0 by norm_num)
      (show (1 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (16 : ℚ) ≠ 0 by norm_num)
      (show (1 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]
  · convert rationalClass_square_factor (show (400 : ℚ) ≠ 0 by norm_num)
      (show (1 : ℚ) ≠ 0 by norm_num) using 1 <;> norm_num [rationalClass_one]



private def candidates : Fin 4 → ℤ × ℤ × ℤ :=
  ![(1,1,1),(1,-1,-1),(41,41,1),(41,-41,-1)]

private theorem signature_one : signature (1,1,1) = 1 := by
  funext j
  fin_cases j <;> simp [signature,coefficients]

private theorem rationalClass_of_int_rep
    {x : ℚ} {a u d : ℤ} {k : ℕ} (hx : x ≠ 0) (_hk : (k : ℚ) ≠ 0)
    (repr : x = (a : ℚ) / (k : ℚ)^2) (factor : u^2*d = a) :
    rationalClass x = rationalClass d := by
  have qf : (a : ℚ) = (u : ℚ)^2 * d := by exact_mod_cast factor.symm
  have frac : x = ((u : ℚ)/(k : ℚ))^2 * (d : ℚ) := by
    rw [repr,qf,div_pow]
    ring
  have nu : (u : ℚ)/(k : ℚ) ≠ 0 := by
    intro h
    apply hx
    rw [frac,h]
    simp
  have nd : (d : ℚ) ≠ 0 := by
    intro h
    apply hx
    rw [frac,h,mul_zero]
  rw [frac, rationalClass_square_factor nu nd]

private theorem abscissa_signature {x y : ℚ}
    (eqn : y^2 = x*(x-369)*(x-625)) :
    ∃ i : Fin 4, classEquiv (curve.μX x) = signature (candidates i) := by
  by_cases hx : curve.f.eval x = 0
  · rw [curve_eval_at] at hx
    rcases mul_eq_zero.mp hx with hx' | hc
    · rcases mul_eq_zero.mp hx' with ha | hb
      · have h : x = roots 0 := by simpa [roots] using ha
        exact ⟨3,h ▸ class_at_roots.1⟩
      · have h : x = roots 1 := by
          simpa [roots] using sub_eq_zero.mp hb
        exact ⟨3,h ▸ class_at_roots.2.1⟩
    · have h : x = roots 2 := by
        simpa [roots] using sub_eq_zero.mp hc
      exact ⟨0,h ▸ class_at_roots.2.2⟩
  have rootNonzero : x*(x-369)*(x-625) ≠ 0 := by
    rwa [← curve_eval_at]
  have ax := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp rootNonzero).1).1
  have bx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp rootNonzero).1).2
  have cx := (mul_ne_zero_iff.mp rootNonzero).2
  obtain ⟨a,z,k,kpos,prim,repr,integral⟩ :=
    D5.S3.Algebra.EllipticCurves.PrimitiveCubic.primitive_square_denominator x y 369 625
      (by exact_mod_cast eqn)
  have kq : (k : ℚ) ≠ 0 := by exact_mod_cast kpos.ne'
  have frac (root : ℤ) : x - root =
      ((a - root * (k : ℤ)^2 : ℤ) : ℚ) / (k : ℚ)^2 := by
    rw [repr]
    push_cast
    field_simp
  have ra : a ≠ 0 := by
    intro h
    exact ax (by simp [repr,h])
  have rb : a - 369*(k : ℤ)^2 ≠ 0 := by
    intro h
    have e := frac 369
    rw [h] at e
    exact bx (by simpa using e)
  have rc : a - 625*(k : ℤ)^2 ≠ 0 := by
    intro h
    have e := frac 625
    rw [h] at e
    exact cx (by simpa using e)
  obtain ⟨j,l,n,d,e,f,hA,hB,hC,hd⟩ :=
    D5.S3.Algebra.EllipticCurves.PrimitiveClasses.primitive_four_signatures prim ra rb rc integral
  have argA := rationalClass_of_int_rep ax kq repr hA
  have argB := rationalClass_of_int_rep bx kq (by exact_mod_cast frac 369) hB
  have argC := rationalClass_of_int_rep cx kq (by exact_mod_cast frac 625) hC
  have equality : classEquiv (curve.μX x) = signature (d,e,f) := by
    funext i
    rw [class_nonroot x hx i]
    fin_cases i
    · simpa [coefficients,signature,roots] using argA
    · simpa [coefficients,signature,roots] using argB
    · simpa [coefficients,signature,roots] using argC
  have member : ∃ i : Fin 4, (d,e,f) = candidates i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  obtain ⟨i,hi⟩ := member
  exact ⟨i,equality.trans (congrArg signature hi)⟩

private theorem μ_range_bound : Nat.card (μ (W := curve)).range ≤ 4 := by
  let target := signature ∘ candidates
  have hrange (P : curve.Point) : classEquiv (curve.μ₀ P) ∈ Set.range target := by
    cases P with
    | zero =>
      refine ⟨0,?_⟩
      change signature (1,1,1) = classEquiv (curve.μ₀ 0)
      rw [μ₀_zero, map_one]
      exact signature_one
    | some x y h =>
      have eqn := (curve.equation_iff_eval_f_eq_sq x y).mp h.1
      rw [curve_eval_at] at eqn
      obtain ⟨i,hi⟩ := abscissa_signature eqn.symm
      exact ⟨i,hi.symm⟩
  let embed : (μ (W := curve)).range → Set.range target := fun s =>
    ⟨classEquiv s.1, by
      obtain ⟨p,h⟩ := s.2
      rw [← h]
      exact hrange (Multiplicative.toAdd p)⟩
  have inj : Function.Injective embed := by
    intro a b h
    exact Subtype.ext (classEquiv.injective (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective embed inj).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans_eq (by simp))

private theorem rational_roots_card : Nat.card {x : ℚ // curve.f.eval x = 0} = 3 := by
  let map : Fin 3 → {x : ℚ // curve.f.eval x = 0} := fun i => ⟨roots i,cubic_at_root i⟩
  have inj : Function.Injective map := fun _ _ h =>
    roots_injective (congrArg Subtype.val h)
  have surj : Function.Surjective map := by
    intro x
    have hx := x.2
    rw [curve_eval_at] at hx
    rcases mul_eq_zero.mp hx with hx' | hc
    · rcases mul_eq_zero.mp hx' with ha | hb
      · exact ⟨0,Subtype.ext (by simpa [map,roots] using ha.symm)⟩
      · exact ⟨1,Subtype.ext (by simpa [map,roots] using (sub_eq_zero.mp hb).symm)⟩
    · exact ⟨2,Subtype.ext (by simpa [map,roots] using (sub_eq_zero.mp hc).symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective map ⟨inj,surj⟩).symm).trans (by simp)

/-- Split descent bounds the image by four classes, all accounted for by the two-torsion factor. -/
theorem rank_zero : Module.finrank ℤ curve.Point = 0 := by
  have : IsAddFG curve.Point := fg_point_of_numberField
  have bound := μ_range_bound
  rw [curve.card_range_μ, curve.card_ker_nsmul_two, rational_roots_card] at bound
  have h : 2 ^ Module.finrank ℤ curve.Point ≤ 2 ^ (0 : ℕ) := by
    simp
    omega
  exact Nat.le_zero.mp ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)

end D5.S3.Algebra.EllipticCurves.SplitCubicDescent

open WeierstrassCurve
open WeierstrassCurve.Affine
open IsDedekindDomain

namespace D5.S3.Algebra.EllipticCurves.SplitCubicReduction

open D5.S3.Algebra.EllipticCurves.SplitCubicDescent (curve)

private lemma nonsingular_of_equation {R : Type*} [CommRing R] [Nontrivial R]
    {W : Affine R} [W.IsElliptic] {x y : R}
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Nonsingular x y :=
  W.equation_iff_nonsingular.mp ((W.equation_iff x y).mpr h)

/- The definition of the integer prime and its quotient instance are ported
from Michael Stoll's InfiniteOrderExample.lean, e26c519963ec7809f873de0b7498052e806b1024.
The full Apache 2.0 license is in D5.S3.Algebra.EllipticCurves.Mathlib.Basic.Arithmetic. -/
/-- The height-one prime `(p)` of `ℤ` attached to a prime number `p`. -/
def intPrime (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ :=
  .ofPrime (p := Ideal.span {(p : ℤ)})
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Fact.out))

@[simp] lemma intPrime_asIdeal (p : ℕ) [Fact p.Prime] :
    (intPrime p).asIdeal = Ideal.span {(p : ℤ)} := rfl

instance (p : ℕ) [Fact p.Prime] : DecidableEq (ℤ ⧸ (intPrime p).asIdeal) :=
  (Int.quotientSpanNatEquivZMod p).toEquiv.decidableEq


private def integralModel : WeierstrassCurve ℤ := ⟨0, -994, 0, 230625, 0⟩

private theorem model_map : integralModel.map (algebraMap ℤ ℚ) = curve := by
  ext <;> norm_num [integralModel, curve]

private lemma model_delta : integralModel.Δ = 16 * 369 ^ 2 * 625 ^ 2 * 256 ^ 2 := by
  norm_num [integralModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : curve.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, ← model_map, map_Δ, model_delta]
  norm_num

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance : (redCurve (intPrime 7) integralModel).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  change (integralModel.map (algebraMap ℤ (ℤ ⧸ (intPrime 7).asIdeal))).Δ ≠ 0
  rw [Ne, map_Δ, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    intPrime_asIdeal, Ideal.mem_span_singleton, model_delta]
  norm_num

private def curve7 : WeierstrassCurve (ZMod 7) := ⟨0, -994, 0, 230625, 0⟩

private instance : curve7.IsElliptic := by rw [isElliptic_iff]; decide

private theorem curve7_card : Fintype.card curve7.toAffine.Point = 8 := by decide

private noncomputable def reduction7Equiv :
    (redCurve (intPrime 7) integralModel).Point ≃+ curve7.toAffine.Point := by
  let equiv : (ℤ ⧸ (intPrime 7).asIdeal) ≃ₐ[ℤ] ZMod 7 :=
    (Int.quotientSpanNatEquivZMod 7).toIntAlgEquiv
  have base : ((integralModel.toAffine ⁄ (ZMod 7)) : WeierstrassCurve _).toAffine =
      curve7.toAffine := by
    ext <;> decide +kernel
  exact (Point.mapEquiv (W' := integralModel.toAffine) equiv).trans (Point.congr base)

private theorem point_order (rank_zero : Module.finrank ℤ curve.Point = 0) (P : curve.Point) :
    IsOfFinAddOrder P := by
  letI : IsAddFG curve.Point := fg_point_of_numberField
  have htor : Module.IsTorsion ℤ curve.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp rank_zero
  have mem : P ∈ Submodule.torsion ℤ curve.Point :=
    (Submodule.mem_torsion_iff P).mpr (htor (x := P))
  change P ∈ (Submodule.torsion ℤ curve.Point).toAddSubgroup at mem
  rw [Submodule.torsion_int] at mem
  exact mem

/-- At rank zero, good reduction at seven bounds the entire rational point set by eight. -/
theorem card_points_le_eight (rank_zero : Module.finrank ℤ curve.Point = 0) :
    Finite curve.Point ∧ Nat.card curve.Point ≤ 8 := by
  let red7 := redHom (intPrime 7) model_map
  have inj : Function.Injective red7 := by
    intro P Q h
    have hzero : red7 (P - Q) = 0 := by rw [map_sub, h, sub_self]
    have eq0 := eq_zero_of_isOfFinAddOrder_of_red_eq_zero (intPrime 7) model_map
      (by norm_num : Nat.Prime 7) (Ideal.mem_span_singleton_self _)
      (by rw [intPrime_asIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num)
      (point_order rank_zero (P-Q)) hzero
    exact sub_eq_zero.mp eq0
  letI : Finite (redCurve (intPrime 7) integralModel).Point :=
    Finite.of_injective _ reduction7Equiv.injective
  have he := Nat.card_le_card_of_injective red7 inj
  have hcount : Nat.card (redCurve (intPrime 7) integralModel).Point = 8 :=
    (Nat.card_congr reduction7Equiv.toEquiv).trans (Nat.card_eq_fintype_card.trans curve7_card)
  exact ⟨Finite.of_injective red7 inj, he.trans hcount.le⟩

private def affinePoint (x y : ℚ) (eq : y ^ 2 = x * (x - 369) * (x - 625)) :
    curve.Point := .some x y (nonsingular_of_equation (W := curve) (by
      simp only [curve]
      calc
        _ = x * (x - 369) * (x - 625) := by simpa using eq
        _ = _ := by ring))

private def listed : Fin 8 → curve.Point :=
  ![0, affinePoint 0 0 (by norm_num), affinePoint 369 0 (by norm_num),
    affinePoint 625 0 (by norm_num), affinePoint 225 3600 (by norm_num),
    affinePoint 225 (-3600) (by norm_num), affinePoint 1025 16400 (by norm_num),
    affinePoint 1025 (-16400) (by norm_num)]

private theorem listed_injective : Function.Injective listed := by
  have h : ∀ a b : Fin 8, listed a = listed b → a = b := by decide +kernel
  exact fun {a b} => h a b

private theorem listed_surjective (rank_zero : Module.finrank ℤ curve.Point = 0) :
    Function.Surjective listed := by
  have bound := card_points_le_eight rank_zero
  letI : Finite curve.Point := bound.1
  letI : Fintype curve.Point := Fintype.ofFinite _
  have hUpper : Fintype.card curve.Point ≤ 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact bound.2
  have hLower := Fintype.card_le_of_injective listed listed_injective
  have hcard : Fintype.card (Fin 8) = Fintype.card curve.Point := by
    simp at hLower ⊢
    exact le_antisymm hLower hUpper
  exact ((Fintype.bijective_iff_injective_and_card listed).mpr ⟨listed_injective, hcard⟩).2

/-- At rank zero, every rational affine point has one of the five certified abscissas. -/
private theorem abscissa_filter (rank_zero : Module.finrank ℤ curve.Point = 0)
    (x y : ℚ) (eq : y ^ 2 = x * (x-369) * (x-625)) :
    x = 0 ∨ x = 225 ∨ x = 369 ∨ x = 625 ∨ x = 1025 := by
  obtain ⟨i, hi⟩ := listed_surjective rank_zero (affinePoint x y eq)
  fin_cases i <;> simp [listed, affinePoint] at hi
  all_goals aesop

end D5.S3.Algebra.EllipticCurves.SplitCubicReduction

namespace D5.S3.Algebra.EllipticCurves.Klein64SplitCubic

/-- The certified rational abscissas of the curve used by the two-output experiment. -/
theorem rational_abscissas (x y : ℚ) (equation : y^2 = x*(x-369)*(x-625)) :
    x = 0 ∨ x = 225 ∨ x = 369 ∨ x = 625 ∨ x = 1025 :=
  D5.S3.Algebra.EllipticCurves.SplitCubicReduction.abscissa_filter D5.S3.Algebra.EllipticCurves.SplitCubicDescent.rank_zero x y equation

end D5.S3.Algebra.EllipticCurves.Klein64SplitCubic

