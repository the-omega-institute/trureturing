/- GID: D5/S3/Arith/Divisors/FixedDivisorAnchor
   generality: G
   mirror-B: D5/B/S3/Arith/Divisors/FixedDivisorAnchor
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: A single coprime anchor protects all newly gained fixed divisors of an integer-valued rational polynomial on a progression of a signed matrix trajectory. -/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
namespace D5.S3.Arith.Divisors.FixedDivisorAnchor

theorem eventual_cycle_finrank {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
    (T : Module.End K V) (x : V) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, Module.finrank K V ≤ n →
      (T ^ (n + d)) x = (T ^ n) x := by
  obtain ⟨i,j,hij,hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (T^n) x)
  have hex : ∃ i d : ℕ, 0 < d ∧ (T ^ (i+d)) x = (T ^ i) x := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨i,j-i,by omega,?_⟩
      rw [show i + (j-i) = j by omega]
      exact hEq.symm
    · refine ⟨j,i-j,by omega,?_⟩
      rw [show j + (i-j) = i by omega]
      exact hEq
  obtain ⟨i,d,hd,he⟩ := hex
  refine ⟨d,hd,fun n hn => ?_⟩
  have hk : (T^d) x - x ∈ LinearMap.ker (T^i) := by
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, he, sub_self]
  have hk' := Module.End.ker_pow_le_ker_pow_finrank T i hk
  have hkn : (T^d) x - x ∈ LinearMap.ker (T^n) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hn]
    exact hk'
  rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, sub_eq_zero] at hkn
  exact hkn

theorem cycle_multiples {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
    (T : Module.End K V) (x : V) (n : ℕ) (hn : Module.finrank K V ≤ n) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, (T ^ (n + d*m)) x = (T ^ n) x := by
  obtain ⟨d,hd,h⟩ := eventual_cycle_finrank T x
  refine ⟨d,hd,fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (n+d*m) (by omega), ih]

theorem gcd_content_cancel (a h d q g : ℕ)
    (ha : Nat.Coprime a g) (hd : d ∣ g) (hh : h = d*q) :
    Nat.gcd a h = Nat.gcd a q := by
  rw [hh, Nat.gcd_comm a, (ha.of_dvd_right hd).symm.gcd_mul_left_cancel q, Nat.gcd_comm]


/-- Every prime divisor of the anchor is simultaneously protected on one AP. -/
theorem simultaneous_anchor (F : ℕ → ℕ) (g n : ℕ) (hg : 0 < g)
    (ha : Nat.Coprime (F n) g)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ g →
      ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, (p ∣ F (n+l*m) ↔ p ∣ F n)) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, Nat.Coprime (F (n+M*m)) g := by
  classical
  let s := (Finset.range (g+1)).filter (fun p => Nat.Prime p ∧ p ∣ g)
  let L : ℕ → ℕ := fun p => if h : Nat.Prime p ∧ p ∣ g
    then Classical.choose (hlocal p h.1 h.2) else 1
  have hL (p) (hp : Nat.Prime p) (hpg : p ∣ g) :
      0 < L p ∧ ∀ m : ℕ, (p ∣ F (n + L p*m) ↔ p ∣ F n) := by
    have hs : Nat.Prime p ∧ p ∣ g := ⟨hp,hpg⟩
    simpa only [L, dite_eq_left hs] using Classical.choose_spec (hlocal p hp hpg)
  have hLpos (p) (hp : p ∈ s) : 0 < L p := by
    have h := (Finset.mem_filter.mp hp).2
    exact (hL p h.1 h.2).1
  let M := ∏ p ∈ s, L p
  have hM : 0 < M := by
    apply Nat.pos_of_ne_zero
    unfold M
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => Nat.ne_of_gt (hLpos p hp))
  refine ⟨M,hM,fun m => ?_⟩
  by_contra hn
  obtain ⟨p,hp,hpF,hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpS : p ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hg hpg; omega),hp,hpg⟩
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem L hpS
  have he : p ∣ F (n+M*m) ↔ p ∣ F n := by
    have hprod : M = L p*t := ht
    rw [hprod, Nat.mul_assoc]
    exact (hL p hp hpg).2 (t*m)
  have hpf0 : p ∣ F n := he.mp hpF
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpf0,hpg⟩) ha

/-- A forward-difference hierarchy on integer sequences. -/
def iterDiff : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | d+1, f => iterDiff d (fun n => f (n+1)-f n)

/-- Vanishing differences give an exact finite test of divisibility at every index. -/
theorem finite_content_iff (D : ℕ) (f : ℕ → ℤ) (a : ℤ)
    (hz : ∀ n, iterDiff (D+1) f n = 0) :
    (∀ n ≤ D, a ∣ f n) ↔ ∀ n, a ∣ f n := by
  constructor
  · induction D generalizing f with
    | zero =>
      intro hi n
      induction n with
      | zero => exact hi 0 (by omega)
      | succ n ih =>
        have he : f (n+1)-f n = 0 := hz n
        have hEq : f (n+1) = f n := sub_eq_zero.mp he
        exact hEq.symm ▸ ih
    | succ D ih =>
      intro hi
      let df := fun n => f (n+1)-f n
      have hdf : ∀ n, a ∣ df n := by
        apply ih df (by exact hz)
        intro n hn
        exact dvd_sub (hi (n+1) (by omega)) (hi n (by omega))
      intro n
      induction n with
      | zero => exact hi 0 (by omega)
      | succ n ihn =>
        have h := dvd_add (hdf n) ihn
        change a ∣ f (n+1) - f n + f n at h
        simpa using h
  · intro h n _
    exact h n


/-- A signed integer recurrence read from a finite linear state protects
the divisibility test at a prime even if the transition is singular. -/
theorem signed_local_period {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Finite V]
    (T : Module.End (ZMod p) V) (x : V) (obs : V → ZMod p)
    (F : ℕ → ℤ) (hF : ∀ n, (F n : ZMod p) = obs ((T^n) x))
    (n : ℕ) (hn : Module.finrank (ZMod p) V ≤ n) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ,
      (p ∣ (F (n+l*m)).natAbs ↔ p ∣ (F n).natAbs) := by
  obtain ⟨l,hl,h⟩ := cycle_multiples T x n hn
  refine ⟨l,hl,fun m => ?_⟩
  have he : (F (n+l*m) : ZMod p) = (F n : ZMod p) := by
    rw [hF,hF,h m]
  rw [← Int.natAbs_natCast p, Int.natAbs_dvd_natAbs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_natCast p, Int.natAbs_dvd_natAbs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, he]

/-- Uniform standard matrix-state interface, using the actual signed integer observation. -/
theorem signed_state_anchor (F : ℕ → ℤ) (g n k : ℕ) (hg : 0 < g) (hkn : k ≤ n)
    (ha : Nat.Coprime (F n).natAbs g)
    (hstate : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ g →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ T : Module.End (ZMod p) (Fin k → ZMod p),
      ∃ x : Fin k → ZMod p, ∃ obs : (Fin k → ZMod p) → ZMod p,
      ∀ i, (F i : ZMod p) = obs ((T^i) x)) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, Nat.Coprime (F (n+M*m)).natAbs g := by
  apply simultaneous_anchor (fun n => (F n).natAbs) g n hg ha
  intro p hp hpg
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,x,obs,hF⟩ := hstate p hp hpg
  exact signed_local_period T x obs F hF n (by simpa using hkn)


/-- Actual integral matrix trajectories (including recurrence companion matrices),
with no determinant/invertibility requirement at any anchor prime. -/
theorem matrix_trajectory_anchor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (x : Fin k → ℤ) (j : Fin k) (g n : ℕ) (hg : 0 < g) (hkn : k ≤ n)
    (ha : Nat.Coprime ((A^n).mulVec x j).natAbs g) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ,
      Nat.Coprime ((A^(n+M*m)).mulVec x j).natAbs g := by
  apply signed_state_anchor (fun n => (A^n).mulVec x j) g n k hg hkn ha
  intro p hp _
  let _ : Fact p.Prime := ⟨hp⟩
  let c : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  refine ⟨(A.map c).toLin', c ∘ x, fun v => v j, fun i => ?_⟩
  change c ((A^i).mulVec x j) = (((A.map c).toLin'^i) (c ∘ x)) j
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply, RingHom.map_mulVec, Matrix.map_pow]

/-- The actual trajectory cancels every fixed content dividing the anchor. -/
theorem matrix_trajectory_content {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (x : Fin k → ℤ) (j : Fin k) (G : ℕ → ℕ) (n : ℕ)
    (hg : 0 < G n) (hkn : k ≤ n)
    (ha : Nat.Coprime ((A^n).mulVec x j).natAbs (G n)) :
    ∃ M : ℕ, 0 < M ∧ ∀ d Q : ℕ, d ∣ G n → ∀ m : ℕ,
      G (n+M*m) = d*Q →
      Nat.gcd ((A^(n+M*m)).mulVec x j).natAbs (G (n+M*m)) =
      Nat.gcd ((A^(n+M*m)).mulVec x j).natAbs Q := by
  obtain ⟨M,hM,h⟩ := matrix_trajectory_anchor A x j (G n) n hg hkn ha
  exact ⟨M,hM,fun d Q hd m hEq => gcd_content_cancel _ _ d Q _ (h m) hd hEq⟩


/-- The actual rational polynomial forward difference lowers positive degree;
zero and constant polynomials are handled explicitly. -/
theorem shift_sub_degree (P : Polynomial ℚ) (D : ℕ)
    (hP : P.natDegree ≤ D+1) :
    (P.comp (Polynomial.X + Polynomial.C 1) - P).natDegree ≤ D := by
  let Q := P.comp (Polynomial.X + Polynomial.C 1)
  have hQ : Q.natDegree = P.natDegree := by
    simp [Q, Polynomial.natDegree_comp]
  by_cases h0 : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    simp
  · have hp : P ≠ 0 := by intro h; subst P; simp at h0
    have hq : Q ≠ 0 := by intro h; rw [h] at hQ; simp at hQ; exact h0 hQ.symm
    have hd : Q.degree = P.degree := by
      rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq, hQ]
    have hl : Q.leadingCoeff = P.leadingCoeff := by
      unfold Q
      rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_X_add_C,
        one_pow,mul_one]
    have hlt : (Q-P).degree < Q.degree := Polynomial.degree_sub_lt_left hd hq hl
    by_cases hqp : Q-P=0
    · change (Q-P).natDegree ≤ D
      rw [hqp]
      simp
    · have hlt' : (Q-P).natDegree < Q.natDegree :=
        (Polynomial.natDegree_lt_iff_degree_lt hqp).mpr
          (by rw [← Polynomial.degree_eq_natDegree hq]; exact hlt)
      change (Q-P).natDegree ≤ D
      omega

/-- Integer-valued rational polynomials really have vanishing high forward
differences: the degree certificate is not an extra assumption. -/
theorem polynomial_iterDiff_zero (D : ℕ) (P : Polynomial ℚ) (f : ℕ → ℤ)
    (hP : P.natDegree ≤ D) (hf : ∀ n, (f n : ℚ) = P.eval (n : ℚ)) :
    ∀ n, iterDiff (D+1) f n = 0 := by
  induction D generalizing P f with
  | zero =>
    have hdeg : P.natDegree = 0 := by omega
    have he : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    intro n
    change f (n+1) - f n = 0
    have h : (f (n+1) : ℚ) = (f n : ℚ) := by rw [hf,hf,he]; simp
    exact sub_eq_zero.mpr (by exact_mod_cast h)
  | succ D ih =>
    let Q := P.comp (Polynomial.X + Polynomial.C 1) - P
    let df := fun n => f (n+1)-f n
    have hQ : Q.natDegree ≤ D := shift_sub_degree P D hP
    have hdf : ∀ n, (df n : ℚ) = Q.eval (n : ℚ) := by
      intro n
      simp only [df, Int.cast_sub, hf, Q, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add,
        Nat.cast_one]
    exact ih Q df hQ hdf

/-- Fixed divisor test for an actual integer-valued rational polynomial. -/
theorem polynomial_fixed_divisor_iff (P : Polynomial ℚ) (f : ℕ → ℤ)
    (hf : ∀ n, (f n : ℚ) = P.eval (n : ℚ)) (a : ℤ) :
    (∀ n ≤ P.natDegree, a ∣ f n) ↔ ∀ n, a ∣ f n :=
  finite_content_iff P.natDegree f a
    (polynomial_iterDiff_zero P.natDegree P f le_rfl hf)


/-- Actual greatest fixed divisor, computed using only degree+1 values. -/
noncomputable def finiteContent (P : Polynomial ℚ) (f : ℕ → ℤ) : ℕ :=
  (Finset.range (P.natDegree+1)).gcd (fun n => (f n).natAbs)

theorem finiteContent_dvd_iff (P : Polynomial ℚ) (f : ℕ → ℤ)
    (hf : ∀ n, (f n : ℚ) = P.eval (n : ℚ)) (a : ℕ) :
    a ∣ finiteContent P f ↔ ∀ n, a ∣ (f n).natAbs := by
  unfold finiteContent
  constructor
  · intro ha
    have h : ∀ n ≤ P.natDegree, (a : ℤ) ∣ f n := by
      intro n hn
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact dvd_trans ha (Finset.gcd_dvd (Finset.mem_range.mpr (by omega)))
    intro n
    rw [← Int.natAbs_natCast a, Int.natAbs_dvd_natAbs]
    exact (polynomial_fixed_divisor_iff P f hf (a : ℤ)).mp h n
  · intro ha
    apply Finset.dvd_gcd
    intro n _
    exact ha n

/-- Canonical positive content, signed integer quotient, and genuine
integer-valued rational polynomial quotient with no fixed prime divisor. -/
theorem primitive_polynomial_quotient (P : Polynomial ℚ) (f : ℕ → ℤ)
    (hf : ∀ n, (f n : ℚ) = P.eval (n : ℚ)) (h0 : f 0 ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d = finiteContent P f ∧
      ∃ Q : Polynomial ℚ, ∃ q : ℕ → ℤ,
      Q = Polynomial.C ((d : ℚ)⁻¹) * P ∧
      (∀ n, f n = (d : ℤ)*q n) ∧
      (∀ n, (q n : ℚ) = Q.eval (n : ℚ)) ∧
      (∀ a : ℕ, (∀ n, a ∣ (q n).natAbs) → a = 1) := by
  classical
  let d := finiteContent P f
  have hdvd : ∀ n, d ∣ (f n).natAbs := (finiteContent_dvd_iff P f hf d).mp dvd_rfl
  have hd0 : d ≠ 0 := by
    intro hz
    have h : d ∣ (f 0).natAbs := hdvd 0
    rw [hz,zero_dvd_iff] at h
    exact h0 (Int.natAbs_eq_zero.mp h)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hex (n) : ∃ q : ℤ, f n = (d : ℤ)*q := by
    have h : (d : ℤ) ∣ f n := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact hdvd n
    exact h
  let q : ℕ → ℤ := fun n => Classical.choose (hex n)
  have hq (n) : f n = (d : ℤ)*q n := Classical.choose_spec (hex n)
  let Q : Polynomial ℚ := Polynomial.C ((d : ℚ)⁻¹) * P
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨d,hdpos,rfl,Q,q,rfl,hq,?_,?_⟩
  · intro n
    have he : (f n : ℚ) = (d : ℚ)*(q n : ℚ) := by exact_mod_cast hq n
    change (q n : ℚ) = (Polynomial.C ((d : ℚ)⁻¹) * P).eval (n : ℚ)
    rw [Polynomial.eval_mul,Polynomial.eval_C,← hf,he,inv_mul_cancel_left₀ hdq]
  · intro a ha
    have he : ∀ n, (d*a) ∣ (f n).natAbs := by
      intro n
      rw [hq,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left d (ha n)
    have had : d*a ∣ d := (finiteContent_dvd_iff P f hf (d*a)).mpr he
    have hda : d*a ∣ d*1 := by simpa using had
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hdpos hda)

/-- Full arithmetic reduction: one actual integral matrix coordinate and one actual
integer-valued rational polynomial admit a common AP and normalized polynomial
quotient, with exact equality of gcds at every index and no fixed prime divisor. -/
theorem matrix_polynomial_primitive_anchor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (x : Fin k → ℤ) (j : Fin k) (G : ℕ → ℤ) (P : Polynomial ℚ)
    (hG : ∀ n, (G n : ℚ) = P.eval (n : ℚ))
    (n : ℕ) (hkn : k ≤ n) (hg : G n ≠ 0)
    (ha : Nat.Coprime ((A^n).mulVec x j).natAbs (G n).natAbs) :
    ∃ M d : ℕ, 0 < M ∧ 0 < d ∧
      ∃ Q : Polynomial ℚ, ∃ q : ℕ → ℤ,
        Q = Polynomial.C ((d : ℚ)⁻¹) *
          P.comp (Polynomial.C (n : ℚ) + Polynomial.C (M : ℚ) * Polynomial.X) ∧
        (∀ m, G (n+M*m) = (d : ℤ)*q m) ∧
        (∀ m, (q m : ℚ) = Q.eval (m : ℚ)) ∧
        (∀ a : ℕ, (∀ m, a ∣ (q m).natAbs) → a = 1) ∧
        (∀ m, Nat.gcd ((A^(n+M*m)).mulVec x j).natAbs (G (n+M*m)).natAbs =
          Nat.gcd ((A^(n+M*m)).mulVec x j).natAbs (q m).natAbs) := by
  have hgpos : 0 < (G n).natAbs := Nat.pos_of_ne_zero (mt Int.natAbs_eq_zero.mp hg)
  obtain ⟨M,hM,hanchor⟩ := matrix_trajectory_anchor A x j (G n).natAbs n hgpos hkn ha
  let H := fun m => G (n+M*m)
  let R := P.comp (Polynomial.C (n : ℚ) + Polynomial.C (M : ℚ) * Polynomial.X)
  have hH : ∀ m, (H m : ℚ) = R.eval (m : ℚ) := by
    intro m
    simp [H,R,hG,Polynomial.eval_comp]
  have hH0 : H 0 ≠ 0 := by simpa [H] using hg
  obtain ⟨d,hd,_,Q,q,hQR,hq,hQ,hprimitive⟩ := primitive_polynomial_quotient R H hH hH0
  have hda : d ∣ (G n).natAbs := by
    have he := congrArg Int.natAbs (hq 0)
    simp [H,Int.natAbs_mul] at he
    exact ⟨(q 0).natAbs,he⟩
  refine ⟨M,d,hM,hd,Q,q,hQR,hq,hQ,hprimitive,fun m => ?_⟩
  have he := congrArg Int.natAbs (hq m)
  simp only [H,Int.natAbs_mul,Int.natAbs_natCast] at he
  exact gcd_content_cancel _ _ d _ _ (hanchor m) hda he

end D5.S3.Arith.Divisors.FixedDivisorAnchor
