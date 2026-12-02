/- GID: D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [sekhon2026euclidean]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.claim; result=D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result; claim=D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.claim
   digest: Centered Laurent support windows refute preservation of ultra-Euclideanity by refinement. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! The refinement conjecture in Sekhon, arXiv:2604.24399v2, §5. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation

universe u

abbrev Nonzero (R : Type u) [Zero R] := {a : R // a ≠ 0}

def Euclidean {R : Type u} [CommRing R] (f : Nonzero R → ℕ) : Prop :=
  ∀ (a b : R) (hb : b ≠ 0), ∃ q r : R,
    a = q * b + r ∧ (r = 0 ∨ ∃ hr : r ≠ 0, f ⟨r, hr⟩ < f ⟨b, hb⟩)

def MaxInequality {R : Type u} [CommRing R] (f : Nonzero R → ℕ) : Prop :=
  ∀ (a b : Nonzero R) (hab : (a : R) + (b : R) ≠ 0),
    f ⟨(a : R) + (b : R), hab⟩ ≤ max (f a) (f b)

def UltraEuclidean {R : Type u} [CommRing R] (f : Nonzero R → ℕ) : Prop :=
  Euclidean f ∧ MaxInequality f

def nonzeroMul {R : Type u} [CommRing R] [IsDomain R]
    (a c : Nonzero R) : Nonzero R :=
  ⟨(a : R) * (c : R), mul_ne_zero a.property c.property⟩

private theorem multipleValue_exists {R : Type u} [CommRing R] [IsDomain R]
    (f : Nonzero R → ℕ) (a : Nonzero R) :
    ∃ n : ℕ, ∃ c : Nonzero R, f (nonzeroMul a c) = n :=
  ⟨f (nonzeroMul a ⟨1, one_ne_zero⟩), ⟨1, one_ne_zero⟩, rfl⟩

/-- The attained minimum over every nonzero multiplier. -/
def refinement {R : Type u} [CommRing R] [IsDomain R]
    (f : Nonzero R → ℕ) (a : Nonzero R) : ℕ :=
  @Nat.find _ (Classical.decPred _) (multipleValue_exists f a)

private theorem refinement_isLeast {R : Type u} [CommRing R] [IsDomain R]
    (f : Nonzero R → ℕ) (a : Nonzero R) :
    IsLeast {n : ℕ | ∃ c : Nonzero R, f (nonzeroMul a c) = n} (refinement f a) :=
  ⟨@Nat.find_spec _ (Classical.decPred _) (multipleValue_exists f a),
    fun _ hn => @Nat.find_min' _ (Classical.decPred _) (multipleValue_exists f a) _ hn⟩

/-- The universal implication from §5, with the definitions in §§2.1, 2.5 and 2.8. -/
def claim : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (f : Nonzero R → ℕ),
    UltraEuclidean f → UltraEuclidean (refinement f)

abbrev F₂ := ZMod 2
abbrev Laurent := LaurentPolynomial F₂

open LaurentPolynomial

def lower (n : ℕ) : ℤ := -((n : ℤ) / 2)
def upper (n : ℕ) : ℤ := ((n : ℤ) + 1) / 2

/-- The support is contained in the closed integer window of width n. -/
def InWindow (p : Laurent) (n : ℕ) : Prop :=
  ∀ i ∈ p.coeff.support, lower n ≤ i ∧ i ≤ upper n

private theorem window_exists (p : Laurent) : ∃ n, InWindow p n := by
  let bound := p.coeff.support.sup Int.natAbs
  refine ⟨2 * bound, fun i hi => ?_⟩
  have h : i.natAbs ≤ bound := Finset.le_sup hi
  have hp : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
  have hn : -i ≤ (i.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -i))
  unfold lower upper
  omega

def windowValue (p : Nonzero Laurent) : ℕ :=
  @Nat.find _ (Classical.decPred _) (window_exists p.val)

theorem windowValue_isLeast (p : Nonzero Laurent) :
    IsLeast {n : ℕ | InWindow p.val n} (windowValue p) :=
  ⟨@Nat.find_spec _ (Classical.decPred _) (window_exists p.val),
    fun _ hn => @Nat.find_min' _ (Classical.decPred _) (window_exists p.val) _ hn⟩

private theorem InWindow.mono {p : Laurent} {m n : ℕ} (hmn : m ≤ n)
    (hp : InWindow p m) : InWindow p n := by
  intro i hi
  obtain ⟨hl, hu⟩ := hp i hi
  unfold lower upper at *
  omega

private theorem InWindow.add {p q : Laurent} {n : ℕ}
    (hp : InWindow p n) (hq : InWindow q n) : InWindow (p + q) n := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_add] at hi
  exact (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hp i) (hq i)

private theorem windowValue_max : MaxInequality windowValue := by
  intro a b hab
  apply (windowValue_isLeast ⟨(a : Laurent) + (b : Laurent), hab⟩).2
  exact ((windowValue_isLeast a).1.mono (le_max_left _ _)).add
    ((windowValue_isLeast b).1.mono (le_max_right _ _))

private theorem binary_eq_one {a : F₂} (ha : a ≠ 0) : a = 1 := by
  have hlt := ZMod.val_lt a
  have hn := (ZMod.val_ne_zero a).2 ha
  exact (ZMod.val_eq_one (by decide) a).1 (by omega)

private theorem mem_support_T {i e : ℤ} (hi : i ∈ (T e : Laurent).coeff.support) :
    i = e := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero] at hi
  exact Finset.mem_singleton.mp hi

private theorem windowValue_one : windowValue (⟨1, one_ne_zero⟩ : Nonzero Laurent) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (windowValue_isLeast _).2
  intro i hi
  change i ∈ (1 : Laurent).coeff.support at hi
  rw [← T_zero] at hi
  rw [mem_support_T hi]
  simp [lower, upper]

private theorem eq_one_of_windowValue_zero (p : Nonzero Laurent) (hp : windowValue p = 0) :
    p.val = 1 := by
  have inside : InWindow p.val 0 := hp ▸ (windowValue_isLeast p).1
  have index_zero : ∀ i ∈ p.val.coeff.support, i = 0 := by
    intro i hi
    obtain ⟨hl, hu⟩ := inside i hi
    have hl₀ : lower 0 = 0 := by decide
    have hu₀ : upper 0 = 0 := by decide
    omega
  have nonempty : p.val.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 (fun h => p.property (AddMonoidAlgebra.coeff_eq_zero.mp h))
  obtain ⟨i, hi⟩ := nonempty
  have h₀ : p.val.coeff 0 ≠ 0 := Finsupp.mem_support_iff.mp (index_zero i hi ▸ hi)
  apply LaurentPolynomial.ext
  intro j
  rw [← T_zero, T_apply]
  by_cases hj : j = 0
  · subst j
    simpa using binary_eq_one h₀
  · rw [ite_eq_right (Ne.symm hj)]
    exact Finsupp.notMem_support_iff.mp (fun hj' => hj (index_zero j hj'))

def oneTerm : Nonzero Laurent := ⟨1, one_ne_zero⟩
def variableTerm : Nonzero Laurent := ⟨T 1, (isUnit_T 1).ne_zero⟩
private def inverseTerm : Nonzero Laurent := ⟨T (-1), (isUnit_T (-1)).ne_zero⟩

private theorem one_add_T_ne_zero : (1 + T 1 : Laurent) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Laurent => p.coeff 0) h
  rw [← T_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply, T_apply] at hc
  simp at hc

def sumTerm : Nonzero Laurent := ⟨1 + T 1, one_add_T_ne_zero⟩

private theorem windowValue_sum_le : windowValue sumTerm ≤ 1 := by
  apply (windowValue_isLeast sumTerm).2
  intro i hi
  change i ∈ (1 + T 1 : Laurent).coeff.support at hi
  rw [← T_zero, AddMonoidAlgebra.coeff_add] at hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
  · rw [mem_support_T h]
    decide
  · rw [mem_support_T h]
    decide

private def evalAtOne : Laurent →+* F₂ :=
  LaurentPolynomial.eval₂ (RingHom.id F₂) (1 : F₂ˣ)

private theorem evalAtOne_sum : evalAtOne (1 + T 1) = 0 := by
  rw [evalAtOne, map_add, map_one, eval₂_T]
  decide

private theorem windowValue_one_add_T : windowValue sumTerm = 1 := by
  have hn : windowValue sumTerm ≠ 0 := by
    intro h
    have he : (1 + T 1 : Laurent) = 1 := eq_one_of_windowValue_zero sumTerm h
    have hm := congrArg evalAtOne he
    rw [evalAtOne_sum, map_one] at hm
    exact zero_ne_one hm
  have hle := windowValue_sum_le
  omega

private theorem refinement_one : refinement windowValue oneTerm = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (refinement_isLeast windowValue oneTerm).2
    ⟨oneTerm, by simpa [nonzeroMul, oneTerm] using windowValue_one⟩

private theorem refinement_T : refinement windowValue variableTerm = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (refinement_isLeast windowValue variableTerm).2
  refine ⟨inverseTerm, ?_⟩
  have he : nonzeroMul variableTerm inverseTerm = oneTerm := by
    apply Subtype.ext
    change T 1 * T (-1) = (1 : Laurent)
    rw [← T_add]
    exact T_zero
  rw [he]
  exact windowValue_one

private theorem refinement_one_add_T : refinement windowValue sumTerm = 1 := by
  have hle : refinement windowValue sumTerm ≤ 1 :=
    ((refinement_isLeast windowValue sumTerm).2
      ⟨oneTerm, show windowValue (nonzeroMul sumTerm oneTerm) = _ from
        congrArg windowValue (Subtype.ext (mul_one sumTerm.val))⟩).trans windowValue_one_add_T.le
  have hn : refinement windowValue sumTerm ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := (refinement_isLeast windowValue sumTerm).1
    have he := eq_one_of_windowValue_zero (nonzeroMul sumTerm c) (hc.trans h)
    change (1 + T 1) * c.val = (1 : Laurent) at he
    have hm := congrArg evalAtOne he
    rw [map_mul, evalAtOne_sum, zero_mul, map_one] at hm
    exact zero_ne_one hm
  omega

private theorem refinement_fails_max : ¬ MaxInequality (refinement windowValue) := by
  intro h
  have hle : refinement windowValue sumTerm ≤
      max (refinement windowValue oneTerm) (refinement windowValue variableTerm) :=
    h oneTerm variableTerm one_add_T_ne_zero
  rw [refinement_one_add_T, refinement_one, refinement_T] at hle
  omega

private theorem coeff_mul_T (p : Laurent) (i m : ℤ) :
    (p * T m).coeff i = p.coeff (i - m) := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

private theorem coeff_toLaurent_nat (p : Polynomial F₂) (i : ℕ) :
    p.toLaurent.coeff (i : ℤ) = p.coeff i := by
  change p.toLaurent.coeff ((Nat.castEmbedding : ℕ ↪ ℤ) i) = p.coeff i
  rw [coeff_toLaurent, Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective,
    Polynomial.toFinsupp_apply]

private theorem toLaurent_trunc_of_nonnegative_support (p : Laurent)
    (h : ∀ i : ℤ, i < 0 → p.coeff i = 0) : (trunc p).toLaurent = p := by
  apply LaurentPolynomial.ext
  intro i
  by_cases hl : 0 ≤ i
  · lift i to ℕ using hl
    rw [coeff_toLaurent_nat]
    rfl
  · rw [h i (lt_of_not_ge hl), coeff_toLaurent]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨n, hn⟩
    change (n : ℤ) = i at hn
    omega

/-- Translating the least support exponent to zero produces a monic ordinary
polynomial with constant term one. Its degree bounds the original value below. -/
private theorem normalize_divisor (b : Nonzero Laurent) :
    ∃ (m : ℤ) (g : Polynomial F₂), g.toLaurent = b.val * T (-m) ∧
      g.Monic ∧ g.coeff 0 = 1 ∧ g.natDegree ≤ windowValue b := by
  have nonempty : b.val.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 (fun h => b.property (AddMonoidAlgebra.coeff_eq_zero.mp h))
  let m := b.val.coeff.support.min' nonempty
  have hm : m ∈ b.val.coeff.support := Finset.min'_mem _ _
  let g := trunc (b.val * T (-m))
  have hg : g.toLaurent = b.val * T (-m) := by
    apply toLaurent_trunc_of_nonnegative_support
    intro i hi
    rw [coeff_mul_T]
    apply Finsupp.notMem_support_iff.mp
    intro hs
    have := Finset.min'_le _ _ hs
    change m ≤ i - -m at this
    omega
  have hg₀ : g.coeff 0 = 1 := by
    apply binary_eq_one
    rw [← coeff_toLaurent_nat, hg, coeff_mul_T]
    change b.val.coeff (0 - -m) ≠ 0
    simpa using Finsupp.mem_support_iff.mp hm
  have hgne : g ≠ 0 := by
    intro hz
    simp [hz] at hg₀
  refine ⟨m, g, hg, binary_eq_one (Polynomial.leadingCoeff_ne_zero.mpr hgne), hg₀, ?_⟩
  have htop : (g.natDegree : ℤ) + m ∈ b.val.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have ht := Polynomial.mem_support_iff.mp (Polynomial.natDegree_mem_support_of_nonzero hgne)
    rw [← coeff_toLaurent_nat, hg, coeff_mul_T] at ht
    simpa only [sub_neg_eq_add] using ht
  have hlow := ((windowValue_isLeast b).1 m hm).1
  have hhigh := ((windowValue_isLeast b).1 _ htop).2
  unfold lower at hlow
  unfold upper at hhigh
  omega

private abbrev modDivisor (b : Laurent) := Laurent ⧸ Ideal.span ({b} : Set Laurent)

abbrev residue (b : Laurent) : Laurent →+* modDivisor b :=
  Ideal.Quotient.mk (Ideal.span {b})

/-- The normalized divisor has the form 1 + X * g.divX, so -g.divX
represents the inverse of T in the quotient by b. -/
private theorem inverse_representative {b : Laurent} {m : ℤ} {g : Polynomial F₂}
    (hg : g.toLaurent = b * T (-m)) (hg₀ : g.coeff 0 = 1) :
    residue b ((-g.divX).toLaurent) = residue b (T (-1)) := by
  have hb : residue b b = 0 := (Ideal.Quotient.eq_zero_iff_dvd b b).2 (dvd_refl b)
  have hz : residue b g.toLaurent = 0 := by rw [hg, map_mul, hb, zero_mul]
  have h : residue b (T 1) * residue b g.divX.toLaurent + 1 = 0 := by
    have hdiv : Polynomial.X * g.divX + 1 = g := by
      simpa only [hg₀, map_one] using g.X_mul_divX_add
    simpa only [map_add, map_mul, Polynomial.toLaurent_X, map_one, hz] using
      congrArg (fun p : Polynomial F₂ => residue b p.toLaurent) hdiv
  have he : residue b (T 1) * residue b ((-g.divX).toLaurent) = 1 := by
    rw [map_neg, map_neg]
    calc
      _ = -(residue b (T 1) * residue b g.divX.toLaurent) :=
        mul_neg (residue b (T 1)) (residue b g.divX.toLaurent)
      _ = 1 := by rw [eq_neg_of_add_eq_zero_left h, neg_neg]
  calc
    residue b ((-g.divX).toLaurent) =
        (residue b (T (-1)) * residue b (T 1)) * residue b ((-g.divX).toLaurent) := by
      rw [← map_mul, ← T_add, show (-1 : ℤ) + 1 = 0 by decide, T_zero, map_one, one_mul]
    _ = residue b (T (-1)) := by rw [mul_assoc, he, mul_one]

private theorem polynomial_representative {b : Laurent} {h : Polynomial F₂}
    (hinv : residue b h.toLaurent = residue b (T (-1))) (a : Laurent) :
    ∃ p : Polynomial F₂, residue b p.toLaurent = residue b a := by
  induction a using LaurentPolynomial.induction_on_mul_T with
  | _ p n =>
    refine ⟨p * h ^ n, ?_⟩
    have hp : (T (-1) : Laurent) ^ n = T (-(n : ℤ)) := by simp [T_pow]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hinv, ← map_pow, hp]

private theorem shifted_support {s : Polynomial F₂} {n : ℕ} (hs : s.natDegree ≤ n) :
    InWindow (s.toLaurent * T (lower n)) n := by
  intro i hi
  have h := Finsupp.mem_support_iff.mp hi
  rw [coeff_mul_T, ← Finsupp.mem_support_iff, support_coeff_toLaurent] at h
  obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp h
  change (j : ℤ) = i - lower n at hji
  have hjn := (Polynomial.le_natDegree_of_mem_supp j hj).trans hs
  unfold lower upper at *
  omega

/-- Shift into the centered interval, divide a polynomial representative by the
normalized monic divisor, then shift the remainder back. -/
private theorem windowValue_euclidean : Euclidean windowValue := by
  intro a b hb
  obtain ⟨m, g, hg, hmonic, hg₀, hwidth⟩ := normalize_divisor ⟨b, hb⟩
  let n := g.natDegree - 1
  let L := lower n
  obtain ⟨p, hp⟩ := polynomial_representative (inverse_representative hg hg₀) (a * T (-L))
  let s := p %ₘ g
  let r := s.toLaurent * T L
  have hz : residue b g.toLaurent = 0 := by
    have hbq : residue b b = 0 := (Ideal.Quotient.eq_zero_iff_dvd b b).2 (dvd_refl b)
    rw [hg, map_mul, hbq, zero_mul]
  have hs : residue b s.toLaurent = residue b (a * T (-L)) := by
    change residue b ((p %ₘ g).toLaurent) = _
    rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_sub, map_mul, map_mul,
      hz, zero_mul, sub_zero, hp]
  have hr : residue b r = residue b a := by
    dsimp only [r]
    rw [map_mul, hs, ← map_mul, mul_T_assoc, neg_add_cancel, T_zero, mul_one]
  have hdvd : b ∣ a - r := (Ideal.Quotient.eq_zero_iff_dvd b (a - r)).mp (by
    rw [map_sub, hr, sub_self])
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, r, ?_, ?_⟩
  · rw [mul_comm q b]
    exact (sub_eq_iff_eq_add.mp hq)
  · by_cases hr₀ : r = 0
    · exact Or.inl hr₀
    · have hgone : g ≠ 1 := by
        intro h
        apply hr₀
        simp [r, s, h, Polynomial.modByMonic_one]
      have hdegree := Polynomial.natDegree_modByMonic_lt p hmonic hgone
      have hsle : s.natDegree ≤ n := by
        change s.natDegree < g.natDegree at hdegree
        dsimp only [n]
        omega
      have hle := (windowValue_isLeast ⟨r, hr₀⟩).2 (shifted_support hsle)
      exact Or.inr ⟨hr₀, lt_of_le_of_lt hle (by
        change g.natDegree - 1 < windowValue ⟨b, hb⟩
        omega)⟩

private theorem windowValue_ultraEuclidean : UltraEuclidean windowValue :=
  ⟨windowValue_euclidean, windowValue_max⟩

/-- Literal negation of the universal refinement conjecture, using the actual Laurent ring. -/
theorem result : ¬ claim := by
  intro h
  exact refinement_fails_max (h Laurent windowValue windowValue_ultraEuclidean).2

end D5.S0.Certificates.Algebra.SekhonUltraEuclideanRefutation

end
