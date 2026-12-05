/- GID: D5/S3/CharacterSums/WanDegreeCounts
   generality: G
   mirror-B: D5/B/S3/CharacterSums/WanDegreeCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced trace words give the vanishing count at every polynomial degree. -/

import D5.S3.CharacterSums.CompleteWeightEnumerator
import D5.S3.CharacterSums.TraceEvaluationCode
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.MvPolynomial.Coeff

/-! Wan’s degree distribution for vanishing standard additive-character sums.
The cumulative count is a complete weight enumerator coefficient times the number of lifts. -/

open scoped BigOperators Matrix Polynomial

namespace D5.S3.CharacterSums.WanDegreeCounts

open D5.S3.CharacterSums.CompleteWeightEnumerator D5.S3.CharacterSums.TraceEvaluationCode

private theorem sum_primitive_pow_eq_zero_iff_symbol_counts {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (word : ι → ZMod p) :
    (∑ x, ζ ^ (word x).val) = 0 ↔
      ∀ k : ZMod p, (Finset.univ.filter fun x => word x = k).card = Fintype.card ι / p := by
  classical
  let label (x : ι) : Fin p := ⟨(word x).val, ZMod.val_lt _⟩
  let count (i : Fin p) : ℕ := (Finset.univ.filter fun x => label x = i).card
  have hsum : (∑ x, ζ ^ (word x).val) = ∑ i : Fin p, (count i : K) * ζ ^ i.val := by
    calc
      _ = ∑ i : Fin p, ∑ x ∈ Finset.univ.filter (fun x => label x = i), ζ ^ (word x).val :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [count] using (Finset.sum_congr rfl (fun x hx => by
          have hxi : label x = i := (Finset.mem_filter.mp hx).2
          rw [← hxi]) :
            (∑ x ∈ Finset.univ.filter (fun x => label x = i), ζ ^ (word x).val) =
              ∑ _x ∈ Finset.univ.filter (fun x => label x = i), ζ ^ i.val)
  have hcount (k : ZMod p) :
      count ⟨k.val, ZMod.val_lt k⟩ = (Finset.univ.filter fun x => word x = k).card := by
    dsimp only [count]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact Fin.ext_iff.trans (ZMod.val_injective p).eq_iff
  rw [hsum]
  have hcycl := hζ.sum_eq_zero_iff_forall_eq_int (Fact.out : p.Prime) (fun i => (count i : ℤ))
  simp only [Int.cast_natCast, Nat.cast_inj] at hcycl
  rw [hcycl]
  constructor
  · intro h k
    have hcard : Fintype.card ι = p * count ⟨k.val, ZMod.val_lt k⟩ := by
      calc
        _ = ∑ i : Fin p, count i :=
          Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        _ = _ := by simp [h _ (⟨k.val, ZMod.val_lt k⟩ : Fin p)]
    rw [← hcount, hcard]
    exact (Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos).symm
  · intro h i j
    have hi (a : Fin p) : count a = Fintype.card ι / p := by
      simpa only [ZMod.val_natCast_of_lt a.isLt] using
        (hcount (a.val : ZMod p)).trans (h (a.val : ZMod p))
    exact (hi i).trans (hi j).symm

/-- The standard additive character sum vanishes exactly when the absolute trace of
the polynomial evaluation takes each prime-field value equally often. -/
private theorem polynomial_trace_sum_eq_zero_iff_balanced {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (f : Polynomial F) :
    (∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (f.eval x)).val) = 0 ↔
      ∀ k : ZMod p,
        (Finset.univ.filter fun x : F => Algebra.trace (ZMod p) F (f.eval x) = k).card =
          Fintype.card F / p :=
  sum_primitive_pow_eq_zero_iff_symbol_counts hζ fun x => Algebra.trace (ZMod p) F (f.eval x)

/-- The complete weight enumerator exponent for the balanced prime-field composition. -/
noncomputable def balancedComposition (p n : ℕ) [NeZero p] : ZMod p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n / p)

private theorem polynomial_trace_sum_eq_zero_iff_composition {p : ℕ} [Fact p.Prime]
    {F K : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (f : Polynomial F) :
    (∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (f.eval x)).val) = 0 ↔
      wordComposition (fun x : F => Algebra.trace (ZMod p) F (f.eval x)) =
        balancedComposition p (Fintype.card F) := by
  classical
  rw [polynomial_trace_sum_eq_zero_iff_balanced hζ f, DFunLike.ext_iff]
  simp only [wordComposition_apply, balancedComposition, Finsupp.coe_equivFunOnFinite_symm]
  apply forall_congr'
  intro a
  apply iff_of_eq
  congr 2
  ext x
  simp only [Finset.mem_filter]

open scoped Classical in
/-- The balanced coefficient of a prime-field code from its dot-product dual and a
literal primitive root of unity. -/
private theorem balanced_coeff_dualWeightEnumeratorTransform {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] {p : ℕ} [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (C : Submodule (ZMod p) (ι → ZMod p)) :
    (dualWeightEnumeratorTransform C (AddChar.zmodChar p hζ.pow_eq_one)).coeff
        (balancedComposition p (Fintype.card ι)) / (Fintype.card (dotProductDual C) : K) =
      ((Finset.univ.filter fun w : C =>
        wordComposition (w : ι → ZMod p) = balancedComposition p (Fintype.card ι)).card : K) := by
  have hψ : AddChar.zmodChar p hζ.pow_eq_one ≠ 1 := by
    apply (AddChar.zmod_char_ne_one_iff p _).2
    rw [← Nat.cast_one, AddChar.zmodChar_apply', pow_one]
    exact hζ.ne_one (Fact.out : p.Prime).one_lt
  convert coeff_dualWeightEnumeratorTransform_div_card C _ hψ
    (balancedComposition p (Fintype.card ι)) using 1
  congr 2
  ext w
  simp only [Finset.mem_filter]

section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {F : Type*} [Field F] [Fintype F] [CharP F p]
variable {E : Type*} [Field E] [CharZero E]

local instance : Algebra (ZMod p) F := ZMod.algebra F p

local notation "q" => Fintype.card F
local notation "m" => Module.finrank (ZMod p) F
local notation "d[" r "]" => Finset.card (orbitLabels (ZMod p) F r)

/-- The absolute-trace character sum with the specified primitive root. -/
private noncomputable def traceCharacterSum (ζ : E) (f : F[X]) : E :=
  ∑ x : F, ζ ^ (Algebra.trace (ZMod p) F (f.eval x)).val

/-- The dual words read from the reflected exponent labels. At and above the last
cutoff the only word is zero. The coefficients are those of the unique interpolant
of the prime-field word embedded in the extension field. -/
def ReflectedWord (p : ℕ) (F : Type*) [Fact p.Prime] [Field F] [Fintype F] [CharP F p]
    (r : ℕ) (u : F → ZMod p) : Prop :=
  if r < last F then
    ∀ j ∉ dualOrbitLabels (ZMod p) F r,
      (interpolate (algebraMap (ZMod p) F ∘ u)).coeff j = 0
  else u = 0

omit [Fintype F] in
private theorem degree_le_of_degreeLT {r : ℕ} {f : F[X]}
    (hf : f ∈ Polynomial.degreeLT F (r + 1)) : f.degree ≤ (r : WithBot ℕ) := by
  simpa only [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE] using hf

private theorem traceCode_mono {r s : ℕ} (h : r ≤ s) :
    traceCode (ZMod p) F r ≤ traceCode (ZMod p) F s := by
  rintro _ ⟨P, rfl⟩
  refine ⟨⟨P.val, ?_⟩, rfl⟩
  rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
  exact (degree_le_of_degreeLT P.property).trans (WithBot.coe_le_coe.mpr h)

private theorem mem_dual_iff_reflectedWord (r : ℕ) (u : F → ZMod p) :
    u ∈ dotProductDual (traceCode (ZMod p) F r) ↔ ReflectedWord p F r u := by
  have hmem (s : ℕ) : u ∈ dotProductDual (traceCode (ZMod p) F s) ↔ IsTraceDual s u := by
    rw [mem_dotProductDual, IsTraceDual]
    simp only [dotProduct, mul_comm]
  unfold ReflectedWord
  split_ifs with hr
  · exact (hmem r).trans (isTraceDual_iff_orbit_support r hr u)
  · constructor
    · intro h
      apply (isTraceDual_last u).mp
      intro v hv
      exact (hmem r).mp h v (traceCode_mono (Nat.le_of_not_gt hr) hv)
    · rintro rfl
      exact (dotProductDual _).zero_mem

open scoped Classical in
private theorem card_traceCodeDual (r : ℕ) :
    Fintype.card (dotProductDual (traceCode (ZMod p) F r)) = p ^ (q - d[r]) := by
  let B : LinearMap.BilinForm (ZMod p) (F → ZMod p) := dotProductBilin (ZMod p) (ZMod p)
  have hB : B.Nondegenerate :=
    ⟨fun u hu => dotProduct_eq_zero u hu,
      fun v hv => dotProduct_eq_zero v (fun u => (dotProduct_comm _ _).trans (hv u))⟩
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  change p ^ Module.finrank (ZMod p) (B.orthogonal (traceCode (ZMod p) F r)) = _
  rw [LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card,
    finrank_traceCode]

variable (p F) in
/-- The balanced Fourier coefficient on the reflected dual, normalized by the dual size
and multiplied by the number of polynomial lifts of each trace word. -/
noncomputable def cumulativeFormula (ζ : E) (r : ℕ) : E := by
  classical
  exact (p ^ (m * (r + 1) - d[r]) : ℕ) *
    ((∑ u : {u : F → ZMod p // ReflectedWord p F r u},
        ∏ x : F, ∑ a : ZMod p,
          MvPolynomial.C (ζ ^ (u.val x * a).val) * MvPolynomial.X a).coeff
        (balancedComposition p q) /
      (p ^ (q - d[r]) : ℕ))

private theorem cumulativeFormula_eq_balance_count {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : ℕ) :
    cumulativeFormula p F ζ r = (p ^ (m * (r + 1) - d[r]) : ℕ) *
      (Nat.card {u : traceCode (ZMod p) F r //
        wordComposition u.val = balancedComposition p q} : E) := by
  classical
  let C := traceCode (ZMod p) F r
  let e : dotProductDual C ≃ {u : F → ZMod p // ReflectedWord p F r u} :=
    Equiv.subtypeEquivRight (mem_dual_iff_reflectedWord r)
  have hsum := Fintype.sum_equiv e
    (fun u => ∏ x : F, ∑ a : ZMod p,
      MvPolynomial.C (ζ ^ (u.val x * a).val) * MvPolynomial.X a)
    (fun u => ∏ x : F, ∑ a : ZMod p,
      MvPolynomial.C (ζ ^ (u.val x * a).val) * MvPolynomial.X a)
    (fun _ => rfl)
  unfold cumulativeFormula
  rw [← hsum, ← card_traceCodeDual, Nat.card_eq_fintype_card]
  congr 1
  rw [Fintype.card_of_subtype (Finset.univ.filter
    fun u : C => wordComposition u.val = balancedComposition p q) (by simp)]
  exact balanced_coeff_dualWeightEnumeratorTransform hζ C

private theorem card_cumulative {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : ℕ) :
    (Nat.card {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ traceCharacterSum ζ f = 0} : E) =
      cumulativeFormula p F ζ r := by
  classical
  let B := {u : traceCode (ZMod p) F r // wordComposition u.val = balancedComposition p q}
  let A := {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ traceCharacterSum ζ f = 0}
  let ev := traceEval (ZMod p) F r
  let ofA (f : A) : Polynomial.degreeLT F (r + 1) := ⟨f.val, by
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact f.prop.1⟩
  let word (f : A) : B := ⟨⟨ev (ofA f), ⟨ofA f, rfl⟩⟩,
    (polynomial_trace_sum_eq_zero_iff_composition hζ f.val).mp f.prop.2⟩
  let fiberEquiv (u : B) : {f : A // word f = u} ≃
      {P : Polynomial.degreeLT F (r + 1) // ev P = u.val.val} :=
    { toFun := fun f => ⟨ofA f.val, congrArg (fun w : B => w.val.val) f.prop⟩
      invFun := fun P =>
        ⟨⟨P.val.val, degree_le_of_degreeLT P.val.prop,
          (polynomial_trace_sum_eq_zero_iff_composition hζ _).mpr (by
            change wordComposition (ev P.val) = _
            rw [P.prop]
            exact u.prop)⟩,
          Subtype.ext (Subtype.ext P.prop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (Equiv.sigmaFiberEquiv word).symm.trans
    (Equiv.sigmaCongrRight fiberEquiv)
  have : Finite (Polynomial.degreeLT F (r + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLT.basis F (r + 1)).equivFun.toEquiv.symm
  change (Nat.card A : E) = _
  rw [Nat.card_congr e, Nat.card_sigma, cumulativeFormula_eq_balance_count hζ]
  have hsize (u : B) : Nat.card {P : Polynomial.degreeLT F (r + 1) // ev P = u.val.val} =
      p ^ (m * (r + 1) - d[r]) := by
    simpa only [ZMod.card] using card_traceEval_fiber r u.val.val u.val.prop
  simp_rw [hsize]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_mul, mul_comm]
  rw [Nat.card_eq_fintype_card]
  rfl

private theorem traceCharacterSum_ne_zero_of_degree_le_zero {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    {f : F[X]} (hf : f.degree ≤ 0) : traceCharacterSum ζ f ≠ 0 := by
  rw [Polynomial.eq_C_of_degree_le_zero hf]
  have hp := (Fact.out : p.Prime).ne_zero
  have hz : ζ ≠ 0 := by
    intro h
    simpa [h, hp] using hζ.pow_eq_one
  simpa [traceCharacterSum] using
    mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : q ≠ 0))
      (pow_ne_zero (Algebra.trace (ZMod p) F (f.coeff 0)).val hz)

private theorem card_degree_zero {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    Nat.card {f : F[X] // f.degree = 0 ∧ traceCharacterSum ζ f = 0} = 0 := by
  let : IsEmpty {f : F[X] // f.degree = 0 ∧ traceCharacterSum ζ f = 0} :=
    ⟨fun f => traceCharacterSum_ne_zero_of_degree_le_zero hζ f.prop.1.le f.prop.2⟩
  exact Nat.card_of_isEmpty

private theorem cumulativeFormula_zero {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    cumulativeFormula p F ζ 0 = 0 := by
  rw [← card_cumulative hζ 0]
  let : IsEmpty {f : F[X] // f.degree ≤ (0 : WithBot ℕ) ∧ traceCharacterSum ζ f = 0} :=
    ⟨fun f => traceCharacterSum_ne_zero_of_degree_le_zero hζ f.prop.1 f.prop.2⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

private theorem card_degree_succ {ζ : E} (hζ : IsPrimitiveRoot ζ p) (r : ℕ) :
    (Nat.card {f : F[X] // f.degree = ((r + 1 : ℕ) : WithBot ℕ) ∧
        traceCharacterSum ζ f = 0} : E) =
      cumulativeFormula p F ζ (r + 1) - cumulativeFormula p F ζ r := by
  classical
  let A := {f : F[X] // f.degree ≤ ((r + 1 : ℕ) : WithBot ℕ) ∧ traceCharacterSum ζ f = 0}
  let L := {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ traceCharacterSum ζ f = 0}
  let R := {f : F[X] // f.degree = ((r + 1 : ℕ) : WithBot ℕ) ∧ traceCharacterSum ζ f = 0}
  let upperCutoff (f : A) : Polynomial.degreeLT F (r + 1 + 1) := ⟨f.val, by
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact f.prop.1⟩
  have : Finite (Polynomial.degreeLT F (r + 1 + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLT.basis F (r + 1 + 1)).equivFun.toEquiv.symm
  have : Finite A := Finite.of_injective upperCutoff (fun _ _ h =>
    Subtype.ext (congrArg (fun f : Polynomial.degreeLT F (r + 1 + 1) => f.val) h))
  let eL : {f : A // f.val.degree ≤ (r : WithBot ℕ)} ≃ L :=
    { toFun := fun f => ⟨f.val.val, f.prop, f.val.prop.2⟩
      invFun := fun f => ⟨⟨f.val, f.prop.1.trans (WithBot.coe_le_coe.mpr (Nat.le_succ r)),
        f.prop.2⟩, f.prop.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : {f : A // ¬ f.val.degree ≤ (r : WithBot ℕ)} ≃ R :=
    { toFun := fun f => ⟨f.val.val, by
        refine ⟨?_, f.val.prop.2⟩
        have hn : f.val.val ≠ 0 := by
          intro h
          exact f.prop (by simp [h])
        have hd := Polynomial.degree_eq_natDegree hn
        have hupper : f.val.val.natDegree ≤ r + 1 :=
          Polynomial.natDegree_le_iff_degree_le.mpr f.val.prop.1
        have hlower : r < f.val.val.natDegree :=
          Nat.lt_of_not_ge (fun h => f.prop (Polynomial.natDegree_le_iff_degree_le.mp h))
        rw [hd, show f.val.val.natDegree = r + 1 by omega]⟩
      invFun := fun f => ⟨⟨f.val, f.prop.1.le, f.prop.2⟩, by
        intro h
        have hn : f.val ≠ 0 := by
          intro hn
          have hdeg := f.prop.1
          rw [hn, Polynomial.degree_zero] at hdeg
          exact (WithBot.bot_ne_coe (a := r + 1)) hdeg
        have hdeg := f.prop.1
        rw [Polynomial.degree_eq_natDegree hn] at hdeg
        have heq : f.val.natDegree = r + 1 := WithBot.coe_injective hdeg
        have hle := Polynomial.natDegree_le_iff_degree_le.mpr h
        rw [heq] at hle
        exact Nat.not_succ_le_self r hle⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite L := Finite.of_equiv _ eL
  have : Finite R := Finite.of_equiv _ eR
  let e := (Equiv.sumCongr eL eR).symm.trans (Equiv.sumCompl
    fun f : A => f.val.degree ≤ (r : WithBot ℕ))
  have hcard := Nat.card_congr e
  rw [Nat.card_sum] at hcard
  have h := congrArg (fun n : ℕ => (n : E)) hcard
  rw [Nat.cast_add] at h
  change (Nat.card L : E) + (Nat.card R : E) = (Nat.card A : E) at h
  change (Nat.card R : E) = _
  rw [← card_cumulative hζ (r + 1), ← card_cumulative hζ r]
  exact eq_sub_of_add_eq (by rwa [add_comm])

omit [CharZero E] in
private theorem cumulativeFormula_last (ζ : E) :
    cumulativeFormula p F ζ (last F) =
      ((q / p) ^ q * Nat.multinomial Finset.univ (fun _ : ZMod p => q / p) : ℕ) := by
  classical
  have hq : 0 < q := Fintype.card_pos
  have hr : last F + 1 = q := by unfold last; omega
  have hcard : q = p ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hm : 0 < m := Module.finrank_pos
  have hq' : q = p * p ^ (m - 1) := by
    calc
      q = p ^ ((m - 1) + 1) := by rw [show m - 1 + 1 = m by omega, ← hcard]
      _ = p * p ^ (m - 1) := Nat.pow_succ'
  have hdvd : p ∣ q := ⟨_, hq'⟩
  have hdiv : q / p = p ^ (m - 1) := by
    rw [hq', Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  let D := {u : F → ZMod p // ReflectedWord p F (last F) u}
  have hzero (u : D) : u.val = 0 := by
    simpa [ReflectedWord] using u.prop
  let z : D := ⟨0, by simp [ReflectedWord]⟩
  let : Unique D := ⟨⟨z⟩, fun u => Subtype.ext (hzero u)⟩
  have hsum :
      (∑ u : D, ∏ x : F, ∑ a : ZMod p,
        MvPolynomial.C (ζ ^ (u.val x * a).val) * MvPolynomial.X a) =
        (∑ a : ZMod p, (MvPolynomial.X a : MvPolynomial (ZMod p) E)) ^ q := by
    rw [Fintype.sum_unique]
    have hz : (default : D).val = 0 := hzero default
    simp [hz, Finset.prod_const]
  have hbal (a : ZMod p) : balancedComposition p q a = q / p := by
    simp only [balancedComposition, Finsupp.coe_equivFunOnFinite_symm]
  have hdeg : (balancedComposition p q).sum (fun _ k => k) = q := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    simp only [hbal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card]
    exact (Nat.mul_comm p (q / p)).trans (Nat.div_mul_cancel hdvd)
  have hmulti : (balancedComposition p q).multinomial =
      Nat.multinomial Finset.univ (fun _ : ZMod p => q / p) := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact Nat.multinomial_congr fun a _ => hbal a
  unfold cumulativeFormula
  rw [hsum, orbitLabels_last_card (K := ZMod p) (F := F), hr, Nat.sub_self, pow_zero,
    Nat.cast_one, div_one,
    MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left hdeg, hmulti,
    show m * q - q = (m - 1) * q by simpa using (Nat.sub_mul m 1 q).symm,
    pow_mul, ← hdiv, Nat.cast_mul]

omit [CharZero E] in
private theorem prime_root_of_character (ψ : AddChar (ZMod p) E) (hψ : ψ ≠ 1) :
    IsPrimitiveRoot (ψ 1) p := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hpow : ψ 1 ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact ((AddChar.zmod_char_ne_one_iff p ψ).mp hψ (orderOf_eq_one_iff.mp h)).elim
  · exact h

omit [CharZero E] in
private theorem character_apply_eq_pow (ψ : AddChar (ZMod p) E) (a : ZMod p) :
    ψ a = ψ 1 ^ a.val := by
  have ha : a = a.val • (1 : ZMod p) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [ha]
  exact AddChar.map_nsmul_eq_pow ψ _ _

/-- Wan, Problem 5.2. The cumulative count and every exact degree count for the
standard character `ψ ∘ Tr` are given by the balanced Fourier coefficient of the
reflected dual. The terminal cumulative count is the multinomial expression in §5. -/
theorem problem_5_2 (ψ : AddChar (ZMod p) E) (hψ : ψ ≠ 1) :
    let S (f : F[X]) := ∑ x : F, ψ (Algebra.trace (ZMod p) F (f.eval x))
    let U := cumulativeFormula p F (ψ 1)
    (∀ r : ℕ, (Nat.card {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ S f = 0} : E) = U r) ∧
    (Nat.card {f : F[X] // f.degree = 0 ∧ S f = 0} = 0 ∧ U 0 = 0) ∧
    (∀ r : ℕ, (Nat.card {f : F[X] // f.degree = ((r + 1 : ℕ) : WithBot ℕ) ∧
      S f = 0} : E) = U (r + 1) - U r) ∧
    U (last F) = ((q / p) ^ q * Nat.multinomial Finset.univ (fun _ : ZMod p => q / p) : ℕ) := by
  dsimp only
  have hsum (f : F[X]) : (∑ x : F, ψ (Algebra.trace (ZMod p) F (f.eval x))) =
      traceCharacterSum (ψ 1) f :=
    Finset.sum_congr rfl (fun x _ => character_apply_eq_pow ψ _)
  simp_rw [hsum]
  have hζ := prime_root_of_character ψ hψ
  exact ⟨card_cumulative hζ, ⟨card_degree_zero hζ, cumulativeFormula_zero hζ⟩,
    card_degree_succ hζ, cumulativeFormula_last (ψ 1)⟩

end PrimeField

end D5.S3.CharacterSums.WanDegreeCounts
