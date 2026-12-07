/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Rename, mathlib/module/Mathlib.Data.Fin.Tuple.Sort, mathlib/module/Mathlib.RingTheory.Localization.FractionRing]
   utility: none
   digest: Alternating expansions identify integral Schur coefficients of finite chromatic polynomials. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Alternant
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Schur coefficients via the alternant definition

Alternating polynomials decompose into signed orbits of monomials.
Strictly decreasing exponent vectors are exactly the vectors obtained
by adding the staircase to a weakly decreasing nonnegative vector.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

private theorem exponent_injective : Function.Injective (exponent (n := n)) :=
  Finsupp.equivFunOnFinite.symm.injective

private theorem exponent_mapDomain (a : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    (exponent a).mapDomain π = exponent (a ∘ π.symm) := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp

private theorem coeff_alternant_at_perm {a : Fin n → ℕ} (ha : Function.Injective a)
    (π : Equiv.Perm (Fin n)) :
    (alternant a).coeff (exponent (a ∘ π)) = (Equiv.Perm.sign π : ℤ) := by
  classical
  rw [alternant_sum, coeff_sum]
  simp only [coeff_monomial, exponent_injective.eq_iff]
  rw [sum_eq_single π]
  · simp
  · intro τ _ hτ
    refine ite_eq_right (fun h => hτ ?_)
    exact Equiv.ext fun i => ha (congrFun h i)
  · simp

private theorem coeff_alternant_off_orbit (a b : Fin n → ℕ)
    (h : ∀ π : Equiv.Perm (Fin n), a ∘ π ≠ b) :
    (alternant a).coeff (exponent b) = 0 := by
  classical
  rw [alternant_sum, coeff_sum]
  exact sum_eq_zero fun π _ => by rw [coeff_monomial, ite_eq_right (fun he => h π (exponent_injective he))]

private theorem coeff_alternant_diagonal {a b : Fin n → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    (alternant a).coeff (exponent b) = if a = b then 1 else 0 := by
  classical
  by_cases he : a = b
  · subst b
    simpa using coeff_alternant_at_perm ha.injective 1
  · rw [ite_eq_right he]
    refine coeff_alternant_off_orbit a b fun π hπ => he ?_
    have hmono : Antitone (a ∘ π) := hπ ▸ hb.antitone
    simpa using (Tuple.unique_antitone (σ := (1 : Equiv.Perm (Fin n))) ha.antitone hmono).trans hπ

/-- Adding the staircase takes weakly decreasing vectors to strictly decreasing vectors. -/
private theorem strictAnti_shift {lam : Fin n → ℕ} (h : Antitone lam) :
    StrictAnti (fun i => lam i + delta i) := by
  intro i j hij
  have hle := h hij.le
  have hj := j.isLt
  change i.val < j.val at hij
  change lam j + (n - 1 - j.val) < lam i + (n - 1 - i.val)
  omega

private theorem staircase_of_strictAnti {a : Fin n → ℕ} (ha : StrictAnti a) :
    ∃ lam : Fin n → ℕ, Antitone lam ∧ a = fun i => lam i + delta i := by
  have hgap (i j : Fin n) (hij : i ≤ j) : a j + (j.val - i.val) ≤ a i := by
    generalize hk : j.val - i.val = k
    induction k generalizing j with
    | zero =>
      simpa using ha.antitone hij
    | succ k ih =>
      have hjpos : j.val > 0 := by omega
      let p : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hp : p.val = j.val - 1 := rfl
      have hip : i ≤ p := show i.val ≤ p.val by omega
      have hpj : p < j := show p.val < j.val by omega
      have h₁ := ih p hip (by omega)
      have h₂ := ha hpj
      omega
  have hlower (i : Fin n) : delta i ≤ a i := by
    let last : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
    have hlast : last.val = n - 1 := rfl
    have hi : i ≤ last := show i.val ≤ last.val by have := i.isLt; omega
    have := hgap i last hi
    unfold delta
    omega
  refine ⟨fun i => a i - delta i, ?_, funext fun i => by
    simpa using (Nat.sub_add_cancel (hlower i)).symm⟩
  intro i j hij
  have := hgap i j hij
  have hi := hlower i
  have hj := hlower j
  have hj' := j.isLt
  change i.val ≤ j.val at hij
  change a j - (n - 1 - j.val) ≤ a i - (n - 1 - i.val)
  unfold delta at hi hj
  omega

/-- The coefficient of the staircase monomial in the Vandermonde is one. -/
private theorem vandermonde_ne_zero (n : ℕ) : vandermonde n ≠ 0 := by
  intro h
  have hd : StrictAnti (delta (n := n)) := by
    simpa using strictAnti_shift (lam := fun _ : Fin n => 0) (fun _ _ _ => le_rfl)
  have hc := coeff_alternant_at_perm hd.injective (1 : Equiv.Perm (Fin n))
  change (vandermonde n).coeff _ = _ at hc
  rw [h] at hc
  simp at hc

/-- The finite-variable Schur alternant quotient, viewed in the fraction field of the
integer polynomial ring. -/
noncomputable def schur (lam : Fin n → ℕ) : FractionRing (MvPolynomial (Fin n) ℤ) :=
  algebraMap _ _ (alternant (fun i => lam i + delta i)) /
    algebraMap _ _ (vandermonde n)

/-- The coefficient functional dual to the Schur alternant quotients. -/
noncomputable def schurCoefficient (p : MvPolynomial (Fin n) ℤ) (lam : Fin n → ℕ) : ℤ :=
  (vandermonde n * p).coeff (exponent fun i => lam i + delta i)

/-- In every finite expansion into the Schur alternant quotients, the scalar of a
weakly decreasing index is the corresponding alternant coefficient. -/
theorem schurCoefficient_eq_of_expansion
    {p : MvPolynomial (Fin n) ℤ} {s : Finset (Fin n → ℕ)} {c : (Fin n → ℕ) → ℤ}
    (hs : ∀ lam ∈ s, Antitone lam)
    (hex : algebraMap _ (FractionRing (MvPolynomial (Fin n) ℤ)) p =
      ∑ lam ∈ s, algebraMap ℤ _ (c lam) * schur lam)
    {lam : Fin n → ℕ} (hlam : Antitone lam) :
    schurCoefficient p lam = if lam ∈ s then c lam else 0 := by
  classical
  let K := FractionRing (MvPolynomial (Fin n) ℤ)
  let ι : MvPolynomial (Fin n) ℤ →+* K := algebraMap _ _
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hd : ι (vandermonde n) ≠ 0 := fun he => vandermonde_ne_zero n (hinj (he.trans ι.map_zero.symm))
  have he : vandermonde n * p =
      ∑ a ∈ s, C (c a) * alternant (fun i => a i + delta i) := by
    apply hinj
    change ι p = _ at hex
    rw [map_mul, hex, mul_sum, map_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul]
    change ι (vandermonde n) *
        (algebraMap ℤ K (c a) * (ι (alternant (fun i => a i + delta i)) / ι (vandermonde n))) =
      ι (C (c a)) * ι (alternant (fun i => a i + delta i))
    have hc : ι (C (c a)) = algebraMap ℤ K (c a) := by simp [ι]
    rw [hc]
    rw [mul_comm (ι (vandermonde n)), mul_assoc, div_mul_cancel₀ _ hd]
  rw [schurCoefficient, he, coeff_sum]
  have hh (a : Fin n → ℕ) (ha : a ∈ s) :
      (C (c a) * alternant (fun i => a i + delta i)).coeff
          (exponent fun i => lam i + delta i) = if a = lam then c a else 0 := by
    rw [coeff_C_mul, coeff_alternant_diagonal (strictAnti_shift (hs a ha)) (strictAnti_shift hlam)]
    by_cases h : a = lam
    · simp [h]
    · have h' : (fun i => a i + delta i) ≠ fun i => lam i + delta i := by
        intro heq
        exact h (funext fun i => Nat.add_right_cancel (congrFun heq i))
      simp [h, h']
  rw [sum_congr rfl hh]
  simp [sum_ite_eq']

private theorem rename_alternant (a : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    rename π (alternant a) = C (Equiv.Perm.sign π : ℤ) * alternant a := by
  rw [alternant, (rename π : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).map_det]
  rw [show (rename π : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).mapMatrix
      (Matrix.of fun i j => (X j : MvPolynomial (Fin n) ℤ) ^ a i) =
        (Matrix.of fun i j => (X j : MvPolynomial (Fin n) ℤ) ^ a i).submatrix id π from by
          ext i j
          simp [Matrix.submatrix_apply]]
  rw [Matrix.det_permute']
  simp

private def relabelColoring {V : Type*} {G : SimpleGraph V} (π : Equiv.Perm (Fin n))
    (c : G.Coloring (Fin n)) : G.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v => π (c v)) fun h he => c.valid h (π.injective he)

private theorem rename_chromatic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : Equiv.Perm (Fin n)) :
    rename π (chromatic G n) = chromatic G n := by
  classical
  unfold chromatic
  rw [map_sum]
  let e : G.Coloring (Fin n) ≃ G.Coloring (Fin n) :=
    { toFun := relabelColoring π
      invFun := relabelColoring π.symm
      left_inv := fun c => RelHom.ext fun i => π.symm_apply_apply (c i)
      right_inv := fun c => RelHom.ext fun i => π.apply_symm_apply (c i) }
  apply Fintype.sum_equiv e
  intro c
  rw [rename_monomial, coloringExponent, exponent_mapDomain]
  apply congrArg (fun d => (monomial d (1 : ℤ) : MvPolynomial (Fin n) ℤ))
  ext i
  change (univ.filter fun v : V => c v = π.symm i).card =
    (univ.filter fun v : V => π (c v) = i).card
  rw [filter_congr (p := fun v : V => c v = π.symm i)
    (q := fun v : V => π (c v) = i) (fun v _ => π.eq_symm_apply)]

/-- Variable permutations act by their signs on an alternating polynomial. -/
private def IsAlternating (p : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ π : Equiv.Perm (Fin n), rename π p = C (Equiv.Perm.sign π : ℤ) * p

private theorem coeff_permute_of_alternating {p : MvPolynomial (Fin n) ℤ} (h : IsAlternating p)
    (a : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    p.coeff (exponent (a ∘ π)) = (Equiv.Perm.sign π : ℤ) * p.coeff (exponent a) := by
  have hc := coeff_rename_mapDomain π π.injective p (exponent (a ∘ π))
  rw [exponent_mapDomain, h π, coeff_C_mul] at hc
  have he : (a ∘ π) ∘ π.symm = a := by funext i; simp
  rwa [he, eq_comm] at hc

private theorem coeff_noninjective_of_alternating {p : MvPolynomial (Fin n) ℤ}
    (hp : IsAlternating p) (a : Fin n → ℕ) (ha : ¬Function.Injective a) :
    p.coeff (exponent a) = 0 := by
  have hex : ∃ i j, a i = a j ∧ i ≠ j := by simpa [Function.Injective] using ha
  obtain ⟨i, j, h, hij⟩ := hex
  have he : a ∘ Equiv.swap i j = a := by
    funext k
    by_cases hk : k = i
    · subst k
      simpa using h.symm
    by_cases hk' : k = j
    · subst k
      simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne hk hk']
  have hc := coeff_permute_of_alternating hp a (Equiv.swap i j)
  rw [he, Equiv.Perm.sign_swap hij] at hc
  change p.coeff (exponent a) = -1 * p.coeff (exponent a) at hc
  omega

private noncomputable def decreasingSupport (p : MvPolynomial (Fin n) ℤ) : Finset (Fin n →₀ ℕ) :=
  open Classical in p.support.filter fun e => StrictAnti e

private theorem alternating_expansion {p : MvPolynomial (Fin n) ℤ} (hp : IsAlternating p) :
    p = ∑ d ∈ decreasingSupport p, C (p.coeff d) * alternant d := by
  classical
  ext d
  let b : Fin n → ℕ := d
  have hb : exponent b = d := Finsupp.equivFunOnFinite.symm_apply_apply d
  rw [← hb, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hinj : Function.Injective b
  · let π : Equiv.Perm (Fin n) := Tuple.sort (α := ℕᵒᵈ) b
    let a := b ∘ π
    have ha₀ : Antitone a := Tuple.monotone_sort (α := ℕᵒᵈ) b
    have ha : StrictAnti a := ha₀.strictAnti_of_injective (hinj.comp π.injective)
    have hab : a ∘ π.symm = b := by funext i; simp [a]
    have hpab := coeff_permute_of_alternating hp a π.symm
    rw [hab] at hpab
    have halt : (alternant a).coeff (exponent b) = (Equiv.Perm.sign π.symm : ℤ) := by
      rw [← hab]
      exact coeff_alternant_at_perm ha.injective π.symm
    have hsingle (e : Fin n →₀ ℕ) (he : e ∈ decreasingSupport p) (hne : e ≠ exponent a) :
        (alternant e).coeff (exponent b) = 0 := by
      have hanti : StrictAnti e := (mem_filter.mp he).2
      refine coeff_alternant_off_orbit e b fun τ hτ => hne ?_
      have he' : (e : Fin n → ℕ) ∘ (π.trans τ) = a := by
        funext i
        exact congrFun hτ (π i)
      have hmono : Antitone ((e : Fin n → ℕ) ∘ (π.trans τ)) := he' ▸ ha.antitone
      have hu := Tuple.unique_antitone (σ := (1 : Equiv.Perm (Fin n))) hanti.antitone hmono
      ext i
      simpa using congrFun (hu.trans he') i
    rw [sum_eq_single (exponent a)]
    · have he : ((exponent a : Fin n →₀ ℕ) : Fin n → ℕ) = a := funext (exponent_apply a)
      rw [he, halt, hpab, mul_comm]
    · intro e he hne
      rw [hsingle e he hne, mul_zero]
    · intro he
      have hzero : p.coeff (exponent a) = 0 := by
        by_contra hn
        apply he
        exact mem_filter.mpr ⟨mem_support_iff.mpr hn, fun i j hij => by
          simpa only [exponent_apply] using ha hij⟩
      rw [hzero, zero_mul]
  · rw [coeff_noninjective_of_alternating hp b hinj]
    symm
    apply sum_eq_zero
    intro e he
    have hanti : StrictAnti e := (mem_filter.mp he).2
    rw [coeff_alternant_off_orbit, mul_zero]
    intro π hπ
    apply hinj
    rw [← hπ]
    exact hanti.injective.comp π.injective

/-- Every polynomial whose Vandermonde product is alternating expands in the Schur
alternant quotients. The coefficients in the expansion are integers. -/
private theorem exists_schur_expansion {p : MvPolynomial (Fin n) ℤ}
    (hp : IsAlternating (vandermonde n * p)) :
    ∃ s : Finset (Fin n → ℕ), (∀ a ∈ s, Antitone a) ∧
      algebraMap _ (FractionRing (MvPolynomial (Fin n) ℤ)) p =
        ∑ a ∈ s, algebraMap ℤ _ (schurCoefficient p a) * schur a := by
  classical
  let q := vandermonde n * p
  let K := FractionRing (MvPolynomial (Fin n) ℤ)
  let ι : MvPolynomial (Fin n) ℤ →+* K := algebraMap _ _
  let unshift (e : Fin n →₀ ℕ) : Fin n → ℕ := fun i => e i - delta i
  have hshift (e : Fin n →₀ ℕ) (he : e ∈ decreasingSupport q) :
      Antitone (unshift e) ∧ ∀ i, e i = unshift e i + delta i := by
    obtain ⟨lam, hlam, h⟩ := staircase_of_strictAnti (mem_filter.mp he).2
    have hu : unshift e = lam := by
      funext i
      dsimp only [unshift]
      rw [congrFun h i, Nat.add_sub_cancel]
    rw [hu]
    exact ⟨hlam, congrFun h⟩
  let s := (decreasingSupport q).image unshift
  refine ⟨s, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact (hshift e he).1
  · have hd : ι (vandermonde n) ≠ 0 := fun he =>
      vandermonde_ne_zero n (IsFractionRing.injective _ K (he.trans ι.map_zero.symm))
    change ι p = ∑ a ∈ s, _
    apply mul_left_cancel₀ hd
    rw [← map_mul]
    have hq : q = ∑ d ∈ decreasingSupport q, C (q.coeff d) * alternant d :=
      alternating_expansion hp
    conv_lhs =>
      change ι q
      rw [hq]
    rw [map_sum, mul_sum]
    change _ = ∑ a ∈ (decreasingSupport q).image unshift, _
    rw [sum_image]
    · refine sum_congr rfl fun e he => ?_
      have heq : (fun i => unshift e i + delta i) = (e : Fin n → ℕ) :=
        funext fun i => ((hshift e he).2 i).symm
      have he' : exponent (e : Fin n → ℕ) = e := Finsupp.equivFunOnFinite.symm_apply_apply e
      change ι (C (q.coeff e) * alternant e) =
        ι (vandermonde n) * (algebraMap ℤ K
          (q.coeff (exponent (fun i => unshift e i + delta i))) *
          (ι (alternant (fun i => unshift e i + delta i)) / ι (vandermonde n)))
      rw [heq, he', map_mul, mul_comm (ι (vandermonde n)), mul_assoc, div_mul_cancel₀ _ hd]
      simp [ι]
    · intro e he f hf h
      ext i
      rw [(hshift e he).2 i, (hshift f hf).2 i, congrFun h i]

/-- Every finite graph admits a finite-variable Schur alternant expansion, with integer
coefficients recovered by `schurCoefficient`. -/
theorem chromatic_schur_expansion {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    ∃ s : Finset (Fin n → ℕ), (∀ a ∈ s, Antitone a) ∧
      algebraMap _ (FractionRing (MvPolynomial (Fin n) ℤ)) (chromatic G n) =
        ∑ a ∈ s, algebraMap ℤ _ (schurCoefficient (chromatic G n) a) * schur a := by
  apply exists_schur_expansion
  intro π
  rw [map_mul, vandermonde, rename_alternant, rename_chromatic G, mul_assoc]

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
