/- GID: D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Endpoint counts and pair multiplicities bound the coefficients of the collapsed polynomial. -/

import D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseTransfer
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Upper and lower coefficient bounds for the collapse polynomial
-/

namespace D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseCap

namespace CentralCoefficient

/-!
The central coefficient of the square of an edge polynomial (Sikora Q9.3).
Complementing exponents reverses each linear factor with a minus sign. For a
product, the complement reindexes the coefficient convolution inside the two
support bounds. In the square, every term at the endpoint count is then a
square with the same overall sign.
-/

open MvPolynomial
open scoped Pointwise

variable {V : Type*}

local notation "Exp" => V →₀ ℕ
local notation "Poly" => MvPolynomial V ℤ

/-- The support lies below the exponent bound, and reflection in that bound
multiplies the coefficients by the given sign. -/
private structure Reflects (P : Poly) (B : Exp) (sign : ℤ) : Prop where
  bounded : ∀ a ∈ P.support, a ≤ B
  coeff_reflect : ∀ a ≤ B, P.coeff (B - a) = sign * P.coeff a

/-- At the bound, the second exponent in the convolution is the complement
of the first, so the reflected convolution is a signed sum of squares. -/
private theorem Reflects.coeff_sq {P : Poly} {B : Exp} {sign : ℤ} (h : Reflects P B sign) :
    (P ^ 2).coeff B = sign * ∑ a ∈ P.support, P.coeff a ^ 2 := by
  classical
  rw [pow_two, coeff_mul, Finset.mul_sum]
  let pairs := (Finset.antidiagonal B).filter fun p => p.1 ∈ P.support
  have complement (p : Exp × Exp) (hp : p ∈ pairs) : B - p.1 = p.2 := by
    rw [← Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1, add_tsub_cancel_left]
  calc
    _ = ∑ p ∈ pairs, P.coeff p.1 * P.coeff p.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hzero : P.coeff p.1 = 0 := notMem_support_iff.mp fun hmem =>
        hnot (Finset.mem_filter.mpr ⟨hp, hmem⟩)
      rw [hzero, zero_mul]
    _ = ∑ a ∈ P.support, sign * P.coeff a ^ 2 := by
      refine Finset.sum_nbij' Prod.fst (fun a => (a, B - a)) ?_ ?_ ?_ ?_ ?_
      · exact fun p hp => (Finset.mem_filter.mp hp).2
      · intro a ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (h.bounded a ha)), ha⟩
      · intro p hp
        exact Prod.ext rfl (complement p hp)
      · intro a _
        rfl
      · intro p hp
        have ha := (Finset.mem_filter.mp hp).2
        change P.coeff p.1 * P.coeff p.2 = sign * P.coeff p.1 ^ 2
        rw [← complement p hp, h.coeff_reflect _ (h.bounded _ ha), pow_two]
        ac_rfl

private theorem Reflects.coeff_sq_ne_zero {P : Poly} {B : Exp} {sign : ℤ} (h : Reflects P B sign)
    (hP : P ≠ 0) (hsign : sign ≠ 0) : (P ^ 2).coeff B ≠ 0 := by
  rw [h.coeff_sq]
  apply mul_ne_zero hsign
  intro hzero
  obtain ⟨a, ha⟩ := support_nonempty.mpr hP
  exact (mem_support_iff.mp ha) ((Finset.sum_sq_eq_zero_iff _ _).mp hzero a ha)

private theorem Reflects.mul {P Q : Poly} {B C : Exp} {s t : ℤ}
    (hP : Reflects P B s) (hQ : Reflects Q C t) :
    Reflects (P * Q) (B + C) (s * t) := by
  classical
  constructor
  · intro a ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
    exact add_le_add (hP.bounded u hu) (hQ.bounded v hv)
  · intro a ha
    let pairs (d : Exp) := (Finset.antidiagonal d).filter fun p => p.1 ≤ B ∧ p.2 ≤ C
    have coeff_pairs (d : Exp) :
        (P * Q).coeff d = ∑ p ∈ pairs d, P.coeff p.1 * Q.coeff p.2 := by
      rw [coeff_mul]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      by_cases hu : p.1 ≤ B
      · have hv : p.2 ∉ Q.support := fun hmem =>
          hnot (Finset.mem_filter.mpr ⟨hp, hu, hQ.bounded _ hmem⟩)
        rw [notMem_support_iff.mp hv, mul_zero]
      · have hmem : p.1 ∉ P.support := fun hmem => hu (hP.bounded _ hmem)
        rw [notMem_support_iff.mp hmem, zero_mul]
    let reflect (p : Exp × Exp) : Exp × Exp := (B - p.1, C - p.2)
    have mem_reflect {d : Exp} (p : Exp × Exp) (hp : p ∈ pairs d) :
        reflect p ∈ pairs (B + C - d) := by
      obtain ⟨hdiag, hu, hv⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, tsub_le_self, tsub_le_self⟩
      have hsum : (B - p.1 + (C - p.2)) + d = B + C := by
        rw [← Finset.mem_antidiagonal.mp hdiag]
        calc
          _ = (B - p.1 + p.1) + (C - p.2 + p.2) := by ac_rfl
          _ = B + C := by rw [tsub_add_cancel_of_le hu, tsub_add_cancel_of_le hv]
      change (B - p.1) + (C - p.2) = B + C - d
      rw [← hsum, add_tsub_cancel_right]
    have reflect_reflect {d : Exp} (p : Exp × Exp) (hp : p ∈ pairs d) :
        reflect (reflect p) = p := by
      obtain ⟨_, hu, hv⟩ := Finset.mem_filter.mp hp
      exact Prod.ext (tsub_tsub_cancel_of_le hu) (tsub_tsub_cancel_of_le hv)
    rw [coeff_pairs, coeff_pairs, Finset.mul_sum]
    symm
    refine Finset.sum_nbij' reflect reflect (mem_reflect (d := a)) ?_
      (reflect_reflect (d := a)) (reflect_reflect (d := B + C - a)) ?_
    · intro p hp
      simpa only [tsub_tsub_cancel_of_le ha] using mem_reflect p hp
    · intro p hp
      obtain ⟨_, hu, hv⟩ := Finset.mem_filter.mp hp
      change (s * t) * (P.coeff p.1 * Q.coeff p.2) =
        P.coeff (B - p.1) * Q.coeff (C - p.2)
      rw [hP.coeff_reflect _ hu, hQ.coeff_reflect _ hv]
      ac_rfl

private theorem reflects_one : Reflects (1 : Poly) 0 1 := by
  classical
  constructor
  · intro a ha
    simpa using ha
  · intro a ha
    rw [le_antisymm ha zero_le]
    simp

private theorem reflects_factor (i j : V) :
    Reflects ((X i - X j : Poly)) (Finsupp.single i 1 + Finsupp.single j 1) (-1) := by
  classical
  constructor
  · intro a ha
    have hm := Finset.mem_union.mp (MvPolynomial.support_sub V (X i : Poly) (X j) ha)
    rcases hm with hi | hj
    · rw [support_X, Finset.mem_singleton] at hi
      rw [hi]
      exact le_self_add
    · rw [support_X, Finset.mem_singleton] at hj
      rw [hj]
      exact le_add_self
  · intro a ha
    have swap_iff (u v : Exp) (h : u + v = Finsupp.single i 1 + Finsupp.single j 1) :
        u = (Finsupp.single i 1 + Finsupp.single j 1) - a ↔ v = a := by
      rw [← h] at ha ⊢
      constructor
      · intro he
        calc
          v = (u + v) - u := (add_tsub_cancel_left _ _).symm
          _ = (u + v) - ((u + v) - a) := congrArg (fun x : Exp => (u + v) - x) he
          _ = a := tsub_tsub_cancel_of_le ha
      · rintro rfl
        exact (add_tsub_cancel_right _ _).symm
    rw [coeff_sub, coeff_sub]
    simp only [coeff_X, swap_iff _ _ rfl, swap_iff _ _ (add_comm _ _), neg_one_mul, neg_sub]

/-- The product of the edge factors, with multiplicity given by the list. -/
private noncomputable def edgePolynomial (edges : List (V × V)) : Poly :=
  (edges.map fun e => X e.1 - X e.2).prod

/-- The number of endpoints at each vertex, counted with multiplicity. -/
private noncomputable def endpointCount (edges : List (V × V)) : Exp :=
  (edges.map fun e => Finsupp.single e.1 1 + Finsupp.single e.2 1).sum

private theorem endpointCount_apply [DecidableEq V] (edges : List (V × V)) (v : V) :
    endpointCount edges v = (edges.map Prod.fst).count v + (edges.map Prod.snd).count v := by
  induction edges with
  | nil => simp [endpointCount]
  | cons e edges ih =>
    rcases e with ⟨i, j⟩
    simp only [endpointCount, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    simp only [ih, Finsupp.single_apply, List.count_cons, beq_iff_eq]
    ac_rfl

private theorem edgePolynomial_reflects (edges : List (V × V)) :
    Reflects (edgePolynomial edges) (endpointCount edges) ((-1 : ℤ) ^ edges.length) := by
  induction edges with
  | nil => simpa [edgePolynomial, endpointCount] using (reflects_one (V := V))
  | cons e edges ih =>
    simpa only [edgePolynomial, endpointCount, List.map_cons, List.prod_cons, List.sum_cons,
      List.length_cons, pow_succ', Prod.fst, Prod.snd] using (reflects_factor e.1 e.2).mul ih

private theorem edgePolynomial_ne_zero (edges : List (V × V))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) : edgePolynomial edges ≠ 0 := by
  induction edges with
  | nil => simp [edgePolynomial]
  | cons e edges ih =>
    change (X e.1 - X e.2) * edgePolynomial edges ≠ 0
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (ih fun f hf => hne f (List.mem_cons_of_mem _ hf))
    exact fun he => hne e (List.mem_cons_self) (X_injective he)

private theorem edgePolynomial_coeff_sq_ne_zero (edges : List (V × V))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) :
    (edgePolynomial edges ^ 2).coeff (endpointCount edges) ≠ 0 :=
  (edgePolynomial_reflects edges).coeff_sq_ne_zero
    (edgePolynomial_ne_zero edges hne) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end CentralCoefficient

section CollapseCapBound

open scoped BigOperators
open MvPolynomial SikoraCollapseTransfer CentralCoefficient

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Half the multiplicity of a pair in the squared edge polynomial. -/
private def halfMultiplicity (m : I → ℕ) (i j : I) : ℕ :=
  ((m i - 1) * (m j - 1)) / 2 + 1

private noncomputable def upperEdges (multiplicity : I × I → ℕ) : List (I × I) :=
  (upperPairs : Finset (I × I)).toList.flatMap fun p => List.replicate (multiplicity p) p

/-- The list supplied to the central coefficient theorem. -/
private noncomputable def halfEdges (m : I → ℕ) : List (I × I) :=
  upperEdges fun p => halfMultiplicity m p.1 p.2

/-- The edge list with twice the multiplicity of each pair in `halfEdges`. -/
private noncomputable def doubledEdges (m : I → ℕ) : List (I × I) :=
  upperEdges fun p => 2 * halfMultiplicity m p.1 p.2

private theorem edgePolynomial_upperEdges (multiplicity : I × I → ℕ) :
    edgePolynomial (upperEdges multiplicity) =
      ∏ p ∈ upperPairs, (X p.1 - X p.2) ^ multiplicity p := by
  have h (pairs : List (I × I)) :
      edgePolynomial (pairs.flatMap fun p => List.replicate (multiplicity p) p) =
        (pairs.map fun p => (X p.1 - X p.2 : MvPolynomial I ℤ) ^ multiplicity p).prod := by
    induction pairs with
    | nil => rfl
    | cons p pairs ih =>
      unfold edgePolynomial at ih ⊢
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, List.map_cons, List.prod_cons, ih]
  rw [upperEdges, h, Finset.prod_map_toList]

private theorem edgePolynomial_doubledEdges (m : I → ℕ) :
    edgePolynomial (doubledEdges m) = edgePolynomial (halfEdges m) ^ 2 := by
  simp only [doubledEdges, halfEdges, edgePolynomial_upperEdges, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.mul_comm]

private theorem coeff_doubledEdges_ne_zero (m : I → ℕ) :
    (edgePolynomial (doubledEdges m)).coeff (endpointCount (halfEdges m)) ≠ 0 := by
  rw [edgePolynomial_doubledEdges]
  apply edgePolynomial_coeff_sq_ne_zero
  intro p hp
  simp only [halfEdges, upperEdges, List.mem_flatMap, Finset.mem_toList] at hp
  obtain ⟨q, hq, hp⟩ := hp
  obtain rfl := List.eq_of_mem_replicate hp
  exact (Finset.mem_filter.mp hq).2.ne

/-- The rational image of the squared edge polynomial is a multiple of the
collapsed polynomial. Each additional exponent is zero or one. -/
private theorem collapsed_dvd_doubledEdges (m : I → ℕ) :
    SikoraCollapseTransfer.collapsed m ∣
      MvPolynomial.map (Int.castRingHom ℚ) (edgePolynomial (doubledEdges m)) := by
  refine ⟨∏ p ∈ upperPairs, (X p.1 - X p.2) ^
    (1 - ((m p.1 - 1) * (m p.2 - 1)) % 2), ?_⟩
  simp only [doubledEdges, edgePolynomial_upperEdges, map_prod, map_pow, map_sub,
    MvPolynomial.map_X, SikoraCollapseTransfer.collapsed, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_add]
  congr 1
  unfold halfMultiplicity
  omega

/-- A nonzero coefficient of a multiple supplies a nonzero coefficient of
the divisor at a coordinatewise smaller or equal exponent. -/
private theorem exists_coeff_le_of_dvd {V R : Type*} [CommSemiring R]
    {P Q : MvPolynomial V R} (hdiv : P ∣ Q) {b : V →₀ ℕ} (hb : Q.coeff b ≠ 0) :
    ∃ a : V →₀ ℕ, a ≤ b ∧ P.coeff a ≠ 0 := by
  classical
  obtain ⟨T, rfl⟩ := hdiv
  rw [coeff_mul] at hb
  obtain ⟨p, hp, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  refine ⟨p.1, ?_, fun hzero => hprod (by rw [hzero, zero_mul])⟩
  rw [← Finset.mem_antidiagonal.mp hp]
  exact le_self_add

private theorem exists_coeff_le_endpointCount (m : I → ℕ) :
    ∃ a : I →₀ ℕ, a ≤ endpointCount (halfEdges m) ∧
      (SikoraCollapseTransfer.collapsed m).coeff a ≠ 0 := by
  apply exists_coeff_le_of_dvd (collapsed_dvd_doubledEdges m)
  rw [MvPolynomial.coeff_map]
  change ((edgePolynomial (doubledEdges m)).coeff (endpointCount (halfEdges m)) : ℚ) ≠ 0
  exact_mod_cast coeff_doubledEdges_ne_zero m

private theorem endpointCount_upperEdges_apply (multiplicity : I × I → ℕ) (i : I) :
    endpointCount (upperEdges multiplicity) i =
      ∑ p ∈ (upperPairs : Finset (I × I)).filter (fun p => p.1 = i ∨ p.2 = i),
        multiplicity p := by
  simp only [endpointCount_apply, upperEdges, List.map_flatMap, List.map_replicate,
    List.count_flatMap, Function.comp_apply, List.count_replicate, beq_iff_eq,
    Finset.sum_map_toList, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  by_cases h₁ : p.1 = i
  · have h₂ : p.2 ≠ i := fun h₂ => hlt.ne (h₁.trans h₂.symm)
    simp [h₁, h₂]
  · by_cases h₂ : p.2 = i <;> simp [h₁, h₂]

/-- The endpoint count is the sum of the half multiplicities incident to a part. -/
private theorem endpointCount_halfEdges_apply (m : I → ℕ) (i : I) :
    endpointCount (halfEdges m) i =
      (Fintype.card I - 1) +
        ∑ j ∈ Finset.univ.erase i, ((m i - 1) * (m j - 1)) / 2 := by
  let other (p : I × I) := if p.1 = i then p.2 else p.1
  let pair (j : I) := if i < j then (i, j) else (j, i)
  rw [halfEdges, endpointCount_upperEdges_apply]
  calc
    _ = ∑ j ∈ Finset.univ.erase i, halfMultiplicity m i j := by
      refine Finset.sum_nbij' other pair ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        by_cases h : p.1 = i
        · simp [other, h, h.symm ▸ hlt.ne.symm]
        · simp [other, h]
      · intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [pair, upperPairs, hlt, not_lt.mpr hlt.le]
        · simp [pair, upperPairs, hgt]
      · rintro ⟨u, v⟩ hp
        obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
        have hlt : u < v := (Finset.mem_filter.mp hp).2
        rcases hi with (h | h)
        · change u = i at h
          subst u
          simp [pair, other, hlt]
        · change v = i at h
          subst v
          simp [pair, other, hlt.ne, not_lt.mpr hlt.le]
      · intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hlt : i < j <;> simp [pair, other, hne, hlt]
      · intro p hp
        obtain ⟨_, hi⟩ := Finset.mem_filter.mp hp
        rcases hi with (h | h)
        · simp [other, h]
        · by_cases h₁ : p.1 = i
          · simp [other, h₁]
          · simp [other, halfMultiplicity, h, h₁, Nat.mul_comm]
    _ = _ := by
      simp only [halfMultiplicity, Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul,
        mul_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      exact Nat.add_comm _ _

/-- Any cap dominating the endpoint counts bounds an exponent with nonzero
coefficient in the collapsed polynomial. -/
theorem exists_collapsed_coeff_at_cap (m cap : I → ℕ)
    (hcap : ∀ i, (Fintype.card I - 1) +
      (∑ j ∈ Finset.univ.erase i, ((m i - 1) * (m j - 1)) / 2) ≤ cap i) :
    ∃ a : I →₀ ℕ, (∀ i, a i ≤ cap i) ∧ (SikoraCollapseTransfer.collapsed m).coeff a ≠ 0 := by
  obtain ⟨a, ha, hcoeff⟩ := exists_coeff_le_endpointCount m
  refine ⟨a, fun i => (ha i).trans ?_, hcoeff⟩
  rw [endpointCount_halfEdges_apply]
  exact hcap i

end CollapseCapBound

section CollapseCapLower

open scoped BigOperators
open MvPolynomial

private theorem factor_dvd_collapsed {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℕ) {i j : I} (hij : i < j) :
    (X i - X j) ^ ((m i - 1) * (m j - 1) + 1) ∣ SikoraCollapseTransfer.collapsed m := by
  have hp : (i, j) ∈ (SikoraCollapseTransfer.upperPairs : Finset (I × I)) := by
    simp [SikoraCollapseTransfer.upperPairs, hij]
  let factor (p : I × I) : MvPolynomial I ℚ :=
    (X p.1 - X p.2) ^ ((m p.1 - 1) * (m p.2 - 1) + 1)
  change factor (i, j) ∣ ∏ p ∈ SikoraCollapseTransfer.upperPairs, factor p
  exact Finset.dvd_prod_of_mem factor hp

private theorem twoVariable_coeff_zero (μ D : ℕ) (hμ : 2 * D < μ)
    {b : Fin 2 →₀ ℕ} (hb : ∀ v, b v ≤ D) :
    ((X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ^ μ).coeff b = 0 := by
  by_contra hcoeff
  have hhom : ((X 0 - X 1 : MvPolynomial (Fin 2) ℚ) ^ μ).IsHomogeneous μ := by
    simpa only [one_mul] using
      ((isHomogeneous_X ℚ (0 : Fin 2)).sub (isHomogeneous_X ℚ 1)).pow μ
  have hdegree : b.degree = μ := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hhom hcoeff
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdegree
  have h0 := hb 0
  have h1 := hb 1
  omega

/-- A pair whose factor exponent exceeds twice a uniform cap forbids every
nonzero coefficient under that cap. -/
theorem no_coeff_le {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℕ) {i j : I} (hij : i < j) (D : ℕ)
    (hμ : 2 * D < (m i - 1) * (m j - 1) + 1) :
    ¬ ∃ a : I →₀ ℕ, (∀ k, a k ≤ D) ∧
      (SikoraCollapseTransfer.collapsed m).coeff a ≠ 0 := by
  rintro ⟨a, ha, hcoeff⟩
  obtain ⟨b, hba, hb⟩ :=
    exists_coeff_le_of_dvd (factor_dvd_collapsed m hij) hcoeff
  let e : Fin 2 → I := fun v => if v = 0 then i else j
  have he : Function.Injective e := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [e, hij.ne, hij.ne.symm]
  let μ := (m i - 1) * (m j - 1) + 1
  let P : MvPolynomial (Fin 2) ℚ := (X 0 - X 1) ^ μ
  have hrename : rename e P = (X i - X j) ^ μ := by
    simp [P, e]
  rw [← hrename] at hb
  obtain ⟨c, hc, hcoeffc⟩ := coeff_rename_ne_zero e P b hb
  apply hcoeffc
  apply twoVariable_coeff_zero μ D hμ
  intro v
  simpa only [← hc, Finsupp.mapDomain_apply_of_injective he] using
    (hba (e v)).trans (ha (e v))

end CollapseCapLower

end D5.S3.Combinatorics.Graph.Coloring.SikoraCollapseCap
