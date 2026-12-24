/- GID: D5/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/PolarityAbsolutePoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The number of absolute points of a correlation or polarity of a finite plane. -/

module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Algebra.Group.Even
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Absolute points of polarities of finite projective planes -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints

open Configuration Configuration.ProjectivePlane Finset Matrix

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Two lines always have a common point. -/
private theorem meet (l m : L) : ∃ r : P, r ∈ l ∧ r ∈ m := by
  by_cases h : l = m
  · subst h
    obtain ⟨p, hp⟩ := Nondegenerate.exists_point (P := P) l
    obtain ⟨k, hk⟩ := Nondegenerate.exists_line (L := L) p
    by_cases hkl : l = k
    · obtain ⟨p₁, p₂, -, l₁, l₂, -, h₁, -, h₂, h₃, -⟩ := @exists_config P L _ _
      by_cases h' : l = l₁
      · have hne : l ≠ l₂ := by
          rintro rfl
          exact h₂ (h' ▸ h₃)
        exact ⟨_, (HasPoints.mkPoint_ax hne).1, (HasPoints.mkPoint_ax hne).1⟩
      · exact ⟨_, (HasPoints.mkPoint_ax h').1, (HasPoints.mkPoint_ax h').1⟩
    · exact ⟨_, (HasPoints.mkPoint_ax hkl).1, (HasPoints.mkPoint_ax hkl).1⟩
  · exact ⟨_, HasPoints.mkPoint_ax h⟩

/-- Mapping the points of a line through a fixed point makes a map from points to lines
injective. -/
private theorem correlation_injective {φ ψ : P → L} (h : ∀ p q, p ∈ φ q → q ∈ ψ p) :
    Function.Injective φ := by
  intro p q hpq
  by_contra hne
  obtain ⟨m, hm, hmu⟩ := HasLines.existsUnique_line P L p q hne
  obtain ⟨x, hx⟩ := Nondegenerate.exists_point (P := P) m
  obtain ⟨r, hr, hrp⟩ := meet (P := P) (φ x) (φ p)
  have h' : ψ r = m := hmu _ ⟨h _ _ hrp, h _ _ (hpq ▸ hrp)⟩
  exact hx (h' ▸ h _ _ hr)

/-- Symmetric incidence already makes the map from points to lines injective. -/
private theorem polarity_injective {φ : P → L} (hφ : ∀ p q, p ∈ φ q → q ∈ φ p) :
    Function.Injective φ :=
  correlation_injective hφ

/-- A projective plane with finitely many points has finitely many lines. -/
private theorem finite_lines [Finite P] : Finite L := by
  refine Finite.of_injective (fun l : L => {p : P | p ∈ l}) fun l m h => ?_
  by_contra hlm
  have hiff : ∀ p : P, p ∈ l ↔ p ∈ m := fun p => Set.ext_iff.mp h p
  obtain ⟨x, hx, -⟩ := meet (P := P) l m
  obtain ⟨k, hk⟩ := Nondegenerate.exists_line (L := L) x
  obtain ⟨y, hyk, hyl⟩ := meet (P := P) k l
  exact (Nondegenerate.eq_or_eq hx hyl ((hiff x).mp hx) ((hiff y).mp hyl)).elim
    (fun h => hk (h ▸ hyk)) hlm

section Counting

variable [Fintype P] {φ : P → L} (hφ : ∀ p q, p ∈ φ q → q ∈ φ p)

local notation "n" => order P L

include hφ

open scoped Classical in
private theorem card_common (p q : P) :
    #{r | r ∈ φ p ∧ r ∈ φ q} = if p = q then n + 1 else 1 := by
  have := finite_lines (P := P) (L := L)
  split_ifs with h
  · subst h
    rw [← pointCount_eq P (φ p), pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  · obtain ⟨r, hr, hu⟩ := HasPoints.existsUnique_point P L (φ p) (φ q)
      fun h' => h (polarity_injective hφ h')
    refine Finset.card_eq_one.mpr ⟨r, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu x, fun hx => hx ▸ hr⟩

omit [Fintype P] in
/-- An absolute line carries exactly one absolute point. -/
private theorem absolute_unique {p q : P} (hp : p ∈ φ p) (hq : q ∈ φ q) (h : p ∈ φ q) : p = q :=
  (Nondegenerate.eq_or_eq hp (hφ _ _ h) h hq).elim id fun h' => polarity_injective hφ h'

open scoped Classical in
/-- On a line that is not absolute, the absolute points have the parity of the line. -/
private theorem parity {z : P} (hz : z ∉ φ z) :
    #{p | p ∈ φ p ∧ p ∈ φ z} ≡ n + 1 [MOD 2] := by
  have := finite_lines (P := P) (L := L)
  have hne : ∀ p : {p // p ∈ φ z}, φ p ≠ φ z := fun p h =>
    hz (by simpa only [polarity_injective hφ h] using p.2)
  let f : {p // p ∈ φ z} → {p // p ∈ φ z} := fun p =>
    ⟨HasPoints.mkPoint (hne p), (HasPoints.mkPoint_ax (hne p)).2⟩
  have hf : ∀ p : {p // p ∈ φ z}, (f p).1 ∈ φ p := fun p => (HasPoints.mkPoint_ax (hne p)).1
  have hinv : ∀ p, f (f p) = p := fun p => Subtype.ext <|
    (Nondegenerate.eq_or_eq (hf (f p)) (hφ _ _ (hf p)) (f (f p)).2 p.2).resolve_right (hne _)
  have hfix : ∀ p, f p = p ↔ (p : P) ∈ φ p := fun p =>
    ⟨fun h => by simpa only [h] using hf p, fun h => Subtype.ext <|
      (Nondegenerate.eq_or_eq (hf p) h (f p).2 p.2).resolve_right (hne _)⟩
  let g : Function.End {p // p ∈ φ z} := f
  have hg : g ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact funext hinv
  have key := Equiv.Perm.card_fixedPoints_modEq (p := 2) hg
  have hc : Fintype.card {p // p ∈ φ z} = n + 1 := by
    rw [← pointCount_eq P (φ z), pointCount, Nat.card_eq_fintype_card]
  rw [hc] at key
  refine Nat.ModEq.trans ?_ key.symm
  rw [Nat.ModEq, ← Fintype.card_subtype]
  congr 1
  refine Fintype.card_congr ⟨fun p => ⟨⟨p, p.2.2⟩, (hfix _).mpr p.2.1⟩,
    fun p => ⟨p.1, (hfix _).mp p.2, p.1.2⟩, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
/-- Counting flags of an absolute point and a line through `y`. -/
private theorem sum_through (y : P) :
    ∑ z with z ∈ φ y, #{p | p ∈ φ p ∧ p ∈ φ z} =
      #{p | p ∈ φ p} + if y ∈ φ y then n else 0 := by
  have h1 : ∀ p : P, #{z | z ∈ φ y ∧ p ∈ φ z} = if p = y then n + 1 else 1 := by
    intro p
    rw [← card_common hφ p y]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hφ _ _ h.2, h.1⟩, fun h => ⟨h.2, hφ _ _ h.1⟩⟩
  calc _ = ∑ p with p ∈ φ p, #{z | z ∈ φ y ∧ p ∈ φ z} := by
        have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := univ.filter fun z => z ∈ φ y) (t := univ.filter fun p => p ∈ φ p)
          (fun z p => p ∈ φ z)
        simpa only [bipartiteAbove, bipartiteBelow, filter_filter] using this
    _ = ∑ p with p ∈ φ p, (1 + if p = y then n else 0) := by
        refine sum_congr rfl fun p _ => ?_
        rw [h1]; split_ifs <;> omega
    _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_eq']
        simp

open scoped Classical in
/-- Every polarity has at least `n + 1` absolute points as soon as it has one. -/
private theorem lower (hpos : 0 < #{p | p ∈ φ p}) : n + 1 ≤ #{p | p ∈ φ p} := by
  have := finite_lines (P := P) (L := L)
  have hline : ∀ y : P, #{z | z ∈ φ y} = n + 1 := fun y => by
    simpa using card_common hφ y y
  by_cases hall : ∀ y, y ∈ φ y
  · obtain ⟨y, -⟩ := card_pos.mp hpos
    rw [← hline y]
    exact card_le_card fun z _ => by simpa using hall z
  push Not at hall
  obtain ⟨w, hw⟩ := hall
  rcases Nat.even_or_odd n with hn | hn
  · have h := sum_through hφ w
    rw [ite_eq_right hw, add_zero] at h
    rw [← h, ← hline w, card_eq_sum_ones]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z ∈ φ z
    · exact card_pos.mpr ⟨z, by simp [hz]⟩
    · have := parity hφ hz
      rw [Nat.even_iff] at hn
      unfold Nat.ModEq at this
      omega
  · obtain ⟨y, hy⟩ := card_pos.mp hpos
    replace hy : y ∈ φ y := by simpa using hy
    have h := sum_through hφ y
    rw [ite_eq_left hy] at h
    have h2 : ∑ z with z ∈ φ y, (if z = y then 1 else 2) ≤
        ∑ z with z ∈ φ y, #{p | p ∈ φ p ∧ p ∈ φ z} := by
      refine sum_le_sum fun z hz => ?_
      replace hz : z ∈ φ y := by simpa using hz
      have hpz : 0 < #{p | p ∈ φ p ∧ p ∈ φ z} :=
        card_pos.mpr ⟨y, by simp [hy, hφ _ _ hz]⟩
      split_ifs with hzy
      · exact hpz
      · have hz' : z ∉ φ z := fun h' => hzy (absolute_unique hφ h' hy hz)
        have := parity hφ hz'
        rw [Nat.odd_iff] at hn
        unfold Nat.ModEq at this
        omega
    have h3 : ∑ z with z ∈ φ y, (if z = y then 1 else 2) + 1 = 2 * (n + 1) := by
      have hmem : y ∈ univ.filter (fun z => z ∈ φ y) := by simpa using hy
      rw [← hline y, ← add_sum_erase _ _ hmem, sum_congr rfl
        (fun z hz => ite_eq_right (ne_of_mem_erase hz)), sum_const, card_erase_of_mem hmem]
      have := card_pos.mpr ⟨y, hmem⟩
      simp only [ite_true, smul_eq_mul]
      omega
    omega

open scoped Classical in
/-- Cauchy--Schwarz over the lines that are not absolute. -/
private theorem upper : ((#{p | p ∈ φ p} : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 3 := by
  have := finite_lines (P := P) (L := L)
  have hN : Fintype.card P = n ^ 2 + n + 1 := card_points P L
  set S : Finset P := univ.filter fun p => p ∈ φ p with hS
  set x : P → ℕ := fun z => #{p | p ∈ φ p ∧ p ∈ φ z} with hx
  have hx1 : ∀ z ∈ S, x z = 1 := by
    intro z hz
    replace hz : z ∈ φ z := by simpa [hS] using hz
    refine Finset.card_eq_one.mpr ⟨z, ?_⟩
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => absolute_unique hφ h.1 hz h.2, fun h => by subst h; exact ⟨hz, hz⟩⟩
  have hsum : ∑ z, x z = #S * (n + 1) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset P)) (t := S) (fun z p => p ∈ φ z)
    have h2 : ∀ p : P, #{z | p ∈ φ z} = n + 1 := fun p => by
      rw [show n + 1 = _ from (ite_eq_left rfl).symm.trans (card_common hφ p p).symm]
      congr 1; ext z
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨hφ _ _ h, hφ _ _ h⟩, fun h => hφ _ _ h.1⟩
    simpa only [bipartiteAbove, bipartiteBelow, hS, filter_filter, h2, sum_const, smul_eq_mul,
      hx] using this
  have hsq : ∑ z, x z ^ 2 = #S * (#S + n) := by
    have h : ∀ z, x z ^ 2 = ∑ y ∈ S, if z ∈ φ y then x z else 0 := by
      intro z
      rw [← sum_filter, sum_const, smul_eq_mul, pow_two]
      congr 1
      simp only [hx, hS, filter_filter]
      congr 1; ext p
      simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun _ => ⟨hφ _ _, hφ _ _⟩
    simp_rw [h]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_filter, sum_through hφ y, ite_eq_left (by simpa [hS] using hy), one_mul,
      card_eq_sum_ones]
  have e1 : ∑ z ∈ Sᶜ, (x z : ℝ) = #S * n := by
    have h := sum_add_sum_compl S x
    rw [sum_congr rfl hx1, sum_const, smul_eq_mul, mul_one, hsum] at h
    have : ∑ z ∈ Sᶜ, x z = #S * n := by linarith
    exact_mod_cast this
  have e2 : ∑ z ∈ Sᶜ, (x z : ℝ) ^ 2 = #S * (#S + n - 1) := by
    have h := sum_add_sum_compl S fun z => x z ^ 2
    rw [sum_congr rfl fun z hz => by rw [hx1 z hz], hsq] at h
    have h' : (#S : ℝ) + ∑ z ∈ Sᶜ, (x z : ℝ) ^ 2 = #S * (#S + n) := by
      simpa using congrArg (Nat.cast (R := ℝ)) h
    linarith
  have e3 : (#Sᶜ : ℝ) = n ^ 2 + n + 1 - #S := by
    have h := card_add_card_compl S
    rw [hN] at h
    have h' : (#S : ℝ) + #Sᶜ = n ^ 2 + n + 1 := by exact_mod_cast h
    linarith
  have cs := sq_sum_le_card_mul_sum_sq (s := Sᶜ) (f := fun z => (x z : ℝ))
  rw [e1, e2, e3] at cs
  have hn1 : (1 : ℝ) < n := by exact_mod_cast one_lt_order P L
  rcases Nat.eq_zero_or_pos #S with h0 | h0
  · rw [h0]; norm_num
    exact one_le_pow₀ hn1.le
  · have h0' : (0 : ℝ) < #S := by exact_mod_cast h0
    have : (#S : ℝ) * ((#S - 1) ^ 2) ≤ #S * (n : ℝ) ^ 3 := by nlinarith
    exact le_of_mul_le_mul_left this h0'

omit [Membership P L] [ProjectivePlane P L] hφ in
/-- The trace of a real matrix whose square is `s²` is `s` times an integer of the parity of the
size of the matrix. -/
private theorem trace_of_sq [DecidableEq P] (B : Matrix P P ℝ) {s : ℝ} (hs : s ≠ 0)
    (hB : B * B = (s ^ 2) • (1 : Matrix P P ℝ)) :
    ∃ r : ℕ, B.trace = s * (2 * r - Fintype.card P) := by
  set Q : Matrix P P ℝ := (1 / 2 : ℝ) • (1 + s⁻¹ • B) with hQ
  have hQQ : Q * Q = Q := by
    have : (s⁻¹ • B) * (s⁻¹ • B) = 1 := by
      rw [smul_mul_smul_comm, hB, smul_smul]
      have : s⁻¹ * s⁻¹ * s ^ 2 = 1 := by field_simp
      rw [this, one_smul]
    rw [hQ, smul_mul_smul_comm, add_mul, mul_add, mul_add, this, one_mul, mul_one, one_mul,
      show (1 : Matrix P P ℝ) + s⁻¹ • B + (s⁻¹ • B + 1) = (2 : ℝ) • (1 + s⁻¹ • B) by
        rw [two_smul]; abel, smul_smul]
    norm_num
  have hlin : IsIdempotentElem (Matrix.toLin' Q) := by
    change Matrix.toLin' Q ∘ₗ Matrix.toLin' Q = _
    rw [← Matrix.toLin'_mul, hQQ]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hlin).trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ P), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin'] at ht
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' Q)), ?_⟩
  · have : Q.trace = 1 / 2 * (Fintype.card P + s⁻¹ * B.trace) := by
      simp only [hQ, trace_smul, trace_add, trace_one, smul_eq_mul]
    rw [← ht, this]
    field_simp
    ring

open scoped Classical in
/-- The number of absolute points is `n + 1` plus an even multiple of `√n`. -/
private theorem spectral {s : ℝ} (hs : s ^ 2 = n) :
    ∃ k : ℤ, (#{p | p ∈ φ p} : ℝ) = n + 1 + 2 * k * s := by
  have := finite_lines (P := P) (L := L)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast one_lt_order P L
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs; linarith
  have hN : (Fintype.card P : ℝ) = n ^ 2 + n + 1 := by exact_mod_cast card_points P L
  have hN0 : (n : ℝ) ^ 2 + n + 1 ≠ 0 := by positivity
  let A : Matrix P P ℝ := .of fun p q => if p ∈ φ q then 1 else 0
  let J : Matrix P P ℝ := .of fun _ _ => 1
  have hA : ∀ p, #{r | p ∈ φ r} = n + 1 := fun p => by
    rw [show n + 1 = _ from (ite_eq_left rfl).symm.trans (card_common hφ p p).symm]
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hφ _ _ h, hφ _ _ h⟩, fun h => hφ _ _ h.1⟩
  have hAA : A * A = (n : ℝ) • 1 + J := by
    ext p q
    simp only [A, J, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h : ∀ r, (if r ∈ φ q then if p ∈ φ r then (1 : ℝ) else 0 else 0) =
        if r ∈ φ p ∧ r ∈ φ q then 1 else 0 := fun r => by
      have : p ∈ φ r ↔ r ∈ φ p := ⟨hφ _ _, hφ _ _⟩
      by_cases h1 : r ∈ φ q <;> by_cases h2 : r ∈ φ p <;> simp [h1, h2, this]
    simp_rw [h]
    rw [sum_boole, card_common hφ p q]
    split_ifs <;> simp
  have hAJ : A * J = ((n : ℝ) + 1) • J := by
    ext p q
    simp only [A, J, Matrix.mul_apply, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [sum_boole, hA]; simp
  have hJA : J * A = ((n : ℝ) + 1) • J := by
    ext p q
    simp only [A, J, Matrix.mul_apply, of_apply, one_mul, Matrix.smul_apply, smul_eq_mul]
    have := card_common hφ q q
    rw [sum_boole, show #{r | r ∈ φ q} = n + 1 by simpa using this]; simp
  have hJJ : J * J = ((n : ℝ) ^ 2 + n + 1) • J := by
    ext p q
    simp [J, Matrix.mul_apply, hN]
  set c : ℝ := (s - n - 1) / (n ^ 2 + n + 1) with hc
  have hcN : c * (n ^ 2 + n + 1) = s - n - 1 := by rw [hc]; field_simp
  have hB : (A + c • J) * (A + c • J) = (s ^ 2) • (1 : Matrix P P ℝ) := by
    rw [add_mul, mul_add, mul_add, hAA, Matrix.mul_smul, hAJ, Matrix.smul_mul, hJA,
      smul_mul_smul_comm, hJJ, hs]
    simp only [smul_smul]
    have : (1 : ℝ) + c * (n + 1) + (c * (n + 1) + c * c * (n ^ 2 + n + 1)) = 0 := by
      have : ((n : ℝ) ^ 2 + n + 1) *
          (1 + c * (n + 1) + (c * (n + 1) + c * c * (n ^ 2 + n + 1))) = 0 := by
        linear_combination (2 * (n + 1) + c * (n ^ 2 + n + 1) + (s - n - 1)) * hcN + hs
      exact (mul_eq_zero.mp this).resolve_left hN0
    calc _ = (n : ℝ) • (1 : Matrix P P ℝ) +
          (1 + c * (n + 1) + (c * (n + 1) + c * c * (n ^ 2 + n + 1))) • J := by module
      _ = _ := by rw [this, zero_smul, add_zero]
  obtain ⟨r, hr⟩ := trace_of_sq _ hs0 hB
  have hAt : A.trace = (#{p | p ∈ φ p} : ℝ) := by
    simp [A, Matrix.trace]
  have hJt : J.trace = (n : ℝ) ^ 2 + n + 1 := by
    simp [J, Matrix.trace, hN]
  rw [trace_add, trace_smul, hAt, hJt, smul_eq_mul, hcN, hN] at hr
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
  have hm' : (n : ℝ) * (n + 1) = m + m := by exact_mod_cast hm
  refine ⟨(r : ℤ) - m - 1, ?_⟩
  push_cast
  linear_combination hr - s * hm'

end Counting

/-- **Absolute points of a polarity.** Let `φ` send the points of a finite projective plane of
order `n` to lines with symmetric incidence. If `n` is not a square, exactly `n + 1` points lie on
their own image. If `n = s²`, their number is `s² + 1 + 2ks` with `0 ≤ 2k ≤ s² - s`. -/
theorem absolute_point_count [Finite P] (φ : P → L) (hφ : ∀ p q, p ∈ φ q → q ∈ φ p) :
    (¬ IsSquare (order P L) → Nat.card {p // p ∈ φ p} = order P L + 1) ∧
      ∀ s, order P L = s ^ 2 →
        ∃ k, Nat.card {p // p ∈ φ p} = s ^ 2 + 1 + 2 * k * s ∧ 2 * k + s ≤ s ^ 2 := by
  classical
  cases nonempty_fintype P
  have := finite_lines (P := P) (L := L)
  have hn1 := one_lt_order P L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · intro hsq
    obtain ⟨k, hk⟩ := spectral hφ (Real.sq_sqrt (Nat.cast_nonneg (order P L)))
    have hirr : Irrational √(order P L : ℝ) := by
      rw [irrational_sqrt_natCast_iff]; exact hsq
    by_cases hk0 : k = 0
    · rw [hk0] at hk
      norm_num at hk
      exact_mod_cast hk
    · exfalso
      refine (hirr.intCast_mul (m := 2 * k) (by omega)).ne_int
        ((#{p | p ∈ φ p} : ℤ) - order P L - 1) ?_
      push_cast
      linarith
  · intro s hs
    obtain ⟨k, hk⟩ := spectral hφ (s := (s : ℝ)) (by exact_mod_cast hs.symm)
    have hkz : (#{p | p ∈ φ p} : ℤ) = order P L + 1 + 2 * k * s := by exact_mod_cast hk
    have hs1 : 1 < s := by
      by_contra h
      have : s ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hpos : 0 < #{p | p ∈ φ p} := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      rw [h0, hs] at hkz
      have : (s : ℤ) ∣ 1 := ⟨-(s + 2 * k), by push_cast at hkz; linear_combination -hkz⟩
      have := Int.le_of_dvd one_pos this
      omega
    have hlow := lower hφ hpos
    have hk0 : 0 ≤ k := by
      by_contra h
      have : (0 : ℤ) < s := by omega
      have : k * s < 0 := mul_neg_of_neg_of_pos (by omega) this
      zify at hlow
      linarith
    lift k to ℕ using hk0
    refine ⟨k, ?_, ?_⟩
    · rw [← hs]; exact_mod_cast hkz
    · have hup := upper hφ
      rw [hk, hs] at hup
      push_cast at hup hkz
      have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have h1 : ((s : ℝ) * (2 * k + s)) ^ 2 ≤ (s * s ^ 2) ^ 2 := by
        calc _ = ((s : ℝ) ^ 2 + 1 + 2 * k * s - 1) ^ 2 := by ring
          _ ≤ _ := hup
          _ = _ := by ring
      have h2 := le_of_mul_le_mul_left (abs_le_of_sq_le_sq' h1 (by positivity)).2 hs0
      exact_mod_cast h2

section Correlation

/-- Over a finite plane one direction of adjointness gives the other. -/
private theorem adjoint_iff [Finite P] {φ ψ : P → L} (h : ∀ p q, p ∈ φ q → q ∈ ψ p) (p q : P) :
    p ∈ φ q ↔ q ∈ ψ p := by
  classical
  cases nonempty_fintype P
  have := finite_lines (P := P) (L := L)
  have hline (m : L) : #{r : P | r ∈ m} = order P L + 1 := by
    rw [← pointCount_eq P m, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hl : ∀ r ∈ univ, #{x : P | r ∈ φ x} ≤ #{x : P | x ∈ ψ r} := fun r _ =>
    card_le_card (monotone_filter_right _ fun x _ => h r x)
  have hs : ∑ r, #{x : P | r ∈ φ x} = ∑ r, #{x : P | x ∈ ψ r} := by
    calc _ = ∑ x, #{r : P | r ∈ φ x} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun r x => r ∈ φ x)
      _ = _ := by simp only [hline]
  refine ⟨h p q, fun hq => ?_⟩
  have he := eq_of_subset_of_card_le (monotone_filter_right univ fun x _ => h p x)
    ((sum_eq_sum_iff_of_le hl).mp hs p (mem_univ p)).ge
  have hq' : q ∈ ({x | p ∈ φ x} : Finset P) := by
    rw [he]
    exact mem_filter.mpr ⟨mem_univ q, hq⟩
  exact (mem_filter.mp hq').2

/-- **Absolute points of a correlation of a finite projective plane.** Suppose that `p ∈ φ q`
implies `q ∈ ψ p`. If `n` is the order of the plane and `a` the number of points with `p ∈ φ p`,
then `n` divides `(a - 1) ^ 2`. -/
theorem correlation_absolute_point_count [Finite P] (φ ψ : P → L)
    (h : ∀ p q, p ∈ φ q → q ∈ ψ p) :
    (order P L : ℤ) ∣ ((Nat.card {p // p ∈ φ p} : ℤ) - 1) ^ 2 := by
  classical
  cases nonempty_fintype P
  have := finite_lines (P := P) (L := L)
  have hiff := adjoint_iff h
  have hφ := correlation_injective h
  have hψ := correlation_injective fun p q => (hiff q p).mpr
  cases nonempty_fintype L
  have hPL := card_points_eq_card_lines P L
  let f := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hφ, hPL⟩)
  let g := Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hψ, hPL⟩)
  let σ : Equiv.Perm P := g.trans f.symm
  have hσ (p : P) : φ (σ p) = ψ p := f.apply_symm_apply (g p)
  let F := AlgebraicClosure ℚ
  set n := order P L with hn
  have hn0 : (n : F) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_order P L)).ne'
  have hline (m : L) : (∑ r : P, if r ∈ m then (1 : F) else 0) = n + 1 := by
    rw [sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact_mod_cast pointCount_eq P m
  have hN : (Fintype.card P : F) = n ^ 2 + n + 1 := by exact_mod_cast card_points P L
  have hN0 : (Fintype.card P : F) ≠ 0 := by
    rw [hN]; exact_mod_cast (Nat.succ_ne_zero (n ^ 2 + n))
  let A : Matrix P P F := .of fun p q => if p ∈ φ q then 1 else 0
  let c : F := (n + 1) / Fintype.card P
  have hc : (Fintype.card P : F) * c = n + 1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hN0
  let B : Matrix P P F := A - .of fun _ _ => c
  have hAA (p q : P) : ∑ r, A p r * A r q = 1 + if q = σ p then (n : F) else 0 := by
    have e (r : P) : A p r * A r q = if r ∈ ψ p ∧ r ∈ φ q then 1 else 0 := by
      simp only [A, of_apply, hiff p r]
      by_cases h1 : r ∈ ψ p <;> by_cases h2 : r ∈ φ q <;> simp [h1, h2]
    simp only [e]
    split_ifs with hq
    · subst hq
      simp only [hσ, and_self, hline]
      ring
    · obtain ⟨r, hr, hu⟩ := HasPoints.existsUnique_point P L (ψ p) (φ q)
        fun h' => hq (hφ (h'.symm.trans (hσ p).symm))
      rw [sum_boole, Finset.card_eq_one.mpr ⟨r, by ext x; simpa using ⟨hu x, fun e => e ▸ hr⟩⟩]
      simp
  -- Every eigenvalue of `B` is zero or a square root of `n` times a root of unity.
  have heig (x : F) (hx : x ∈ B.charpoly.roots) :
      x = 0 ∨ x ^ (2 * orderOf σ) = (n : F) ^ orderOf σ := by
    refine or_iff_not_imp_left.mpr fun hx0 => ?_
    have hdet := (Polynomial.mem_roots'.mp hx).2
    rw [Polynomial.IsRoot, eval_charpoly] at hdet
    obtain ⟨v, hv, hBv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have hBv' (p : P) : ∑ q, B p q * v q = x * v p := by
      have := congrFun hBv p
      rw [sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      simpa [scalar_apply, diagonal_apply, mulVec, dotProduct] using this.symm
    have hsum : ∑ q, v q = 0 := by
      have h1 : ∑ p, ∑ q, B p q * v q = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun q _ => ?_
        rw [← sum_mul]
        have : ∑ p, B p q = 0 := by
          simp only [B, A, Matrix.sub_apply, of_apply, sum_sub_distrib, hline, sum_const,
            card_univ, nsmul_eq_mul, hc, sub_self]
        rw [this, zero_mul]
      simp only [hBv', ← mul_sum] at h1
      exact (mul_eq_zero.mp h1).resolve_left hx0
    have hAv (p : P) : ∑ q, A p q * v q = x * v p := by
      rw [← hBv' p]
      simp only [B, Matrix.sub_apply, of_apply, sub_mul, sum_sub_distrib, ← mul_sum, hsum,
        mul_zero, sub_zero]
    have hstep (p : P) : x ^ 2 * v p = n * v (σ p) := by
      calc x ^ 2 * v p = ∑ r, A p r * (x * v r) := by
            rw [pow_two, mul_assoc, ← hAv p, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
        _ = ∑ q, (∑ r, A p r * A r q) * v q := by
            simp only [← hAv, mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = n * v (σ p) := by
            simp only [hAA, add_mul, one_mul, sum_add_distrib, hsum, zero_add, ite_mul, zero_mul,
              sum_ite_eq', mem_univ, ite_true]
    have hiter (e : ℕ) (p : P) : x ^ (2 * e) * v p = (n : F) ^ e * v ((σ ^ e) p) := by
      induction e generalizing p with
      | zero => simp
      | succ e ih =>
        calc _ = x ^ (2 * e) * (x ^ 2 * v p) := by ring
          _ = n * (x ^ (2 * e) * v (σ p)) := by rw [hstep]; ring
          _ = _ := by rw [ih, pow_succ σ, Equiv.Perm.mul_apply]; ring
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
    have := hiter (orderOf σ) p
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at this
    exact mul_right_cancel₀ hp this
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (n : F) (n := 2) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; exact hn0 (by simpa using hr.symm)
  have hint : IsIntegral ℤ (B.trace / r) := by
    rw [trace_eq_sum_roots_charpoly, div_eq_mul_inv, ← Multiset.map_id B.charpoly.roots,
      ← Multiset.sum_map_mul_right]
    refine IsIntegral.multiset_sum fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rcases heig x hx with rfl | hx
    · simpa using isIntegral_zero
    · refine IsIntegral.of_pow (n := 2 * orderOf σ) (by have := orderOf_pos σ; omega) ?_
      have : (x * r⁻¹) ^ (2 * orderOf σ) = 1 := by
        rw [mul_pow, hx, inv_pow, pow_mul r, hr]
        exact mul_inv_cancel₀ (pow_ne_zero _ hn0)
      rw [id, this]
      exact isIntegral_one
  set a := Nat.card {p // p ∈ φ p} with ha
  have htr : B.trace = a - (n + 1) := by
    have h1 : A.trace = a := by
      rw [ha, Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [A, Matrix.trace]
    rw [show B.trace = A.trace - Fintype.card P * c by simp [B, Matrix.trace], h1, hc]
  have hq : IsIntegral ℤ (algebraMap ℚ F (((a : ℚ) - (n + 1)) ^ 2 / n)) := by
    convert hint.pow 2 using 1
    rw [div_pow, hr, htr]
    simp
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := F)).mp hq)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_order P L)).ne'
  rw [eq_div_iff hnQ] at hz
  have hz' : z * n = ((a : ℤ) - (n + 1)) ^ 2 := by
    rw [algebraMap_int_eq, eq_intCast] at hz
    have h1 : ((z * n : ℤ) : ℚ) = ((((a : ℤ) - (n + 1)) ^ 2 : ℤ) : ℚ) := by push_cast; exact hz
    exact Int.cast_injective h1
  exact ⟨z + 2 * (a - (n + 1)) + n, by linear_combination -hz'⟩

end Correlation

/-! ## The hypotheses cannot be dropped -/

/-- Without symmetry of incidence, a bijection from points to lines can avoid every point. -/
example [Finite P] : ∃ φ : P → L, Function.Bijective φ ∧ ∀ p, p ∉ φ p := by
  have := finite_lines (P := P) (L := L)
  cases nonempty_fintype P
  cases nonempty_fintype L
  have hc := card_points_eq_card_lines P L
  obtain ⟨f, hf, hf'⟩ :=
    Nondegenerate.exists_injective_of_card_le (P := Dual L) (L := Dual P) hc.le
  exact ⟨f, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, hc⟩, hf'⟩

/-- Without the configuration `exists_config`, the triangle is a counterexample: sending each
vertex to the opposite side is symmetric and has no absolute point. -/
example : ∃ (_ : Membership (Fin 3) (Fin 3)), Nonempty (HasPoints (Fin 3) (Fin 3)) ∧
    Nonempty (HasLines (Fin 3) (Fin 3)) ∧ (∀ p q : Fin 3, p ∈ q → q ∈ p) ∧
    ∀ p : Fin 3, p ∉ p := by
  let _ : Membership (Fin 3) (Fin 3) := ⟨fun l p => p ≠ l⟩
  have hnd : Configuration.Nondegenerate (Fin 3) (Fin 3) :=
    { exists_point := fun l => ⟨l, fun h => h rfl⟩
      exists_line := fun p => ⟨p, fun h => h rfl⟩
      eq_or_eq := by
        intro p₁ p₂ l₁ l₂ h₁ h₂ h₃ h₄
        change p₁ ≠ l₁ at h₁
        change p₂ ≠ l₁ at h₂
        change p₁ ≠ l₂ at h₃
        change p₂ ≠ l₂ at h₄
        omega }
  refine ⟨inferInstance,
    ⟨{ hnd with mkPoint := fun {l₁ l₂} _ => -(l₁ + l₂), mkPoint_ax := ?_ }⟩,
    ⟨{ hnd with mkLine := fun {l₁ l₂} _ => -(l₁ + l₂), mkLine_ax := ?_ }⟩,
    fun _ _ h => Ne.symm h, fun _ h => h rfl⟩
  · change ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → -(l₁ + l₂) ≠ l₁ ∧ -(l₁ + l₂) ≠ l₂
    decide
  · change ∀ l₁ l₂ : Fin 3, l₁ ≠ l₂ → l₁ ≠ -(l₁ + l₂) ∧ l₂ ≠ -(l₁ + l₂)
    decide

/-- Without finiteness, the standard polarity of the real projective plane has no absolute
point. -/
example : Nonempty (ProjectivePlane (Projectivization ℝ (Fin 3 → ℝ))
      (Projectivization ℝ (Fin 3 → ℝ))) ∧
    (∀ p q : Projectivization ℝ (Fin 3 → ℝ), p ∈ q → q ∈ p) ∧
    ∀ p : Projectivization ℝ (Fin 3 → ℝ), p ∉ p := by
  classical
  refine ⟨⟨inferInstance⟩, fun p q h => Projectivization.orthogonal_comm.mp h, fun p h => ?_⟩
  induction p with | h v hv =>
  exact hv (dotProduct_self_eq_zero.mp ((Projectivization.orthogonal_mk hv hv).mp h))

end D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
