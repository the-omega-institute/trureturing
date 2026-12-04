/- GID: D5/S3/Analytic/MomentMinors/FiveBandGapCompression
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandGapCompression
   mirror-E: none(waiver:five-band-gap-compression)
   anchors: []
   utility: none
   digest: Isolated unit gaps can be removed from the real five-band positivity test. -/
import D5.S3.Analytic.MomentMinors.FiveBandFourProbeSharpSymbol

/-! # Gap compression for five-band probe positivity -/

namespace D5.S3.Analytic.MomentMinors.FiveBandGapCompression

open Finset Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder
open MultibandProbePositivity
open FiveBandFourProbeSharpSymbol (attainingCoefficients)
open ThreeBandProbePositivity (normalization)

/-- The next difference, extended by zero past the last site. -/
def successiveGap {n : ℕ} (p : Fin n → ℤ) (k : ℕ) : ℤ :=
  if hk : k + 1 < n then p ⟨k + 1, hk⟩ - p ⟨k, by omega⟩ else 0

/-- A unit gap belongs to a run of at least two unit gaps. -/
def belongsToUnitPair (g : ℕ → ℤ) (k : ℕ) : Prop :=
  g k = 1 ∧ ((0 < k ∧ g (k - 1) = 1) ∨ g (k + 1) = 1)

private def compress (g : ℕ → ℤ) (k : ℕ) : ℤ :=
  if g k = 1 ∧ ((0 < k ∧ g (k - 1) = 1) ∨ g (k + 1) = 1) then 1 else 2

private theorem compress_bounds (g : ℕ → ℤ) (k : ℕ) :
    1 ≤ compress g k ∧ compress g k ≤ 2 := by
  unfold compress
  split <;> omega

private theorem compress_unit_iff (g : ℕ → ℤ) (k : ℕ) :
    compress g k = 1 ↔ belongsToUnitPair g k := by
  unfold compress belongsToUnitPair
  split <;> simp [*]

private theorem compress_adjacent_unit (g : ℕ → ℤ) {k : ℕ}
    (h₀ : g k = 1) (h₁ : g (k + 1) = 1) :
    compress g k = 1 ∧ compress g (k + 1) = 1 := by
  constructor
  · exact (compress_unit_iff g k).2 ⟨h₀, Or.inr h₁⟩
  · exact (compress_unit_iff g (k + 1)).2 ⟨h₁, Or.inl ⟨by omega, by simpa using h₀⟩⟩

private theorem compress_no_isolated (g : ℕ → ℤ) {k : ℕ} (hk : compress g k = 1) :
    belongsToUnitPair (compress g) k := by
  refine ⟨hk, ?_⟩
  obtain ⟨hg, hleft | hright⟩ := (compress_unit_iff g k).1 hk
  · obtain ⟨hkpos, hprev⟩ := hleft
    refine Or.inl ⟨hkpos, (compress_adjacent_unit g hprev ?_).1⟩
    rwa [show k - 1 + 1 = k by omega]
  · exact Or.inr (compress_adjacent_unit g hg hright).2

private def compressedSites {n : ℕ} (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ k ∈ range i.val, compress (successiveGap p) k

private theorem compressed_difference {n : ℕ} (p : Fin n → ℤ) (i j : Fin n)
    (hij : i ≤ j) :
    compressedSites p j - compressedSites p i = ∑ k ∈ Ico i.val j.val, compress (successiveGap p) k := by
  exact (sum_Ico_eq_sub _ hij).symm

private theorem site_difference {n : ℕ} (p : Fin n → ℤ) (i j : Fin n) (hij : i ≤ j) :
    p j - p i = ∑ k ∈ Ico i.val j.val, successiveGap p k := by
  let f (k : ℕ) : ℤ := if hk : k < n then p ⟨k, hk⟩ else 0
  have hterms : (∑ k ∈ Ico i.val j.val, successiveGap p k) =
      ∑ k ∈ Ico i.val j.val, (f (k + 1) - f k) := by
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Ico.mp hk).2
    have hk1 : k + 1 < n := by omega
    have hk0 : k < n := by omega
    simp [successiveGap, f, hk1, hk0]
  rw [hterms, sum_Ico_eq_sub _ hij, sum_range_sub, sum_range_sub]
  simp [f, i.isLt, j.isLt]

private theorem sum_gap_lower {i j : ℕ} (g : ℕ → ℤ) (hij : i ≤ j)
    (h : ∀ k ∈ Ico i j, 1 ≤ g k) :
    ((j : ℤ) - i) ≤ ∑ k ∈ Ico i j, g k := by
  have hsum := sum_le_sum (f := fun _ => (1 : ℤ)) h
  simpa [Nat.cast_sub hij] using hsum

private theorem compressed_strictMono {n : ℕ} (p : Fin n → ℤ) :
    StrictMono (compressedSites p) := by
  intro i j hij
  have hd := compressed_difference p i j hij.le
  have hh := sum_gap_lower (compress (successiveGap p)) hij.le
    (fun k _ => (compress_bounds _ k).1)
  change i.val < j.val at hij
  omega

private theorem gap_compressedSites {n : ℕ} (p : Fin n → ℤ) (k : ℕ) (hk : k + 1 < n) :
    successiveGap (compressedSites p) k = compress (successiveGap p) k := by
  simp [successiveGap, hk, compressedSites, sum_range_succ]

private theorem gap_pos {n : ℕ} {p : Fin n → ℤ} (hp : StrictMono p)
    (k : ℕ) (hk : k + 1 < n) : 1 ≤ successiveGap p k := by
  have h := hp (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
  simp only [successiveGap, hk, dite_true]
  omega

private def edge (x r : ℝ) (d : ℤ) : ℝ :=
  if |d| = 1 then x else if |d| = 2 then r else 0

private theorem edge_compare {n : ℕ} {p : Fin n → ℤ} (hp : StrictMono p)
    {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (i j : Fin n) (hij : i < j) :
    edge x r (p j - p i) ≤ edge x r (compressedSites p j - compressedSites p i) := by
  have hd := site_difference p i j hij.le
  have he := compressed_difference p i j hij.le
  have horig := sum_gap_lower (successiveGap p) hij.le
    (fun k hk => gap_pos hp k (by have := (mem_Ico.mp hk).2; omega))
  have hnew := sum_gap_lower (compress (successiveGap p)) hij.le
    (fun k _ => (compress_bounds _ k).1)
  change i.val < j.val at hij
  have hi : 0 ≤ p j - p i := by omega
  have hj : 0 ≤ compressedSites p j - compressedSites p i := by omega
  by_cases h₁ : j.val = i.val + 1
  · rw [h₁, Nat.Ico_succ_singleton, sum_singleton] at hd he
    have hs := compress_bounds (successiveGap p) i.val
    have hr := hx.trans hxr
    unfold edge
    rw [abs_of_nonneg hi, abs_of_nonneg hj, hd, he]
    by_cases keep : compress (successiveGap p) i.val = 1
    · have hold := ((compress_unit_iff (successiveGap p) i.val).mp keep).1
      simp [keep, hold]
    · have hc : compress (successiveGap p) i.val = 2 := by omega
      rw [hc]
      norm_num
      split_ifs <;> first | assumption | rfl
  by_cases h₂ : j.val = i.val + 2
  · have hIco : Ico i.val j.val = {i.val, i.val + 1} := by
      ext k
      simp only [mem_Ico, mem_insert, mem_singleton]
      omega
    have hne : i.val ∉ ({i.val + 1} : Finset ℕ) := by simp
    rw [hIco, sum_insert hne, sum_singleton] at hd he
    have hfirst := gap_pos hp i.val (by omega)
    have hnext := gap_pos hp (i.val + 1) (by omega)
    have hs := compress_bounds (successiveGap p) i.val
    have ht := compress_bounds (successiveGap p) (i.val + 1)
    have hr := hx.trans hxr
    unfold edge
    rw [abs_of_nonneg hi, abs_of_nonneg hj, hd, he]
    by_cases pair : successiveGap p i.val + successiveGap p (i.val + 1) = 2
    · obtain ⟨hleft, hright⟩ := compress_adjacent_unit (successiveGap p)
        (show successiveGap p i.val = 1 by omega) (show successiveGap p (i.val + 1) = 1 by omega)
      simp [pair, hleft, hright]
    · have ho : successiveGap p i.val + successiveGap p (i.val + 1) ≠ 1 := by omega
      have hc : compress (successiveGap p) i.val + compress (successiveGap p) (i.val + 1) ≠ 1 := by omega
      simp [pair, ho, hc]
      split_ifs
      · exact hr
      · rfl
  have ho : 2 < p j - p i := by omega
  have hc : 2 < compressedSites p j - compressedSites p i := by omega
  simp [edge, abs_of_pos (show 0 < p j - p i by omega),
    abs_of_pos (show 0 < compressedSites p j - compressedSites p i by omega),
    show p j - p i ≠ 1 by omega, show p j - p i ≠ 2 by omega,
    show compressedSites p j - compressedSites p i ≠ 1 by omega,
    show compressedSites p j - compressedSites p i ≠ 2 by omega]

private theorem posSemidef_of_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hsym : ∀ i j, A i j = A j i)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (hB : (1 - B.map Complex.ofReal).PosSemidef) :
    (1 - A.map Complex.ofReal).PosSemidef := by
  let M : Matrix ι ι ℂ := 1 - A.map Complex.ofReal
  have hH : M.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [M]
    · simp [M, hij, Ne.symm hij, hsym i j]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro c
  have hself : IsSelfAdjoint (star c ⬝ᵥ M *ᵥ c) :=
    hH.star_dotProduct_mulVec_comm c c
  apply (Complex.re_nonneg_iff_nonneg hself).mp
  have hdiag (i : ι) : (star (c i) * c i).re = ‖c i‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm (i j : ι) :
      (star (c i) * ((A i j : ℂ) * c j)).re ≤ A i j * (‖c i‖ * ‖c j‖) := by
    rw [show star (c i) * ((A i j : ℂ) * c j) =
      (A i j : ℂ) * (star (c i) * c j) by ring, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (hA i j)
    simpa using Complex.re_le_norm (star (c i) * c j)
  let v (i : ι) : ℂ := ‖c i‖
  have htest := hB.dotProduct_mulVec_nonneg v
  have htestRe := (Complex.re_nonneg_iff_nonneg (hB.isHermitian.star_dotProduct_mulVec_comm v v)).mpr htest
  have hdiag_split (T : Matrix ι ι ℝ) (a : ι → ℂ) :
      (star a ⬝ᵥ (1 - T.map Complex.ofReal) *ᵥ a).re =
      (∑ i, (star (a i) * a i).re) -
        ∑ i, ∑ j, (star (a i) * ((T i j : ℂ) * a j)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    simp [dotProduct, Matrix.mulVec, mul_sum, Complex.re_sum]
  have hvdiag (i : ι) : (star (v i) * v i).re = ‖c i‖ ^ 2 := by
    simp [v, Complex.star_def, pow_two]
  have hvterm (i j : ι) :
      (star (v i) * ((B i j : ℂ) * v j)).re = B i j * (‖c i‖ * ‖c j‖) := by
    simp [v, Complex.star_def, Complex.mul_re]
    ring
  rw [hdiag_split] at htestRe
  dsimp only [M]
  rw [hdiag_split]
  simp_rw [hdiag, hvdiag, hvterm] at *
  have hsum : (∑ i, ∑ j, (star (c i) * ((A i j : ℂ) * c j)).re) ≤
      ∑ i, ∑ j, B i j * (‖c i‖ * ‖c j‖) := by
    apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact (hterm i j).trans (mul_le_mul_of_nonneg_right (hAB i j) (by positivity))
  linarith only [htestRe, hsum]

private def adjacency {n : ℕ} (x r : ℝ) (p : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => edge x r (p j - p i)

private theorem section_eq {n : ℕ} (x r : ℝ) {p : Fin n → ℤ} (hp : StrictMono p) :
    sectionMatrix (attainingCoefficients x r) p = 1 - (adjacency x r p).map Complex.ofReal := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sectionMatrix, attainingCoefficients, adjacency, edge]
  · have hdiff : p j - p i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hp.injective h.symm))
    simp only [sectionMatrix, attainingCoefficients, adjacency, edge, Matrix.of_apply,
      Matrix.sub_apply, map_apply, Matrix.one_apply, hij, ite_false, hdiff, zero_sub]
    split_ifs <;> simp

/-- For two nonpositive off-diagonal bands with the farther band at least as large in modulus,
only the lattice words over gaps one and two with no isolated unit gap need to be tested. -/
theorem all_probes_posSemidef_iff_no_isolated_unit_gap {n : ℕ} (hn : 0 < n)
    {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ y : ℝ, y ∉ Set.Icc b (b + w) → u y = 0)
    {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) :
    let a := attainingCoefficients x r
    (∀ t : Fin n → ℝ, (gram u L 2 a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
        (∀ k, k + 1 < n → successiveGap p k ≤ 2) →
        (∀ k, successiveGap p k = 1 → belongsToUnitPair (successiveGap p) k) →
        (sectionMatrix a p).PosSemidef) := by
  let a := attainingCoefficients x r
  have ha : ∀ d, 2 < |d| → a d = 0 := by
    intro d hd
    have h₀ : d ≠ 0 := by rintro rfl; norm_num at hd
    have h₁ : |d| ≠ 1 := by omega
    simp [a, attainingCoefficients, h₀, h₁, ne_of_gt hd]
  have hc : ∀ d, a (-d) = conj (a d) := by
    intro d
    simp only [a, attainingCoefficients, abs_neg, neg_eq_zero]
    split_ifs <;> simp
  have hbounded := all_probes_posSemidef_iff_bounded_patterns hn hu hU hL hw hsupp 2 a ha hc
  constructor
  · intro h p hp₀ hp hgap _
    apply hbounded.mp h p hp₀ hp
    intro i j hij
    have hk : i.val + 1 < n := hij ▸ j.isLt
    have hg := hgap i.val hk
    have heq : (⟨i.val + 1, hk⟩ : Fin n) = j := Fin.ext hij.symm
    simpa [successiveGap, hk, heq] using hg.trans (by decide : (2 : ℤ) ≤ 2 + 1)
  · intro h
    apply hbounded.mpr
    intro p _ hp _
    let q := compressedSites p
    have hq := compressed_strictMono p
    have hqbound (k : ℕ) (hk : k + 1 < n) : successiveGap q k ≤ 2 := by
      rw [show successiveGap q k = compress (successiveGap p) k from gap_compressedSites p k hk]
      exact (compress_bounds _ _).2
    have hqnonisolated (k : ℕ) (hk : successiveGap q k = 1) : belongsToUnitPair (successiveGap q) k := by
      have hkvalid : k + 1 < n := by
        by_contra hf
        simp [successiveGap, hf] at hk
      have hkcomp : compress (successiveGap p) k = 1 := (gap_compressedSites p k hkvalid).symm.trans hk
      obtain ⟨_, hpast | hnext⟩ := compress_no_isolated (successiveGap p) hkcomp
      · obtain ⟨hkpos, hpast⟩ := hpast
        exact ⟨hk, Or.inl ⟨hkpos, (gap_compressedSites p (k - 1) (by omega)).trans hpast⟩⟩
      · have hnext₀ := ((compress_unit_iff (successiveGap p) (k + 1)).mp hnext).1
        have hnextvalid : k + 1 + 1 < n := by
          by_contra hf
          simp [successiveGap, hf] at hnext₀
        exact ⟨hk, Or.inr ((gap_compressedSites p (k + 1) hnextvalid).trans hnext)⟩
    have hqPSD := h q (by simp [q, compressedSites]) hq hqbound hqnonisolated
    change (sectionMatrix (attainingCoefficients x r) q).PosSemidef at hqPSD
    change (sectionMatrix (attainingCoefficients x r) p).PosSemidef
    rw [section_eq x r hq] at hqPSD
    rw [section_eq x r hp]
    apply posSemidef_of_entrywise _ _ _ _ _ hqPSD
    · intro i j
      simp [adjacency, edge, abs_sub_comm]
    · intro i j
      simp only [adjacency, Matrix.of_apply, edge]
      split_ifs
      · exact hx
      · exact hx.trans hxr
      · rfl
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact edge_compare hp hx hxr i j hij
      · simp [adjacency, edge]
      · simpa [adjacency, edge, abs_sub_comm] using edge_compare hp hx hxr j i hji

end D5.S3.Analytic.MomentMinors.FiveBandGapCompression
