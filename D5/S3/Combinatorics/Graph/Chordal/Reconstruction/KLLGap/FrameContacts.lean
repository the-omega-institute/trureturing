/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/FrameContacts
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The tight-frame identity gives the sum and cardinality of shared signed columns. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import Mathlib.NumberTheory.Real.GoldenRatio

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem dot_add_right {d : ℕ} (u v w : Fin d → ℝ) :
    dot u (v + w) = dot u v + dot u w := by
  simp [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    dot u (c • v) = c * dot u v := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_sum_right {I : Type*} {d : ℕ} (u : Fin d → ℝ)
    (v : I → Fin d → ℝ) (S : Finset I) :
    dot u (∑ i ∈ S, v i) = ∑ i ∈ S, dot u (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dot]
  | @insert i S hi ih => rw [sum_insert hi, sum_insert hi, dot_add_right, ih]

theorem dot_symm {d : ℕ} (u v : Fin d → ℝ) :
    dot u v = dot v u := by
  simp [dot, mul_comm]

private theorem signed_column {d : ℕ} {L c : ℝ} (v p q : Fin d → ℝ)
    (hp : p = v ∨ p = -v) (hL : dot v v = L) (hc : dot p q = c) :
    (dot p v + dot q v) • v = (L + c) • p := by
  rcases hp with rfl | rfl
  · rw [hL, dot_symm q, hc]
  · have hneg (u : Fin d → ℝ) : dot u (-v) = -dot u v := by simp [dot]
    rw [dot_symm (-v), hneg v, hL]
    have hq := dot_symm (-v) q
    rw [hc, hneg q] at hq
    have he : dot q v = -c := by linarith only [hq]
    rw [he]
    module

/-- In an equiangular tight frame, the shared columns for two distinguished
signed labels have an explicit sum. The labels lie on different frame lines,
and the selected columns use their orientations positive on the first label. -/
theorem shared_columns_sum {I : Type*} [Fintype I] {d : ℕ}
    (v : I → Fin d → ℝ) {i k : I} (hik : i ≠ k)
    (p q : Fin d → ℝ) (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    {L t c T : ℝ} (ht : 0 < t) (hL : ∀ j, dot (v j) (v j) = L)
    (hc : dot p q = c)
    (heq : ∀ j, j ≠ i → j ≠ k →
      (dot p (v j) = t ∨ dot p (v j) = -t) ∧
      (dot q (v j) = t ∨ dot q (v j) = -t))
    (hframe : ∀ x : Fin d → ℝ, (∑ j, dot x (v j) • v j) = T • x) :
    ∃ S : Finset I, ∃ column : I → Fin d → ℝ,
      (∀ j ∈ S, dot p (column j) = t ∧ dot q (column j) = t ∧
        (column j = v j ∨ column j = -v j)) ∧
      (2 * t) • (∑ j ∈ S, column j) = (T - L - c) • (p + q) ∧
      (2 * t ^ 2) * (S.card : ℝ) = (T - L - c) * (L + c) := by
  classical
  let S := univ.filter fun j => j ≠ i ∧ j ≠ k ∧
    dot p (v j) * dot q (v j) > 0
  let column (j : I) := if 0 < dot p (v j) then v j else -v j
  have hpL : dot p p = L := by rcases hp with rfl | rfl <;> simp [dot, ← hL i]
  have hqL : dot q q = L := by rcases hq with rfl | rfl <;> simp [dot, ← hL k]
  have hcols (j : I) (hj : j ∈ S) :
      dot p (column j) = t ∧ dot q (column j) = t ∧
        (column j = v j ∨ column j = -v j) := by
    obtain ⟨hji, hjk, hpos⟩ := (mem_filter.mp hj).2
    obtain ⟨hpa | hpa, hqa | hqa⟩ := heq j hji hjk
    · simp [column, hpa, hqa, ht]
    · rw [hpa, hqa] at hpos
      nlinarith
    · rw [hpa, hqa] at hpos
      nlinarith
    · have hn : ¬ 0 < -t := by linarith
      simp [column, hpa, hqa, hn, show
        ∀ u : Fin d → ℝ, dot u (-v j) = -dot u (v j) by intro u; simp [dot]]
  have hdec (j : I) : (dot p (v j) + dot q (v j)) • v j =
      (if j = i then (L + c) • p else 0) +
      (if j = k then (L + c) • q else 0) +
      (if j ∈ S then (2 * t) • column j else 0) := by
    by_cases hji : j = i
    · subst j
      simpa [S, hik] using signed_column (v i) p q hp (hL i) hc
    by_cases hjk : j = k
    · subst j
      rw [add_comm]
      have hc' : dot q p = c := (dot_symm q p).trans hc
      simpa [S, Ne.symm hik] using signed_column (v k) q p hq (hL k) hc'
    obtain ⟨hpa | hpa, hqa | hqa⟩ := heq j hji hjk
    · have hprod := mul_pos ht ht
      simp [S, column, hji, hjk, hpa, hqa, ht, hprod, two_mul]
    · have hprod := mul_neg_of_pos_of_neg ht (neg_lt_zero.mpr ht)
      have hmem : j ∉ S := by
        intro h
        apply hprod.not_gt
        simpa only [hpa, hqa] using (mem_filter.mp h).2.2.2
      simp [hmem, hji, hjk, hpa, hqa]
    · have hprod := mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) ht
      have hmem : j ∉ S := by
        intro h
        apply hprod.not_gt
        simpa only [hpa, hqa] using (mem_filter.mp h).2.2.2
      simp [hmem, hji, hjk, hpa, hqa]
    · have hprod := mul_pos_of_neg_of_neg (neg_lt_zero.mpr ht) (neg_lt_zero.mpr ht)
      have hn : ¬ 0 < -t := (neg_lt_zero.mpr ht).not_gt
      have hmem : j ∈ S := mem_filter.mpr ⟨mem_univ _, hji, hjk, by rwa [hpa, hqa]⟩
      simp only [hpa, hqa, hji, hjk, ite_false, zero_add, hmem, ite_true, column, hn]
      module
  have hsum :
      (∑ j, (dot p (v j) + dot q (v j)) • v j) =
        (L + c) • p + (L + c) • q + (2 * t) • (∑ j ∈ S, column j) := by
    simp only [hdec, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [smul_sum]
    congr 1
    have hfilter : univ.filter (fun j => j ∈ S) = S := by ext j; simp
    rw [← hfilter, sum_filter]
    simp
  have hleft :
      (∑ j, (dot p (v j) + dot q (v j)) • v j) = T • (p + q) := by
    simp only [add_smul, sum_add_distrib, hframe, smul_add]
  have hvec : (2 * t) • (∑ j ∈ S, column j) = (T - L - c) • (p + q) := by
    rw [hleft] at hsum
    have hm : (T - L - c) • (p + q) =
        T • (p + q) - ((L + c) • p + (L + c) • q) := by module
    rw [hm, hsum]
    abel
  refine ⟨S, column, hcols, hvec, ?_⟩
  have hdot := congrArg (dot p) hvec
  rw [dot_smul_right, dot_sum_right, dot_smul_right, dot_add_right, hpL, hc] at hdot
  have hconst : (∑ j ∈ S, dot p (column j)) = (S.card : ℝ) * t := by
    exact (sum_congr rfl fun j hj => (hcols j hj).1).trans (by simp [nsmul_eq_mul])
  rw [hconst] at hdot
  calc
    _ = (2 * t) * ((S.card : ℝ) * t) := by ring
    _ = _ := hdot

#print axioms shared_columns_sum
section PositiveFace

/-- A positive clique of equiangular signed labels admits an explicit
supporting functional and a coordinate left inverse. The outside bound is
strict because the diagonal entry exceeds the common positive pairing. -/
theorem positive_face_support {I : Type*} {d : ℕ}
    (S : Finset I) (p : I → Fin d → ℝ) {L t : ℝ}
    (ht : 0 ≤ t) (hLt : t < L)
    (hself : ∀ i ∈ S, dot (p i) (p i) = L)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → dot (p i) (p j) = t)
    (hother : ∀ j ∉ S, ∀ i ∈ S, |dot (p i) (p j)| ≤ t) :
    ∃ x : Fin d → ℝ, ∃ coord : I → Fin d → ℝ,
      (∀ i ∈ S, dot x (p i) = 1) ∧
      (∀ j ∉ S, |dot x (p j)| ≤ (S.card : ℝ) * t / (L - t + (S.card : ℝ) * t)) ∧
      (∀ i ∈ S, ∀ j ∈ S, dot (coord i) (p j) =
        @ite ℝ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ j ∉ S, ∀ i ∈ S, |dot (coord i) (p j)| ≤ 2 * t / (L - t)) := by
  classical
  let D : ℝ := L - t + (S.card : ℝ) * t
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sub_pos.mpr hLt) (by positivity)
  let x : Fin d → ℝ := D⁻¹ • (∑ i ∈ S, p i)
  let coord (i : I) : Fin d → ℝ := (L - t)⁻¹ • (p i - t • x)
  have hsum_in (j : I) (hj : j ∈ S) : dot (∑ i ∈ S, p i) (p j) = D := by
    rw [dot_symm, dot_sum_right]
    have hpoint (i : I) (hi : i ∈ S) :
        dot (p j) (p i) = t + (if i = j then L - t else 0) := by
      by_cases h : i = j
      · subst i
        simp [hself j hj]
      · simp [h, hpair j hj i hi (Ne.symm h)]
    rw [sum_congr rfl hpoint, sum_add_distrib, sum_ite_eq', ite_eq_left hj]
    simp only [sum_const, nsmul_eq_mul, D]
    ring
  have hin (j : I) (hj : j ∈ S) : dot x (p j) = 1 := by
    have h := hsum_in j hj
    rw [dot_symm, dot_smul_right, dot_symm (p j), h, inv_mul_cancel₀ hD.ne']
  have hout (j : I) (hj : j ∉ S) : |dot x (p j)| ≤ (S.card : ℝ) * t / D := by
    have hsum : |dot (p j) (∑ i ∈ S, p i)| ≤ (S.card : ℝ) * t := by
      rw [dot_sum_right]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ i ∈ S, t := sum_le_sum fun i hi => by
          rw [dot_symm (p j)]
          exact hother j hj i hi
        _ = _ := by simp [nsmul_eq_mul]
    rw [dot_symm, dot_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hD.le),
      div_eq_mul_inv, mul_comm ((S.card : ℝ) * t)]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD.le)
  have hxunit (j : I) (hj : j ∉ S) : |dot x (p j)| ≤ 1 := by
    apply (hout j hj).trans
    exact (div_le_one₀ hD).mpr (by unfold D; linarith)
  have hcoord (i j : I) :
      dot (coord i) (p j) = (dot (p i) (p j) - t * dot x (p j)) / (L - t) := by
    have hsub (u v w : Fin d → ℝ) : dot u (v - w) = dot u v - dot u w := by
      simp [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
    unfold coord
    rw [dot_symm, dot_smul_right, hsub, dot_smul_right,
      dot_symm (p j) (p i), dot_symm (p j) x]
    ring
  refine ⟨x, coord, hin, hout, ?_, ?_⟩
  · intro i hi j hj
    rw [hcoord, hin j hj, mul_one]
    by_cases h : i = j
    · subst j
      simp [hself i hi, (sub_pos.mpr hLt).ne']
    · simp [h, hpair i hi j hj h]
  · intro j hj i hi
    rw [hcoord, abs_div, abs_of_pos (sub_pos.mpr hLt)]
    apply (div_le_div_iff_of_pos_right (sub_pos.mpr hLt)).mpr
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg ht]
    nlinarith only [hother j hj i hi, mul_le_mul_of_nonneg_left (hxunit j hj) ht]

end PositiveFace

#print axioms positive_face_support
/-- A tight frame converts bounded nearby input evaluations into a bound
on the coordinate size of a curl. The coordinate error uses a uniform
bound on every input entry. -/
theorem curl_l1_le_of_perturbed_frame {I : Type*} [Fintype I] {d : ℕ}
    (v w : I → Fin d → ℝ) (x : Fin d → ℝ) {L T b : ℝ}
    (hT : 0 < T) (hb : 0 ≤ b)
    (hentries : ∀ j a, |v j a| ≤ L)
    (hclose : ∀ j a, |v j a - w j a| ≤ b)
    (hframe : (∑ j, dot x (v j) • v j) = T • x)
    (hcurl : ∀ j, |dot (w j) x| ≤ 1)
    (hsmall : (d : ℝ) * (Fintype.card I : ℝ) * L * b ≤ T / 2) :
    ∑ a, |x a| ≤ 2 * (d : ℝ) * (Fintype.card I : ℝ) * L / T := by
  classical
  let X : ℝ := ∑ a, |x a|
  have hX : 0 ≤ X := sum_nonneg fun _ _ => abs_nonneg _
  have hδ (j : I) : |dot (v j) x - dot (w j) x| ≤ b * X := by
    unfold dot X
    rw [← sum_sub_distrib, mul_sum]
    have hrow (a : Fin d) : v j a * x a - w j a * x a =
        (v j a - w j a) * x a := by ring
    simp only [hrow]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hclose j a) (abs_nonneg _)
  have hdot (j : I) : |dot (v j) x| ≤ 1 + b * X := by
    have eq : dot (v j) x = dot (w j) x + (dot (v j) x - dot (w j) x) := by ring
    rw [eq]
    exact (abs_add_le _ _).trans (add_le_add (hcurl j) (hδ j))
  have hrow (a : Fin d) :
      T * |x a| ≤ (Fintype.card I : ℝ) * (L * (1 + b * X)) := by
    have hframe' := congrFun hframe a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hframe'
    rw [← abs_of_pos hT, ← abs_mul, ← hframe']
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j : I, L * (1 + b * X) := sum_le_sum fun j _ => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hentries j a) (by rw [dot_symm]; exact hdot j)
          (abs_nonneg _) (by linarith [abs_nonneg (v j a), hentries j a])
      _ = _ := by simp [nsmul_eq_mul]
  have htX : T * X ≤ (d : ℝ) * (Fintype.card I : ℝ) * L * (1 + b * X) := by
    unfold X at hrow ⊢
    rw [mul_sum]
    refine (sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin d))) => hrow a)).trans ?_
    simp [nsmul_eq_mul]
    ring_nf
    rfl
  apply (le_div_iff₀ hT).mpr
  change X * T ≤ _
  nlinarith only [htX, mul_le_mul_of_nonneg_right hsmall hX]

/-- Uniform entrywise perturbations of the dual inputs change their curl
evaluations by at most the entrywise error times the coordinate sum norm. -/
theorem dot_sub_le_of_coordinate_error {d : ℕ} (u v x : Fin d → ℝ) {b C : ℝ}
    (hb : 0 ≤ b) (hclose : ∀ a, |u a - v a| ≤ b)
    (hx : ∑ a, |x a| ≤ C) :
    |dot u x - dot v x| ≤ b * C := by
  unfold dot
  rw [← sum_sub_distrib]
  have hrow (a : Fin d) : u a * x a - v a * x a = (u a - v a) * x a := by ring
  simp only [hrow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, b * |x a| := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hclose a) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hx hb

#print axioms curl_l1_le_of_perturbed_frame
#print axioms dot_sub_le_of_coordinate_error



section Icosahedral

local notation "φ" => Real.goldenRatio

/-- The six representatives of the icosahedral lines, with opposite
representatives supplied by negation. -/
noncomputable def icosahedralColumn : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, φ], ![0, 1, -φ], ![φ, 0, 1], ![φ, 0, -1], ![1, φ, 0], ![1, -φ, 0]]

theorem icosahedralColumn_self (i : Fin 6) :
    dot (icosahedralColumn i) (icosahedralColumn i) = φ + 2 := by
  fin_cases i <;>
    norm_num [icosahedralColumn, dot, Fin.sum_univ_three, ← pow_two, Real.goldenRatio_sq] <;> ring

theorem icosahedralColumn_pair (i j : Fin 6) (h : i ≠ j) :
    dot (icosahedralColumn i) (icosahedralColumn j) = φ ∨
      dot (icosahedralColumn i) (icosahedralColumn j) = -φ := by
  fin_cases i <;> fin_cases j
  all_goals first | contradiction | norm_num [icosahedralColumn, dot, Fin.sum_univ_three,
    ← pow_two, Real.goldenRatio_sq]

theorem icosahedralColumn_frame (x : Fin 3 → ℝ) :
    (∑ j, dot x (icosahedralColumn j) • icosahedralColumn j) = (2 * (φ + 2)) • x := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;>
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_three, icosahedralColumn, dot, ← pow_two] <;>
    first
    | linear_combination (2 * x 0) * Real.goldenRatio_sq
    | linear_combination (2 * x 1) * Real.goldenRatio_sq
    | linear_combination (2 * x 2) * Real.goldenRatio_sq

/-- For a six-line icosahedral frame the two common sign columns have a sum
proportional to the signed pair. The coefficient is `φ - 1` for positive
pairing and `φ` for negative pairing. -/
theorem icosahedral_shared_columns {I : Type*} [Fintype I]
    (v : I → Fin 3 → ℝ) {i k : I} (hik : i ≠ k)
    (p q : Fin 3 → ℝ) (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    {c : ℝ} (hc : dot p q = c) (hc' : c = φ ∨ c = -φ)
    (hL : ∀ j, dot (v j) (v j) = φ + 2)
    (heq : ∀ j, j ≠ i → j ≠ k →
      (dot p (v j) = φ ∨ dot p (v j) = -φ) ∧
      (dot q (v j) = φ ∨ dot q (v j) = -φ))
    (hframe : ∀ x : Fin 3 → ℝ, (∑ j, dot x (v j) • v j) = (2 * (φ + 2)) • x) :
    ∃ S : Finset I, ∃ column : I → Fin 3 → ℝ,
      (∀ j ∈ S, dot p (column j) = φ ∧ dot q (column j) = φ ∧
        (column j = v j ∨ column j = -v j)) ∧
      S.card = 2 ∧
      (c = φ → ∑ j ∈ S, column j = (φ - 1) • (p + q)) ∧
      (c = -φ → ∑ j ∈ S, column j = φ • (p + q)) := by
  obtain ⟨S, col, hcol, hsum, hcard⟩ :=
    shared_columns_sum v hik p q hp hq Real.goldenRatio_pos hL hc heq hframe
  have hφ := Real.goldenRatio_sq
  have hφpos := Real.goldenRatio_pos
  have hT : 2 * (φ + 2) - (φ + 2) - c = φ + 2 - c := by ring
  rw [hT] at hsum hcard
  have hcardEq : (S.card : ℝ) = 2 := by
    have hR : (φ + 2 - c) * (φ + 2 + c) = 2 * φ ^ 2 * 2 := by
      rcases hc' with rfl | rfl <;> nlinarith only [hφ]
    rw [hR] at hcard
    exact mul_left_cancel₀ (by positivity : (2 * φ ^ 2 : ℝ) ≠ 0) hcard
  refine ⟨S, col, hcol, by exact_mod_cast hcardEq, ?_, ?_⟩
  · intro hcpos
    rw [hcpos, add_sub_cancel_left] at hsum
    have hcoef : 2 * φ * (φ - 1) = 2 := by nlinarith only [hφ]
    conv at hsum =>
      rhs
      rw [← hcoef, mul_smul]
    ext a
    have he := congrFun hsum a
    change (2 * φ) * (∑ j ∈ S, col j) a =
      (2 * φ) * ((φ - 1) • (p + q)) a at he
    exact mul_left_cancel₀ (by positivity : (2 * φ : ℝ) ≠ 0) he
  · intro hcneg
    rw [hcneg] at hsum
    have hcoef : φ + 2 - -φ = 2 * φ * φ := by nlinarith only [hφ]
    conv at hsum =>
      rhs
      rw [hcoef, mul_smul]
    ext a
    have he := congrFun hsum a
    change (2 * φ) * (∑ j ∈ S, col j) a =
      (2 * φ) * (φ • (p + q)) a at he
    exact mul_left_cancel₀ (by positivity : (2 * φ : ℝ) ≠ 0) he

/-- Two scalar contact rows sharing a sign profile cannot saturate an
icosahedral triangle. The three rows are oriented in transit order, so their
signed curl is their first two rows minus the chord row. -/
theorem icosahedral_positive_contact_loss {I : Type*} [Fintype I]
    (v : I → Fin 3 → ℝ) {i k : I} (hik : i ≠ k)
    (p q : Fin 3 → ℝ) (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    (hc : dot p q = φ)
    (hL : ∀ j, dot (v j) (v j) = φ + 2)
    (heq : ∀ j, j ≠ i → j ≠ k →
      (dot p (v j) = φ ∨ dot p (v j) = -φ) ∧
      (dot q (v j) = φ ∨ dot q (v j) = -φ))
    (hframe : ∀ x : Fin 3 → ℝ, (∑ j, dot x (v j) • v j) = (2 * (φ + 2)) • x)
    (r₁ r₂ r₃ : (Fin 3 → ℝ) → ℝ) (curl : Fin 3 → ℝ)
    (hrows : ∀ x, r₁ x + r₂ x - r₃ x = dot x curl)
    (hcap₃ : ∀ j, r₃ (v j) ≤ 1 ∧ r₃ (-v j) ≤ 1)
    (hpcap : dot p curl ≤ 1) (hqcap : dot q curl ≤ 1) :
    ∃ S : Finset I, ∃ col : I → Fin 3 → ℝ,
      (∀ j ∈ S, dot p (col j) = φ ∧ dot q (col j) = φ ∧
        (col j = v j ∨ col j = -v j)) ∧ S.card = 2 ∧
      2 * (2 - φ) ≤
        (1 - r₁ p) + (1 - r₁ q) + (1 - r₂ p) + (1 - r₂ q) +
          ∑ j ∈ S, ((1 - r₁ (col j)) + (1 - r₂ (col j))) := by
  obtain ⟨S, col, hcol, hcard, hpos, _⟩ :=
    icosahedral_shared_columns v hik p q hp hq hc (Or.inl rfl) hL heq hframe
  have hd :
      (∑ j ∈ S, dot (col j) curl) = (φ - 1) * (dot p curl + dot q curl) := by
    rw [dot_symm p curl, dot_symm q curl]
    rw [← dot_add_right, ← dot_smul_right, ← hpos rfl, dot_sum_right]
    exact sum_congr rfl fun j _ => dot_symm _ _
  have h₃ (j : I) (hj : j ∈ S) : r₃ (col j) ≤ 1 := by
    rcases (hcol j hj).2.2 with h | h
    · rw [h]
      exact (hcap₃ j).1
    · rw [h]
      exact (hcap₃ j).2
  have hp₃ : r₃ p ≤ 1 := by
    rcases hp with rfl | rfl
    · exact (hcap₃ i).1
    · exact (hcap₃ i).2
  have hq₃ : r₃ q ≤ 1 := by
    rcases hq with rfl | rfl
    · exact (hcap₃ k).1
    · exact (hcap₃ k).2
  have hsum : (∑ j ∈ S, ((1 - r₁ (col j)) + (1 - r₂ (col j)))) ≥
      2 - (φ - 1) * (dot p curl + dot q curl) := by
    have hs : (∑ j ∈ S, (1 - dot (col j) curl)) =
        2 - (φ - 1) * (dot p curl + dot q curl) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_ofNat, hd]
    rw [← hs]
    apply sum_le_sum
    intro j hj
    linarith only [hrows (col j), h₃ j hj]
  have hφ := Real.one_lt_goldenRatio
  have hbound := mul_le_mul_of_nonneg_left
    (show dot p curl + dot q curl ≤ 2 by linarith) (sub_nonneg.mpr hφ.le)
  have hpbound : 0 ≤ (1 - r₁ p) + (1 - r₂ p) := by linarith only [hrows p, hp₃, hpcap]
  have hqbound : 0 ≤ (1 - r₁ q) + (1 - r₂ q) := by linarith only [hrows q, hq₃, hqcap]
  refine ⟨S, col, hcol, hcard, ?_⟩
  nlinarith only [hbound, hsum, hpbound, hqbound]

private def rowEval (x : Fin 3 → ℝ) : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj x

private noncomputable def sumRows {I : Type*} (S : Finset I)
    (col : I → Fin 3 → ℝ) : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ S, rowEval (col j)

noncomputable def signedProfile (p : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if 0 < dot p x then 1 else -1

private theorem eval_sumRows {I : Type*} (S : Finset I) (col : I → Fin 3 → ℝ)
    (r : (Fin 3 → ℝ) → ℝ) : sumRows S col r = ∑ j ∈ S, r (col j) := by
  simp [sumRows, rowEval]

/-- A common scalar evaluator has unit coefficient mass, has controlled
value on legitimate curls, and separates two compatible profiles by a
uniform positive margin. An equal pair can use any positive-pair companion. -/
theorem icosahedral_strip_form {I : Type*} [Fintype I]
    (v : I → Fin 3 → ℝ) {i k : I} (hik : i ≠ k)
    (p q : Fin 3 → ℝ) (hp : p = v i ∨ p = -v i) (hq : q = v k ∨ q = -v k)
    (hc : dot p q = φ ∨ dot p q = -φ)
    (hL : ∀ j, dot (v j) (v j) = φ + 2)
    (heq : ∀ j, j ≠ i → j ≠ k →
      (dot p (v j) = φ ∨ dot p (v j) = -φ) ∧
      (dot q (v j) = φ ∨ dot q (v j) = -φ))
    (hframe : ∀ x : Fin 3 → ℝ, (∑ j, dot x (v j) • v j) = (2 * (φ + 2)) • x) :
    ∃ (F : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ) (a : ℝ),
      (∀ (r : (Fin 3 → ℝ) → ℝ) (C : ℝ),
        (∀ j, |r (v j)| ≤ C ∧ |r (-v j)| ≤ C) → |F r| ≤ C) ∧
      (∀ x : Fin 3 → ℝ,
        (∀ j, |dot (v j) x| ≤ 1) → F (fun u => dot u x) ≤ a) ∧
      a + (2 - φ) ≤ F (signedProfile p) ∧
      a + (2 - φ) ≤ F (signedProfile q) ∧ (dot p q = φ → a = φ - 1) := by
  classical
  obtain ⟨S, col, hcol, hcard, hpos, hneg⟩ :=
    icosahedral_shared_columns v hik p q hp hq rfl hc hL heq hframe
  have hφ0 := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_sq
  have hpL : dot p p = φ + 2 := by
    rcases hp with rfl | rfl
    · exact hL i
    · simpa [dot] using hL i
  have hqL : dot q q = φ + 2 := by
    rcases hq with rfl | rfl
    · exact hL k
    · simpa [dot] using hL k
  have hbox (r : (Fin 3 → ℝ) → ℝ) (C : ℝ)
      (hr : ∀ j, |r (v j)| ≤ C ∧ |r (-v j)| ≤ C) :
      |sumRows S col r| ≤ 2 * C := by
    rw [eval_sumRows]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ S, C := sum_le_sum fun j hj => by
        rcases (hcol j hj).2.2 with h | h
        · exact h ▸ (hr j).1
        · exact h ▸ (hr j).2
      _ = _ := by simp [hcard, nsmul_eq_mul]
  have hpbox (r : (Fin 3 → ℝ) → ℝ) (C : ℝ)
      (hr : ∀ j, |r (v j)| ≤ C ∧ |r (-v j)| ≤ C) : |r p| ≤ C := by
    rcases hp with h | h
    · exact h ▸ (hr i).1
    · exact h ▸ (hr i).2
  have hqbox (r : (Fin 3 → ℝ) → ℝ) (C : ℝ)
      (hr : ∀ j, |r (v j)| ≤ C ∧ |r (-v j)| ≤ C) : |r q| ≤ C := by
    rcases hq with h | h
    · exact h ▸ (hr k).1
    · exact h ▸ (hr k).2
  have hpProfile : sumRows S col (signedProfile p) = 2 := by
    rw [eval_sumRows]
    have he : ∀ j ∈ S, signedProfile p (col j) = 1 :=
      fun j hj => by simp [signedProfile, (hcol j hj).1, hφ0]
    simp [sum_congr rfl he, hcard]
  have hqProfile : sumRows S col (signedProfile q) = 2 := by
    rw [eval_sumRows]
    have he : ∀ j ∈ S, signedProfile q (col j) = 1 :=
      fun j hj => by simp [signedProfile, (hcol j hj).2.1, hφ0]
    simp [sum_congr rfl he, hcard]
  have hcurl (x : Fin 3 → ℝ) (c : ℝ)
      (he : (∑ j ∈ S, col j) = c • (p + q)) :
      sumRows S col (fun u => dot u x) = c * (dot p x + dot q x) := by
    rw [eval_sumRows]
    calc
      _ = ∑ j ∈ S, dot x (col j) := sum_congr rfl fun j _ => dot_symm _ _
      _ = _ := by
        rw [← dot_sum_right, he, dot_smul_right, dot_add_right, dot_symm x p, dot_symm x q]
  rcases hc with hc | hc
  · refine ⟨(1 / 2 : ℝ) • sumRows S col, φ - 1, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro r C hr
      change |(1 / 2 : ℝ) * sumRows S col r| ≤ C
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith only [hbox r C hr]
    · intro x hx
      have hx' (j : I) : |dot (v j) x| ≤ 1 ∧ |dot (-v j) x| ≤ 1 := by
        refine ⟨hx j, ?_⟩
        have he : dot (-v j) x = -dot (v j) x := by simp [dot, neg_mul]
        rw [he, abs_neg]
        exact hx j
      have hpx := (le_abs_self _).trans (hpbox (fun u => dot u x) 1 hx')
      have hqx := (le_abs_self _).trans (hqbox (fun u => dot u x) 1 hx')
      change (1 / 2 : ℝ) * sumRows S col (fun u => dot u x) ≤ φ - 1
      rw [hcurl x (φ - 1) (hpos hc)]
      nlinarith only [mul_le_mul_of_nonneg_left
        (show dot p x + dot q x ≤ 2 by linarith only [hpx, hqx]) (sub_nonneg.mpr hφ1.le)]
    · change φ - 1 + (2 - φ) ≤ (1 / 2 : ℝ) * sumRows S col (signedProfile p)
      rw [hpProfile]
      linarith
    · change φ - 1 + (2 - φ) ≤ (1 / 2 : ℝ) * sumRows S col (signedProfile q)
      rw [hqProfile]
      linarith
  · let scale : ℝ := (2 * (1 + φ))⁻¹
    let F := scale • (sumRows S col - φ • (rowEval p + rowEval q))
    have hscale : 0 < scale := by dsimp [scale]; positivity
    have hscalemul : scale * (2 * (1 + φ)) = 1 := inv_mul_cancel₀ (by positivity)
    have hmargin : scale * 2 = 2 - φ := by
      apply (mul_left_cancel₀ (by positivity : (2 * (1 + φ) : ℝ) ≠ 0))
      calc
        _ = (scale * (2 * (1 + φ))) * 2 := by ring
        _ = _ := by rw [hscalemul]; nlinarith only [hφ2]
    refine ⟨F, 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro r C hr
      change |scale * (sumRows S col r - φ * (r p + r q))| ≤ C
      rw [abs_mul, abs_of_nonneg hscale.le]
      calc
        _ ≤ scale * (2 * C + φ * (2 * C)) := by
          apply mul_le_mul_of_nonneg_left _ hscale.le
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_of_nonneg hφ0.le]
          have hd := (abs_add_le (r p) (r q)).trans
            (show |r p| + |r q| ≤ 2 * C by linarith only [hpbox r C hr, hqbox r C hr])
          linarith only [hbox r C hr, mul_le_mul_of_nonneg_left hd hφ0.le]
        _ = C := by
          calc
            _ = (scale * (2 * (1 + φ))) * C := by ring
            _ = _ := by rw [hscalemul, one_mul]
    · intro x _
      change scale * (sumRows S col (fun u => dot u x) - φ * (dot p x + dot q x)) ≤ 0
      rw [hcurl x φ (hneg hc), sub_self, mul_zero]
    · change 0 + (2 - φ) ≤ scale * (sumRows S col (signedProfile p) -
        φ * (signedProfile p p + signedProfile p q))
      have hp0 : 0 < dot p p := by rw [hpL]; positivity
      have hq0 : ¬ 0 < dot p q := by rw [hc]; linarith
      simp only [hpProfile, signedProfile, hp0, hq0, ite_true, ite_false]
      linarith only [hmargin]
    · change 0 + (2 - φ) ≤ scale * (sumRows S col (signedProfile q) -
        φ * (signedProfile q p + signedProfile q q))
      have hp0 : ¬ 0 < dot q p := by rw [dot_symm q p, hc]; linarith
      have hq0 : 0 < dot q q := by rw [hqL]; positivity
      simp only [hqProfile, signedProfile, hp0, hq0, ite_true, ite_false]
      linarith only [hmargin]
    · intro h
      linarith only [hc, h, hφ0]

end Icosahedral

#print axioms icosahedral_shared_columns
#print axioms icosahedral_positive_contact_loss
#print axioms icosahedral_strip_form

end KLLChordalGap
