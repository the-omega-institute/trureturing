/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenAssignment
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assign near-parallel directions to unique signed anchor clusters. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenClusterGeometry
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenClusters
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenRounding
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenFrame

/-! # Signed assignment to the dimension-seven clusters -/

namespace KLLChordalGap

open Finset Matrix
open scoped BigOperators

private theorem dot_comm' (x y : Fin 7 → ℝ) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_neg' (x y : Fin 7 → ℝ) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

private theorem sq_le_total {I : Type*} [Fintype I] (f : I → I → ℝ) (i j : I) :
    (f i j)^2 ≤ ∑ a, ∑ b, (f a b)^2 :=
  (single_le_sum (f := fun b => (f i b)^2) (fun b _ => sq_nonneg (f i b)) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, (f a b)^2)
      (fun a _ => sum_nonneg fun b _ => sq_nonneg (f a b)) (mem_univ i))

private theorem seven_rough_operator (A : Fin 28 → Fin 7 → ℝ)
    (hU : ∀ a, dot (A a) (A a) = 1)
    (H : Matrix (Fin 28) (Fin 28) ℝ)
    (hdiag : ∀ a, H a a = 1) (hoff : ∀ a b, a ≠ b → |H a b| = 1/3)
    (hG : (∑ a, ∑ b, (dot (A a) (A b) - H a b)^2) ≤ (3/400 : ℝ)^2) :
    ∀ a b, a ≠ b → |dot (A a) (A b) - H a b| ≤ 3/400 := by
  intro a b _
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact (sq_le_total (fun a b => dot (A a) (A b) - H a b) a b).trans hG

/-- Full sets of rounded anchors determine a unique assignment and orientation
for the near-parallel directions. The assigned clusters have positive mass,
and their pairwise correlations are controlled by the quartic loss. -/
theorem exists_seven_cluster_assignment {I : Type*} [Fintype I]
    (u : I → Fin 7 → ℝ) (τ : I → ℝ) (A : Fin 28 → Fin 7 → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (hτ : ∀ i, 0 ≤ τ i)
    (hA : ∀ a, dot (A a) (A a) = 1)
    (H : Matrix (Fin 28) (Fin 28) ℝ)
    (hdiag : ∀ a, H a a = 1) (hoff : ∀ a b, a ≠ b → |H a b| = 1/3)
    (hG : (∑ a, ∑ b, (dot (A a) (A b) - H a b)^2) ≤ (3/400 : ℝ)^2)
    (hP : ∀ a, |(∑ i, τ i * loc7 |dot (A a) (u i)|) - 1/28| ≤ 115/1000000)
    (hQ : (∑ a, ∑ i, τ i * kllQ 7 |dot (A a) (u i)|) ≤ 1/2850000) :
    ∃ (j : I → Option (Fin 28)) (x : I → Fin 7 → ℝ),
      let W := fun a i => if j i = some a then τ i else 0
      let Q := fun i k => kllQ 7 |dot (u i) (u k)|
      (∀ i a, j i = some a ↔ 249/250 ≤ |dot (A a) (u i)|) ∧
      (∀ i, x i = u i ∨ x i = -u i) ∧ (∀ i, dot (x i) (x i) = 1) ∧
      (∀ a, (71/2000 : ℝ) ≤ ∑ i, W a i) ∧ (∀ a, (∑ i, W a i) ≤ 73/2000) ∧
      (∑ i ∈ univ.filter (fun i => j i = none), τ i) ≤ 1/10900 ∧
      (∀ a b i k, 0 < W a i → 0 < W b k →
        (86/100 : ℝ) * (dot (x i) (x k) - H a b)^2 ≤ Q i k) ∧
      (∀ a i k, 0 < W a i → 0 < W a k →
        (94/100 : ℝ) * (1 - dot (x i) (x k)) ≤ Q i k) := by
  classical
  dsimp only
  let t (a : Fin 28) (i : I) := |dot (A a) (u i)|
  let Q (i k : I) := kllQ 7 |dot (u i) (u k)|
  have ht (a : Fin 28) (i : I) : 0 ≤ t a i ∧ t a i ≤ 1 :=
    ⟨abs_nonneg _, dot_abs_le_one _ _ (hA a) (hu i)⟩
  have hlocal := seven_rough_operator A hA H hdiag hoff hG
  have habs (a b : Fin 28) (hab : a ≠ b) :
      abs (|dot (A a) (A b)| - 1/3) ≤ 3/400 := by
    rw [← hoff a b hab]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hlocal a b hab)
  have hf : (∑ a, ∑ b, (dot (A a) (A b)^2 -
      (if a = b then 1 else 1/9))^2) ≤ (9/1600 : ℝ)^2 := by
    have he (a b : Fin 28) :
        (dot (A a) (A b)^2 - (if a = b then 1 else 1/9))^2 ≤
          (3/4 : ℝ)^2 * (dot (A a) (A b) - H a b)^2 := by
      by_cases hab : a = b
      · subst b
        norm_num [hA, hdiag]
      · have hb := (abs_le.mp (habs a b hab)).2
        have hbound := abs_add_le (dot (A a) (A b)) (H a b)
        rw [hoff a b hab] at hbound
        have hh : |dot (A a) (A b) + H a b| ≤ 3/4 := by linarith only [hb, hbound]
        have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hh
        rw [sq_abs] at hs
        have hz : (H a b)^2 = 1/9 := by rw [← sq_abs, hoff a b hab]; norm_num
        rw [if_neg hab, ← hz, show dot (A a) (A b)^2 - (H a b)^2 =
          (dot (A a) (A b) - H a b) * (dot (A a) (A b) + H a b) by ring, mul_pow]
        nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (dot (A a) (A b) - H a b))]
    have hh := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => he a b
    simp only [← mul_sum] at hh
    nlinarith only [hh, hG]
  have hframe : (∑ a, ∑ b, (∑ i, A i a * A i b - (if a = b then 4 else 0))^2) ≤
      (27/800 : ℝ)^2 := by
    have h := seven_frame_operator_error A hA (fun a b hab =>
      (habs a b hab).trans (by norm_num)) (e := 9/1600) (by norm_num) (by norm_num) hf
    norm_num at h ⊢
    exact h
  have hco (i : I) : ∃ a, 1/2 ≤ t a i :=
    seven_rough_frame_cover A hA H hoff hG hframe (u i) (hu i)
  have hunique (i : I) (a b : Fin 28) (ha : 249/250 ≤ t a i) (hb : 249/250 ≤ t b i) :
      a = b := by
    by_contra hab
    have hh : |dot (A a) (A b)| ≤ 2/5 := by linarith only [(abs_le.mp (habs a b hab)).2]
    change 249/250 ≤ |dot (A a) (u i)| at ha
    change 249/250 ≤ |dot (A b) (u i)| at hb
    rw [dot_comm' (A a) (u i)] at ha
    rw [dot_comm' (A b) (u i)] at hb
    exact (not_lt_of_ge hb) (seven_clusters_disjoint (u i) (A a) (A b) (hu i) (hA a) (hA b) hh ha)
  let j (i : I) : Option (Fin 28) :=
    if h : ∃ a, 249/250 ≤ t a i then some h.choose else none
  have hj (i : I) (a : Fin 28) : j i = some a ↔ 249/250 ≤ t a i := by
    unfold j
    split_ifs with h
    · rw [Option.some.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun hk => hunique i _ _ h.choose_spec hk⟩
    · constructor
      · intro he
        cases he
      · intro he
        exact (h ⟨a, he⟩).elim
  have hj₀ (i : I) : j i = none ↔ ∀ a, t a i < 249/250 := by
    unfold j
    split_ifs with h
    · simp only [Option.some_ne_none, false_iff]
      exact fun he => not_lt_of_ge h.choose_spec (he h.choose)
    · simp only [true_iff]
      exact fun a => lt_of_not_ge (fun ha => h ⟨a, ha⟩)
  let x (i : I) : Fin 7 → ℝ :=
    (j i).elim (u i) (fun a => if 0 ≤ dot (u i) (A a) then u i else -u i)
  have hx (i : I) : x i = u i ∨ x i = -u i := by
    unfold x
    cases j i with
    | none => exact Or.inl rfl
    | some a =>
      change (if 0 ≤ dot (u i) (A a) then u i else -u i) = u i ∨
        (if 0 ≤ dot (u i) (A a) then u i else -u i) = -u i
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hxx (i : I) : dot (x i) (x i) = 1 := by
    rcases hx i with hh | hh
    · rw [hh, hu]
    · rw [hh]
      simpa only [dot, Pi.neg_apply, neg_mul_neg] using hu i
  have hcorr (i k : I) : |dot (x i) (x k)| = |dot (u i) (u k)| := by
    have hnr (x y : Fin 7 → ℝ) : dot x (-y) = -dot x y := by
      rw [dot_comm' x (-y), dot_neg', dot_comm' y x]
    rcases hx i with hi | hi <;> rcases hx k with hk | hk <;>
      simp only [hi, hk, dot_neg', hnr, abs_neg]
  have hxA (i : I) (a : Fin 28) (ha : j i = some a) : 249/250 ≤ dot (x i) (A a) := by
    have h := (hj i a).mp ha
    change 249/250 ≤ |dot (A a) (u i)| at h
    rw [dot_comm' (A a) (u i)] at h
    unfold x
    rw [ha]
    change 249/250 ≤ dot (if 0 ≤ dot (u i) (A a) then u i else -u i) (A a)
    split_ifs with he
    · simpa only [abs_of_nonneg he] using h
    · simpa only [abs_of_neg (lt_of_not_ge he), dot_neg'] using h
  let w (a : Fin 28) (i : I) := if j i = some a then τ i else 0
  have hw (a : Fin 28) (i : I) (hi : 0 < w a i) : j i = some a := by
    by_contra hh
    simp [w, hh] at hi
  have hQnon (a : Fin 28) : 0 ≤ ∑ i, τ i * kllQ 7 (t a i) :=
    sum_nonneg fun i _ => mul_nonneg (hτ i) (kllQ_nonneg 7 (ht a i).1 (ht a i).2)
  have hmass (a : Fin 28) : (71/2000 : ℝ) ≤ ∑ i, w a i ∧ (∑ i, w a i) ≤ 73/2000 := by
    have hrow := (single_le_sum (fun b _ => hQnon b) (mem_univ a)).trans hQ
    have h := seven_parallel_mass τ (t a) hτ (ht a) (hP a) hrow
    change _ ≤ (∑ i ∈ univ.filter (fun i => 249/250 ≤ t a i), τ i) ∧ _ at h
    rw [sum_filter] at h
    simpa only [w, hj] using h
  have hmiss : (∑ i ∈ univ.filter (fun i => j i = none), τ i) ≤ 1/10900 := by
    simp_rw [hj₀]
    exact seven_unassigned_mass τ t hτ ht hco hQ
  refine ⟨j, x, hj, hx, hxx, fun a => (hmass a).1, fun a => (hmass a).2, hmiss, ?_, ?_⟩
  · intro a b i k hi hk
    have ha := hxA i a (hw a i hi)
    have hb := hxA k b (hw b k hk)
    change _ ≤ Q i k
    have hrewrite : Q i k = kllQ 7 |dot (x i) (x k)| := by change kllQ 7 |dot (u i) (u k)| = _; rw [hcorr]
    rw [hrewrite]
    by_cases he : a = b
    · subst b
      rw [hdiag]
      exact (seven_cluster_same_bound _ _ _ (hxx i) (hxx k) (hA a) ha hb).2
    · exact seven_cluster_distinct_bound _ _ _ _ (hxx i) (hxx k) (hA a) (hA b)
        ha hb (hoff a b he) (hlocal a b he)
  · intro a i k hi hk
    have h := (seven_cluster_same_bound _ _ _ (hxx i) (hxx k) (hA a)
      (hxA i a (hw a i hi)) (hxA k a (hw a k hk))).1
    rw [hcorr] at h
    exact h

end KLLChordalGap
