/- GID: D5/S3/Analytic/MomentMinors/MultibandProbePositivity
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/MultibandProbePositivity
   mirror-E: none(waiver:multiband-probe-positivity)
   anchors: []
   utility: none
   digest: Bounded integer gaps detect finite positivity of multiband autocorrelations. -/
import D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity

/-! # Finite positivity of multiband autocorrelations -/

namespace D5.S3.Analytic.MomentMinors.MultibandProbePositivity

open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity

noncomputable section

private def capped (cap : ℤ) (m : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => capped cap m i + min cap (m (i + 1) - m i)

private theorem capped_difference (q : ℕ) (m : ℕ → ℤ)
    (hm : ∀ i, i + 1 < n → m i < m (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n) :
    let a := capped ((q : ℤ) + 1) m j - capped ((q : ℤ) + 1) m i
    let b := m j - m i
    0 ≤ a ∧ 0 ≤ b ∧ (a = b ∨ ((q : ℤ) < a ∧ (q : ℤ) < b)) := by
  dsimp only
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨ha, hb, hgap⟩ := ih (by omega)
    have hΔ : 0 ≤ m (j + 1) - m j := (sub_nonneg.mpr (hm j hj).le)
    have hmin : 0 ≤ min ((q : ℤ) + 1) (m (j + 1) - m j) := le_min (by omega) hΔ
    simp only [capped]
    refine ⟨by omega, by omega, ?_⟩
    rcases hgap with he | ⟨ha', hb'⟩
    · by_cases hle : m (j + 1) - m j ≤ (q : ℤ) + 1
      · left
        rw [min_eq_right hle]
        omega
      · right
        rw [min_eq_left (by omega)]
        exact ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private theorem exists_bounded_pattern (q : ℕ) {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℤ) (hm : StrictMono m) (a : ℤ → ℂ)
    (ha : ∀ j, (q : ℤ) < |j| → a j = 0) :
    ∃ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 ∧ StrictMono p ∧
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) ∧
      ∀ i j, a (p j - p i) = a (m j - m i) := by
  let M (j : ℕ) : ℤ := if hj : j < n then m ⟨j, hj⟩ else 0
  have hM (i : ℕ) (hi : i + 1 < n) : M i < M (i + 1) := by
    simp only [M, dite_eq_left (show i < n by omega), dite_eq_left hi]
    exact hm (show i < i + 1 by omega)
  let p (j : Fin n) := capped ((q : ℤ) + 1) M j.val
  have hstep (i : ℕ) (hi : i + 1 < n) :
      capped ((q : ℤ) + 1) M i < capped ((q : ℤ) + 1) M (i + 1) := by
    simp only [capped]
    have hMin : 0 < min ((q : ℤ) + 1) (M (i + 1) - M i) :=
      lt_min (by omega) (sub_pos.mpr (hM i hi))
    omega
  have hmono : StrictMono p := by
    intro i j hij
    have hj : i.val < j.val := hij
    have hc (k : ℕ) (hik : i.val < k) (hk : k < n) :
        capped ((q : ℤ) + 1) M i.val < capped ((q : ℤ) + 1) M k := by
      induction k, hik using Nat.le_induction with
      | base => exact hstep _ hk
      | succ k hik ih => exact (ih (by omega)).trans (hstep _ hk)
    exact hc j.val hj j.isLt
  have hcmp (i j : Fin n) (hij : i ≤ j) :
      p j - p i = m j - m i ∨
        ((q : ℤ) < p j - p i ∧ (q : ℤ) < m j - m i) := by
    have h := (capped_difference q M hM (show i.val ≤ j.val from hij) j.isLt).2.2
    simpa only [p, M, dite_eq_left i.isLt, dite_eq_left j.isLt] using h
  refine ⟨p, rfl, hmono, ?_, ?_⟩
  · intro i j hj
    change capped ((q : ℤ) + 1) M j.val - capped ((q : ℤ) + 1) M i.val ≤ _
    rw [hj, capped]
    have := min_le_left ((q : ℤ) + 1) (M (i.val + 1) - M i.val)
    omega
  · intro i j
    rcases le_total i j with h | h
    · rcases hcmp i j h with he | ⟨ha₁, ha₂⟩
      · rw [he]
      · rw [ha _ (ha₁.trans_le (le_abs_self _)), ha _ (ha₂.trans_le (le_abs_self _))]
    · rcases hcmp j i h with he | ⟨ha₁, ha₂⟩
      · congr 1
        omega
      · rw [ha _ (by linarith [neg_le_abs (p j - p i)]),
          ha _ (by linarith [neg_le_abs (m j - m i)])]

def sectionMatrix {n : ℕ} (a : ℤ → ℂ) (m : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => a (m j - m i)

private theorem bounded_pattern_controls_sections (q : ℕ) {n : ℕ} (hn : 0 < n)
    (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (h : ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    (s : Finset ℤ) (hs : s.card ≤ n) :
    (Matrix.of (fun i j : s => a ((j : ℤ) - (i : ℤ)))).PosSemidef := by
  classical
  by_cases hs0 : s.Nonempty
  · let e := s.orderIsoOfFin rfl
    let m (j : Fin n) : ℤ :=
      if h : j.val < s.card then (e ⟨j.val, h⟩ : ℤ) else s.max' hs0 + (j.val : ℤ) + 1
    have hm : StrictMono m := by
      intro i j hij
      have hNat : i.val < j.val := hij
      have hInt : (i.val : ℤ) < j.val := by exact_mod_cast hNat
      by_cases hj : j.val < s.card
      · have hi := hNat.trans hj
        rw [show m i = (e ⟨i.val, hi⟩ : ℤ) by simp [m, hi],
            show m j = (e ⟨j.val, hj⟩ : ℤ) by simp [m, hj]]
        exact e.strictMono (show i.val < j.val from hNat)
      · by_cases hi : i.val < s.card
        · rw [show m i = (e ⟨i.val, hi⟩ : ℤ) by simp [m, hi],
              show m j = s.max' hs0 + (j.val : ℤ) + 1 by simp [m, hj]]
          have hle := s.le_max' (e ⟨i.val, hi⟩) (e ⟨i.val, hi⟩).property
          omega
        · simp only [m, dite_eq_right hi, dite_eq_right hj]
          omega
    obtain ⟨p, hp0, hpmono, hgap, heq⟩ := exists_bounded_pattern q hn m hm a ha
    have hmatrix : sectionMatrix a p = sectionMatrix a m := by
      ext i j
      exact heq i j
    have hpsd := h p hp0 hpmono hgap
    rw [hmatrix] at hpsd
    let into (i : s) : Fin n := ⟨(e.symm i).val, (e.symm i).isLt.trans_le hs⟩
    have hinto (i : s) : m (into i) = i := by
      unfold m into
      rw [dite_eq_left (e.symm i).isLt]
      exact congrArg Subtype.val (e.apply_symm_apply i)
    have hsMatrix : (sectionMatrix a m).submatrix into into =
        Matrix.of (fun i j : s => a ((j : ℤ) - (i : ℤ))) := by
      ext i j
      simpa [sectionMatrix] using congrArg a (congrArg₂ (· - ·) (hinto j) (hinto i))
    rw [← hsMatrix]
    exact hpsd.submatrix into
  · let _ : IsEmpty s := ⟨fun i => hs0 ⟨i, i.property⟩⟩
    have hz : Matrix.of (fun i j : s => a ((j : ℤ) - (i : ℤ))) = 0 := by
      ext i
      exact isEmptyElim i
    rw [hz]
    exact Matrix.PosSemidef.zero

private theorem gap_sum_reindex (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (s : Finset ℤ) (z : ℤ → ℂ) (hz : ∀ j ∉ s, z j = 0) (m : ℤ) :
    (∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * z (m - l)) =
      ∑ k ∈ s, a (m - k) * z k := by
  classical
  let Q := Finset.Icc (-(q : ℤ)) q
  let T := s.image fun k => m - k
  change (∑ l ∈ Q, a l * z (m - l)) = _
  have hQ (l : ℤ) (hl : l ∉ Q) : a l = 0 := by
    apply ha
    apply lt_of_not_ge
    intro h
    exact hl (Finset.mem_Icc.mpr (abs_le.mp h))
  have hT (l : ℤ) (hl : l ∉ T) : z (m - l) = 0 := by
    apply hz
    intro hk
    exact hl (Finset.mem_image.mpr ⟨m - l, hk, by omega⟩)
  calc
    _ = ∑ l ∈ Q ∪ T, a l * z (m - l) := by
      exact Finset.sum_subset Finset.subset_union_left fun l _ hl => by rw [hQ l hl, zero_mul]
    _ = ∑ l ∈ T, a l * z (m - l) := by
      symm
      exact Finset.sum_subset Finset.subset_union_right fun l _ hl => by rw [hT l hl, mul_zero]
    _ = _ := by
      unfold T
      have hinj : Function.Injective (fun k : ℤ => m - k) := by
        intro i j h
        dsimp at h
        omega
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro k _
      rw [show m - (m - k) = k by omega]

private theorem fiber_pair_nonnegative (q : ℕ) {n : ℕ} (hn : 0 < n) (a : ℤ → ℂ)
    (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (h : ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    (s : Finset ℤ) (hs : s.card ≤ n) (z : ℤ → ℂ) (hz : ∀ j ∉ s, z j = 0) :
    0 ≤ (∑ m ∈ s, (conj (z m)) *
      ∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * z (m - l)).re := by
  classical
  simp_rw [gap_sum_reindex q a ha s z hz]
  let v : s → ℂ := fun m => z m
  have H := (bounded_pattern_controls_sections q hn a ha h s hs).transpose
  have hQ := H.dotProduct_mulVec_nonneg v
  have hrepr : (star v ⬝ᵥ ((Matrix.of (fun i j : s => a ((j : ℤ) - (i : ℤ))))ᵀ *ᵥ v)) =
      ∑ m ∈ s, conj (z m) * ∑ k ∈ s, a (m - k) * z k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      Pi.star_apply, Complex.star_def, v]
    simp_rw [← Finset.sum_attach s]
    rfl
  rw [hrepr] at hQ
  exact (Complex.nonneg_iff.mp hQ).1

/-- Sum of translates of the normalized autocorrelation with the specified band coefficients. -/
def kernel (u : ℝ → ℂ) (L : ℝ) (q : ℕ) (a : ℤ → ℂ) (s : ℝ) : ℂ :=
  (∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * correlation u (s - (l : ℝ) * L)) /
    (normalization u : ℂ)

/-- Matrix of multiband autocorrelation readings at the probe differences. -/
def gram {n : ℕ} (u : ℝ → ℂ) (L : ℝ) (q : ℕ) (a : ℤ → ℂ) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => kernel u L q a (t j - t i)

private theorem periodic_nonnegative {n : ℕ} (hn : 0 < n) (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (h : ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (u : ℝ → ℂ) (hu : MemLp u 2 volume) (hsupp : ∀ y ∉ Set.Icc b (b + w), u y = 0)
    (t : Fin n → ℝ) (c : Fin n → ℂ) :
    0 ≤ ∫ x : ℝ, ((conj (probeSum u t c x)) *
      ∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * probeSum u t c (x - (l : ℝ) * L)).re := by
  classical
  let F := probeSum u t c
  let Q := Finset.Icc (-(q : ℤ)) q
  let g : ℝ → ℝ := fun x => (conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)).re
  have hLp : MemLp F 2 volume := memLp_probeSum hu t c
  have hInt (l : ℤ) : Integrable (fun x : ℝ => a l * (conj (F x) * F (x - (l : ℝ) * L))) := by
    have hh := (integrable_probe_pair hLp (memLp_translate hLp (-(l : ℝ) * L))).const_mul (a l)
    simpa only [sub_eq_add_neg, neg_mul] using hh
  have hg : Integrable g := by
    have hh := (integrable_finsetSum Q (fun l _ => hInt l)).re
    convert hh using 1
    ext x
    simp only [g, Finset.mul_sum, RCLike.re_to_complex]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  obtain ⟨R, _, hF⟩ := probeSum_bounded_support u hsupp t c
  obtain ⟨M, hM⟩ := exists_nat_gt ((R + L) / L)
  have hML : R + L < (M : ℝ) * L := (div_lt_iff₀ hL).mp hM
  let J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hFJ (j : ℤ) (hj : j ∉ J) (x : ℝ) (hx : x ∈ Set.Ioc 0 L) :
      F (x + (j : ℝ) * L) = 0 := by
    have hdist : (M : ℝ) ≤ |(j : ℝ)| := by
      simp only [J, Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hj | hj
      · have h : (j : ℝ) < -(M : ℝ) := by exact_mod_cast hj
        linarith [neg_le_abs (j : ℝ)]
      · have h : (M : ℝ) < (j : ℝ) := by exact_mod_cast hj
        linarith [le_abs_self (j : ℝ)]
    apply hF
    have htriangle := abs_sub (x + (j : ℝ) * L) x
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hL, abs_of_pos hx.1] at htriangle
    linarith [mul_le_mul_of_nonneg_right hdist hL.le, hx.2]
  change 0 ≤ ∫ x, g x
  rw [integral_eq_finite_period_sum L hL J g hg
    (fun j hj x hx => by simp [g, hFJ j hj x hx])]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  let z : ℤ → ℂ := fun j => F (x + (j : ℝ) * L)
  obtain ⟨s, hs, hsz⟩ := shift_sum_finite_fiber_support hL hw u hsupp t c x
  have hsz' (j : ℤ) (hj : j ∉ s) : z j = 0 := by
    simpa only [z, F, probeSum, add_right_comm x] using hsz j hj
  let S := s.filter fun j => z j ≠ 0
  have hsubset : S ⊆ J := by
    intro j hj
    by_contra hj'
    exact (Finset.mem_filter.mp hj).2 (hFJ j hj' x hx)
  have hzS (j : ℤ) (hj : j ∉ S) : z j = 0 := by
    by_contra hnz
    exact hj (Finset.mem_filter.mpr ⟨by
      by_contra hnmem
      exact hnz (hsz' j hnmem), hnz⟩)
  have hScard : S.card ≤ n := (Finset.card_filter_le _ _).trans hs
  have hlocal := fiber_pair_nonnegative q hn a ha h S hScard z hzS
  have hgS (j : ℤ) (hj : j ∉ S) : g (x + (j : ℝ) * L) = 0 := by
    have hz : F (x + (j : ℝ) * L) = 0 := hzS j hj
    simp [g, hz]
  rw [← Finset.sum_subset hsubset (fun j _ hj => hgS j hj)]
  convert hlocal using 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hshift (l : ℤ) : x + (m : ℝ) * L - (l : ℝ) * L = x + ((m - l : ℤ) : ℝ) * L := by
    push_cast
    ring
  simp only [g, z, Q, hshift]

private theorem kernel_neg (u : ℝ → ℂ) (L : ℝ) (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j, a (-j) = conj (a j)) (s : ℝ) :
    kernel u L q a (-s) = conj (kernel u L q a s) := by
  let Q := Finset.Icc (-(q : ℤ)) q
  have hflip (j : ℤ) (hj : j ∈ Q) : -j ∈ Q := by
    simp only [Q, Finset.mem_Icc] at hj ⊢
    omega
  have hrev (f : ℤ → ℂ) : ∑ j ∈ Q, f (-j) = ∑ j ∈ Q, f j := by
    refine Finset.sum_bij (fun j _ => -j) hflip (fun j _ k _ h => by omega) ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨-j, hflip j hj, neg_neg j⟩
  unfold kernel
  rw [map_div₀, Complex.conj_ofReal, map_sum]
  congr 1
  calc
    (∑ j ∈ Q, a j * correlation u (-s - (j : ℝ) * L)) =
        ∑ j ∈ Q, a (-j) * correlation u (-s - ((-j : ℤ) : ℝ) * L) :=
      (hrev (fun j => a j * correlation u (-s - (j : ℝ) * L))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, ← correlation_neg, ha, Int.cast_neg]
      congr 2
      ring

private theorem gram_hermitian {n : ℕ} (u : ℝ → ℂ) (L : ℝ) (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j, a (-j) = conj (a j)) (t : Fin n → ℝ) :
    (gram u L q a t).IsHermitian := by
  ext i j
  change conj (kernel u L q a (t i - t j)) = kernel u L q a (t j - t i)
  rw [← kernel_neg u L q a ha, neg_sub]

private theorem gram_quadratic_form {n : ℕ} {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (L : ℝ) (q : ℕ) (a : ℤ → ℂ) (t : Fin n → ℝ) (c : Fin n → ℂ) :
    readout (gram u L q a t) c =
      (∫ x : ℝ, conj (probeSum u t c x) *
        ∑ l ∈ Finset.Icc (-(q : ℤ)) q, a l * probeSum u t c (x - (l : ℝ) * L)) /
        (normalization u : ℂ) := by
  let F := probeSum u t c
  let Q := Finset.Icc (-(q : ℤ)) q
  have hLp : MemLp F 2 volume := memLp_probeSum hu t c
  have hInt (l : ℤ) : Integrable (fun x : ℝ => a l * (conj (F x) * F (x - (l : ℝ) * L))) := by
    have hh := (integrable_probe_pair hLp (memLp_translate hLp (-(l : ℝ) * L))).const_mul (a l)
    simpa only [sub_eq_add_neg, neg_mul] using hh
  have hIntEq :
      (∫ x : ℝ, conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)) =
        ∑ l ∈ Q, a l * correlation F (-(l : ℝ) * L) := by
    have heq (x : ℝ) : conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L) =
        ∑ l ∈ Q, a l * (conj (F x) * F (x - (l : ℝ) * L)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp_rw [heq]
    rw [integral_finsetSum _ (fun l _ => hInt l)]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_const_mul]
    simp only [correlation, sub_eq_add_neg, neg_mul]
  change _ = (∫ x : ℝ, conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)) / _
  rw [hIntEq]
  have hF (l : ℤ) :
      correlation F (-(l : ℝ) * L) =
        ∑ i, ∑ j, (conj (c i) * c j) * correlation u (t j - t i - (l : ℝ) * L) := by
    simpa only [correlation, F, sub_eq_add_neg, neg_mul] using
      probeSum_shift_correlation hu t c (-(l : ℝ) * L)
  simp only [readout, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, gram,
    Matrix.of_apply, kernel, hF]
  change (∑ i, conj (c i) * ∑ j,
    ((∑ l ∈ Q, a l * correlation u (t j - t i - (l : ℝ) * L)) /
      (normalization u : ℂ)) * c j) = _
  simp_rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm (s := Q) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := Q) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem gram_integer_lag {u : ℝ → ℂ} (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0) {n : ℕ}
    (m : Fin n → ℤ) : gram u L q a (fun i => (m i : ℝ) * L) = sectionMatrix a m := by
  ext i j
  let d := m j - m i
  change kernel u L q a ((m j : ℝ) * L - (m i : ℝ) * L) = a d
  have hN : (normalization u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.ne'
  have hlag (l : ℤ) : (m j : ℝ) * L - (m i : ℝ) * L - (l : ℝ) * L =
      ((d - l : ℤ) : ℝ) * L := by
    dsimp [d]
    push_cast
    ring
  unfold kernel
  simp_rw [hlag]
  rw [Finset.sum_eq_single d]
  · simp [correlation_zero, hN]
  · intro l _ hl
    have hint : (1 : ℤ) ≤ |d - l| := Int.one_le_abs (sub_ne_zero.mpr hl.symm)
    have hreal : (1 : ℝ) ≤ |((d - l : ℤ) : ℝ)| := by exact_mod_cast hint
    have hwidth : w < |((d - l : ℤ) : ℝ) * L| := by
      rw [abs_mul, abs_of_pos hL]
      linarith [mul_le_mul_of_nonneg_right hreal hL.le]
    rw [correlation_eq_zero_of_width hsupp hwidth, mul_zero]
  · intro hd
    have hd' : (q : ℤ) < |d| := by
      by_contra! h
      exact hd (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ha d hd', zero_mul]

private theorem gram_posSemidef_of_pointwise_support {n : ℕ} (hn : 0 < n)
    {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ x ∉ Set.Icc b (b + w), u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (hconj : ∀ j, a (-j) = conj (a j))
    (h : ∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
      (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
      (sectionMatrix a p).PosSemidef)
    (t : Fin n → ℝ) : (gram u L q a t).PosSemidef := by
  let Q := Finset.Icc (-(q : ℤ)) q
  have hH := gram_hermitian u L q a hconj t
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun c => ?_
  change 0 ≤ readout (gram u L q a t) c
  refine Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self c).symm⟩
  rw [gram_quadratic_form hu, Complex.div_ofReal_re]
  apply div_nonneg _ hU.le
  let F := probeSum u t c
  have hFp := memLp_probeSum hu t c
  have hInt (l : ℤ) : Integrable (fun x : ℝ => a l * (conj (F x) * F (x - (l : ℝ) * L))) := by
    have hh := (integrable_probe_pair hFp (memLp_translate hFp (-(l : ℝ) * L))).const_mul (a l)
    simpa only [sub_eq_add_neg, neg_mul] using hh
  have hFn : Integrable (fun x : ℝ => conj (F x) * ∑ l ∈ Q, a l * F (x - (l : ℝ) * L)) := by
    simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (conj (F _)), mul_assoc]
    exact integrable_finsetSum Q fun l _ => hInt l
  have hRe := integral_re hFn
  simp only [RCLike.re_to_complex] at hRe
  rw [← hRe]
  exact periodic_nonnegative hn q a ha h hL hw u hu hsupp t c

/-- Finite positivity for all real probes is equivalent to positivity on the bounded integer
patterns. A band of radius `q` requires only gaps from `1` through `q+1`. -/
theorem all_probes_posSemidef_iff_bounded_patterns {n : ℕ} (hn : 0 < n)
    {u : ℝ → ℂ} (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (q : ℕ) (a : ℤ → ℂ) (ha : ∀ j, (q : ℤ) < |j| → a j = 0)
    (hconj : ∀ j, a (-j) = conj (a j)) :
    (∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) ↔
      (∀ p : Fin n → ℤ, p ⟨0, hn⟩ = 0 → StrictMono p →
        (∀ i j : Fin n, j.val = i.val + 1 → p j - p i ≤ (q : ℤ) + 1) →
        (sectionMatrix a p).PosSemidef) := by
  constructor
  · intro h p _ _ _
    rw [← gram_integer_lag hU hL hw hsupp q a ha p]
    exact h _
  · intro h t
    classical
    let v := (Set.Icc b (b + w)).indicator u
    have hAE : u =ᵐ[volume] v := by
      filter_upwards [hsupp] with x hx
      by_cases hmem : x ∈ Set.Icc b (b + w)
      · simp [v, hmem]
      · simp [v, hmem, hx hmem]
    have hv : MemLp v 2 volume := hu.indicator measurableSet_Icc.nullMeasurableSet
    have hv0 (x : ℝ) (hx : x ∉ Set.Icc b (b + w)) : v x = 0 := by simp [v, hx]
    have hnorm : normalization u = normalization v := by
      have hc := correlation_ae_eq hAE 0
      rw [correlation_zero, correlation_zero] at hc
      exact Complex.ofReal_injective hc
    have heq : gram u L q a t = gram v L q a t := by
      unfold gram kernel
      simp only [correlation_ae_eq hAE, hnorm]
    rw [heq]
    exact gram_posSemidef_of_pointwise_support hn hv (hnorm ▸ hU) hL hw hv0 q a ha hconj h t

end

end D5.S3.Analytic.MomentMinors.MultibandProbePositivity
