/- GID: D5/S3/Geometry/Orthogonality/CyclicSixAxisMargin
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/CyclicSixAxisMargin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp real cyclic six-axis margin, minimizers, optimum and strict cap cover. -/

import D5.S3.Geometry.Orthogonality.RationalSixAxisCover
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
The real-parameter result for the cyclic family in Chapter 9 of Quantum Geometry
is developed in issue #41013. The classical antipodal icosahedral optimum is
discussed by Fowler, Tarnai and Gáspár (DOI 10.1098/rspa.2002.0990).
The parameter and direction classifications here concern the specified cyclic
family. Utility is none because the proof uses real inequalities on the whole sphere.
-/

noncomputable section

namespace D5.S3.Geometry.Orthogonality.CyclicSixAxisMargin

open RationalSixAxisCover (Space UnitSphere)

/-- The six unnormalized axes in the book's cyclic orientation. -/
def axis (r : ℝ) : Fin 6 → Space :=
  ![WithLp.toLp 2 ![1, r, 0], WithLp.toLp 2 ![1, -r, 0],
    WithLp.toLp 2 ![0, 1, r], WithLp.toLp 2 ![0, 1, -r],
    WithLp.toLp 2 ![r, 0, 1], WithLp.toLp 2 ![-r, 0, 1]]

private def linearMax (r a b c : ℝ) : ℝ :=
  max (a + r * b) (max (b + r * c) (c + r * a))

/-- The maximum squared projection onto the unit axes, in absolute coordinates. -/
def score (r : ℝ) (x : Space) : ℝ :=
  linearMax r |x 0| |x 1| |x 2| ^ 2 / (1 + r ^ 2)

private def quad (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2
private def planeNormSq (r : ℝ) : ℝ := r ^ 2 + (r - 1) ^ 2
private def diagonalMargin (r : ℝ) : ℝ := (1 + r) ^ 2 / (3 * (1 + r ^ 2))
private def planeMargin (r : ℝ) : ℝ := r ^ 4 / ((1 + r ^ 2) * planeNormSq r)

/-- The exact minimum of the score for each parameter at least one. -/
def margin (r : ℝ) : ℝ := min (diagonalMargin r) (planeMargin r)

private def cyclicTriple (p q a b c : ℝ) : Prop :=
  (a = p ∧ b = q ∧ c = 0) ∨ (b = p ∧ c = q ∧ a = 0) ∨ (c = p ∧ a = q ∧ b = 0)

/-- On the unit sphere, the eight independently signed diagonal directions. -/
def Diagonal (x : Space) : Prop := |x 0| = |x 1| ∧ |x 1| = |x 2|

/-- The independently signed cyclic rotations of the normalized plane direction. -/
def Plane (r : ℝ) (x : Space) : Prop :=
  cyclicTriple (r / Real.sqrt (planeNormSq r)) ((r - 1) / Real.sqrt (planeNormSq r))
    |x 0| |x 1| |x 2|

private theorem cyclicTriple_rotate (p q a b c : ℝ) :
    cyclicTriple p q b c a ↔ cyclicTriple p q a b c := by
  simp only [cyclicTriple, or_left_comm, or_comm]

private theorem linearMax_rotate (r a b c : ℝ) :
    linearMax r b c a = linearMax r a b c := by
  simp only [linearMax, max_left_comm, max_comm]

private theorem quad_rotate (a b c : ℝ) : quad b c a = quad a b c := by
  unfold quad
  ring

private theorem inner_axis (r : ℝ) (x : Space) (i : Fin 6) :
    inner ℝ x (axis r i) =
      ![x 0 + r * x 1, x 0 - r * x 1, x 1 + r * x 2,
        x 1 - r * x 2, x 2 + r * x 0, x 2 - r * x 0] i := by
  fin_cases i <;> simp [axis, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply] <;> ring

private theorem axis_norm_sq (r : ℝ) (i : Fin 6) : ‖axis r i‖ ^ 2 = 1 + r ^ 2 := by
  fin_cases i <;> norm_num [axis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;> ring

private theorem signed_pair (r s t : ℝ) (hr : 0 ≤ r) :
    max ((s + r * t) ^ 2) ((s - r * t) ^ 2) = (|s| + r * |t|) ^ 2 := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht, max_eq_left]
    nlinarith [mul_nonneg hs (mul_nonneg hr ht)]
  · rw [abs_of_nonneg hs, abs_of_nonpos ht, max_eq_right]
    · ring
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (mul_nonpos_of_nonneg_of_nonpos hr ht)]
  · rw [abs_of_nonpos hs, abs_of_nonneg ht, max_eq_right]
    · ring
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (mul_nonneg hr ht)]
  · rw [abs_of_nonpos hs, abs_of_nonpos ht, max_eq_left]
    · ring
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hs (mul_nonpos_of_nonneg_of_nonpos hr ht)]

private theorem max_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 2) (b ^ 2) = (max a b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 2)]

/-- The coordinate score is the greatest of the six squared normalized projections. -/
theorem score_isGreatest (r : ℝ) (hr : 0 ≤ r) (x : Space) :
    IsGreatest (Set.range (fun i : Fin 6 =>
      (inner ℝ x (‖axis r i‖⁻¹ • axis r i)) ^ 2)) (score r x) := by
  let p := fun i : Fin 6 => (inner ℝ x (axis r i)) ^ 2 / (1 + r ^ 2)
  have hp (i : Fin 6) : (inner ℝ x (‖axis r i‖⁻¹ • axis r i)) ^ 2 = p i := by
    rw [real_inner_smul_right, mul_pow, inv_pow, axis_norm_sq]
    exact (div_eq_inv_mul _ _).symm
  have he : score r x = max (max (p 0) (p 1)) (max (max (p 2) (p 3)) (max (p 4) (p 5))) := by
    have hden : 0 < 1 + r ^ 2 := by positivity
    have h0' : inner ℝ x (axis r 0) = x 0 + r * x 1 := inner_axis r x 0
    have h1' : inner ℝ x (axis r 1) = x 0 - r * x 1 := inner_axis r x 1
    have h2' : inner ℝ x (axis r 2) = x 1 + r * x 2 := inner_axis r x 2
    have h3' : inner ℝ x (axis r 3) = x 1 - r * x 2 := inner_axis r x 3
    have h4' : inner ℝ x (axis r 4) = x 2 + r * x 0 := inner_axis r x 4
    have h5' : inner ℝ x (axis r 5) = x 2 - r * x 0 := inner_axis r x 5
    have h0 : 0 ≤ |x 0| + r * |x 1| := by positivity
    have h1 : 0 ≤ |x 1| + r * |x 2| := by positivity
    have h2 : 0 ≤ |x 2| + r * |x 0| := by positivity
    simp only [p, h0', h1', h2', h3', h4', h5', max_div_div_right hden.le,
      signed_pair r _ _ hr]
    rw [max_sq _ _ h1 h2, max_sq _ _ h0 (le_trans h1 (le_max_left _ _))]
    rfl
  rw [he]
  constructor
  · obtain ⟨i, hi⟩ : ∃ i : Fin 6,
        max (max (p 0) (p 1)) (max (max (p 2) (p 3)) (max (p 4) (p 5))) = p i := by
      repeat' first | rw [max_def] | split
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
    exact ⟨i, (hp i).trans hi.symm⟩
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hp]
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private def d (r : ℝ) : ℝ := 1 / (1 + r)
private def u (r : ℝ) : ℝ := 1 / r
private def v (r : ℝ) : ℝ := (1 - u r) / r
private def D (r : ℝ) : ℝ := 3 * (d r) ^ 2
private def P (r : ℝ) : ℝ := (u r) ^ 2 + (v r) ^ 2
private def K (r : ℝ) : ℝ := max (D r) (P r)

/-- The exact boundary estimate in the plane c = 0. -/
private theorem boundary (r a b : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + r * b ≤ 1) (hra : r * a ≤ 1) :
    quad a b 0 ≤ P r ∧ (quad a b 0 = P r → cyclicTriple (u r) (v r) a b 0) := by
  have hr0 : 0 < r := by linarith
  have hau : a ≤ u r := (le_div_iff₀ hr0).2 (by linarith)
  let z := (1 - a) / r
  have hbz : b ≤ z := (le_div_iff₀ hr0).2 (by linarith)
  have hz : 0 ≤ z := hb.trans hbz
  have hid : P r - (a ^ 2 + z ^ 2) =
      (u r - a) * ((1 + 1 / r ^ 2) * a + (r - 1) ^ 2 / r ^ 3) := by
    dsimp [P, u, v, z]
    field_simp
    ring
  have hfactor : 0 ≤ (1 + 1 / r ^ 2) * a + (r - 1) ^ 2 / r ^ 3 := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr hau) hfactor
  have hbsq := pow_le_pow_left₀ hb hbz 2
  constructor
  · unfold quad
    nlinarith only [hid, hprod, hbsq]
  · intro h
    have hb' : b = z := by
      by_contra! hne
      have := pow_lt_pow_left₀ (lt_of_le_of_ne hbz hne) hb (by decide : 2 ≠ 0)
      unfold quad at h
      nlinarith only [h, hid, hprod, this]
    have hzero : (u r - a) * ((1 + 1 / r ^ 2) * a + (r - 1) ^ 2 / r ^ 3) = 0 := by
      rw [hb'] at h
      unfold quad at h
      nlinarith only [h, hid]
    rcases mul_eq_zero.mp hzero with h | h
    · have h' : a = u r := by linarith
      exact Or.inl ⟨h', by rw [hb']; dsimp [z, v]; rw [h'], rfl⟩
    · have hp : 0 < 1 + 1 / r ^ 2 := by positivity
      have hq : 0 ≤ (r - 1) ^ 2 / r ^ 3 := by positivity
      have hpa := mul_nonneg hp.le ha
      have ha0 : a = 0 := by
        by_contra! hne
        have := mul_pos hp (lt_of_le_of_ne ha (Ne.symm hne))
        linarith
      have hr1 : r = 1 := by
        by_contra! hne
        have hh : 0 < (r - 1) ^ 2 / r ^ 3 :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
        linarith
      exact Or.inr (Or.inl ⟨by simp [hb', z, ha0, u], by norm_num [hr1, v, u], ha0⟩)

private def active (r a b c : ℝ) : Prop :=
  (quad a b c = D r ∧ a = b ∧ b = c) ∨
  (quad a b c = P r ∧ cyclicTriple (u r) (v r) a b c)

private theorem active_rotate (r a b c : ℝ) : active r b c a ↔ active r a b c := by
  simp only [active, quad_rotate, cyclicTriple_rotate]
  constructor <;> rintro (⟨h, h₁, h₂⟩ | h)
  · exact Or.inl ⟨h, h₂.symm.trans h₁.symm, h₁⟩
  · exact Or.inr h
  · exact Or.inl ⟨h, h₂, (h₁.trans h₂).symm⟩
  · exact Or.inr h

/-- Cut off the least coordinate and apply the strict squared norm identity. -/
private theorem body_least (r a b c : ℝ) (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hab : a + r * b ≤ 1) (hcz : c + r * a ≤ 1) :
    quad a b c ≤ K r ∧ (quad a b c = K r → active r a b c) := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < d r := by unfold d; positivity
  have hcd : c ≤ d r := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + r)).2
    nlinarith only [hab, hca, mul_le_mul_of_nonneg_left hcb hr0.le]
  rcases eq_or_lt_of_le hcd with he | he
  · have hh : (1 + r) * c = 1 := by rw [he]; unfold d; field_simp
    have ha : a = c := by
      nlinarith only [hab, hh, hca, mul_le_mul_of_nonneg_left hcb hr0.le]
    have hb : b = c := by
      have : r * (b - c) = 0 := by
        nlinarith only [hab, hh, hca, mul_nonneg hr0.le (sub_nonneg.mpr hcb)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr0.ne')
    have hQ : quad a b c = D r := by rw [ha, hb, he]; unfold quad D; ring
    exact ⟨hQ.le.trans (le_max_left _ _), fun _ => Or.inl ⟨hQ, ha.trans hb.symm, hb⟩⟩
  · let t := 1 - (1 + r) * c
    have ht : 0 < t := by
      have hh := (lt_div_iff₀ (by linarith : 0 < 1 + r)).mp he
      dsimp [t]
      linarith
    let A := (a - c) / t
    let B := (b - c) / t
    have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr hca) ht.le
    have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hcb) ht.le
    have hAt : A * t = a - c := div_mul_cancel₀ _ ht.ne'
    have hBt : B * t = b - c := div_mul_cancel₀ _ ht.ne'
    have hAB : A + r * B ≤ 1 := by
      apply le_of_mul_le_mul_right _ ht
      calc
        (A + r * B) * t = (a - c) + r * (b - c) := by rw [add_mul, mul_assoc, hAt, hBt]
        _ ≤ 1 * t := by dsimp [t]; nlinarith only [hab]
    have hrA : r * A ≤ 1 := by
      apply le_of_mul_le_mul_right _ ht
      calc
        (r * A) * t = r * (a - c) := by rw [mul_assoc, hAt]
        _ ≤ 1 * t := by dsimp [t]; nlinarith only [hcz]
    obtain ⟨hQ, hEq⟩ := boundary r A B hr hA hB hAB hrA
    rcases hc.eq_or_lt with hz | hc'
    · have ht1 : t = 1 := by simp [t, ← hz]
      have ha' : A = a := by simpa only [ht1, mul_one, ← hz, sub_zero] using hAt
      have hb' : B = b := by simpa only [ht1, mul_one, ← hz, sub_zero] using hBt
      rw [ha', hb', hz] at hQ hEq
      refine ⟨hQ.trans (le_max_right _ _), fun heq => ?_⟩
      have h := le_antisymm hQ (heq.symm ▸ le_max_right (D r) (P r))
      exact Or.inr ⟨h, hEq h⟩
    · let s := (1 + r) * c
      have hs : 0 < s := by dsimp [s]; positivity
      have hst : s + t = 1 := by dsimp [s, t]; ring
      have hsd : s * d r = c := by
        dsimp [s, d]
        field_simp
      have hvar : s * D r + t * quad A B 0 - quad a b c =
          (s * t) * ((d r - A) ^ 2 + (d r - B) ^ 2 + (d r) ^ 2) := by
        have ha' : a = s * d r + t * A := by rw [hsd, mul_comm t A, hAt]; ring
        have hb' : b = s * d r + t * B := by rw [hsd, mul_comm t B, hBt]; ring
        have hc'': c = s * d r := hsd.symm
        have hcoords : quad a b c = quad (s * d r + t * A) (s * d r + t * B) (s * d r) :=
          congr (congr (congrArg quad ha') hb') hc''
        rw [hcoords]
        unfold quad D
        linear_combination (-(s * (d r) ^ 2 * 3 + t * (A ^ 2 + B ^ 2))) * hst
      have hstrict : 0 < (s * t) * ((d r - A) ^ 2 + (d r - B) ^ 2 + (d r) ^ 2) := by positivity
      have hleft : s * D r ≤ s * K r := mul_le_mul_of_nonneg_left (le_max_left (D r) (P r)) hs.le
      have hright : t * quad A B 0 ≤ t * K r :=
        mul_le_mul_of_nonneg_left (hQ.trans (le_max_right (D r) (P r))) ht.le
      have hmix : s * K r + t * K r = K r := by rw [← add_mul, hst, one_mul]
      have hlt : quad a b c < K r := by linarith only [hvar, hstrict, hleft, hright, hmix]
      exact ⟨hlt.le, fun heq => False.elim (hlt.ne heq)⟩

private theorem body (r a b c : ℝ) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : linearMax r a b c ≤ 1) :
    quad a b c ≤ K r ∧ (quad a b c = K r → active r a b c) := by
  simp only [linearMax, max_le_iff] at h
  by_cases hca : c ≤ a
  · by_cases hcb : c ≤ b
    · exact body_least r a b c hr hc hca hcb h.1 h.2.2
    · simpa only [quad_rotate, active_rotate] using
        body_least r c a b hr hb (le_of_not_ge hcb) ((le_of_not_ge hcb).trans hca)
          h.2.2 h.2.1
  · by_cases hab : a ≤ b
    · simpa only [quad_rotate, active_rotate] using
        body_least r b c a hr ha hab (le_of_not_ge hca) h.2.1 h.1
    · simpa only [quad_rotate, active_rotate] using
        body_least r c a b hr hb ((le_of_not_ge hab).trans (le_of_not_ge hca))
          (le_of_not_ge hab) h.2.2 h.2.1


private theorem planeNormSq_pos (r : ℝ) (hr : 0 < r) : 0 < planeNormSq r := by
  unfold planeNormSq
  positivity

private theorem diagonalMargin_recip (r : ℝ) (hr : 0 < r) :
    diagonalMargin r = 1 / ((1 + r ^ 2) * D r) := by
  unfold diagonalMargin D d
  field_simp

private theorem planeMargin_recip (r : ℝ) (hr : 0 < r) :
    planeMargin r = 1 / ((1 + r ^ 2) * P r) := by
  simp only [planeMargin, P, v, u, planeNormSq]
  field_simp

private theorem margin_recip (r : ℝ) (hr : 0 < r) :
    margin r = 1 / ((1 + r ^ 2) * K r) := by
  rw [margin, diagonalMargin_recip r hr, planeMargin_recip r hr]
  have hD : 0 < D r := by unfold D d; positivity
  have hP : 0 < P r := by unfold P u; positivity
  have hm : 0 < 1 + r ^ 2 := by positivity
  rcases le_total (D r) (P r) with h | h
  · have hh := one_div_le_one_div_of_le (mul_pos hm hD)
        (mul_le_mul_of_nonneg_left h hm.le)
    rw [min_eq_right hh, K, max_eq_right h]
  · have hh := one_div_le_one_div_of_le (mul_pos hm hP)
        (mul_le_mul_of_nonneg_left h hm.le)
    rw [min_eq_left hh, K, max_eq_left h]

private theorem branches (r : ℝ) (hr : 1 ≤ r) :
    (planeMargin r ≤ diagonalMargin r ↔ r ≤ Real.goldenRatio) ∧
    (diagonalMargin r ≤ planeMargin r ↔ Real.goldenRatio ≤ r) := by
  let f := Real.goldenRatio
  have hf : 1 < f := Real.one_lt_goldenRatio
  have hr0 : 0 < r := by linarith
  have hn := planeNormSq_pos r hr0
  have hp : 0 < (r + f - 1) * (r ^ 2 - r + 1) :=
    mul_pos (by linarith) (by nlinarith [sq_nonneg (r - 1)])
  have hid : 3 * r ^ 4 - (1 + r) ^ 2 * planeNormSq r =
      (r - f) * ((r + f - 1) * (r ^ 2 - r + 1)) := by
    unfold planeNormSq
    have hf2 : f ^ 2 = f + 1 := Real.goldenRatio_sq
    linear_combination (r ^ 2 - r + 1) * hf2
  have hden : 0 < 1 + r ^ 2 := by positivity
  have horder : (r - f) * ((r + f - 1) * (r ^ 2 - r + 1)) ≤ 0 ↔ r ≤ f := by
    constructor
    · intro h
      by_contra! hlt
      exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hlt) hp)
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
  have horder' : 0 ≤ (r - f) * ((r + f - 1) * (r ^ 2 - r + 1)) ↔ f ≤ r := by
    rw [mul_nonneg_iff_of_pos_right hp, sub_nonneg]
  unfold planeMargin diagonalMargin
  rw [div_le_div_iff₀ (mul_pos hden hn) (by positivity),
      div_le_div_iff₀ (by positivity) (mul_pos hden hn)]
  constructor
  · rw [← horder, ← hid]
    constructor <;> intro h
    · have hh : 0 ≤ (1 + r ^ 2) * ((1 + r) ^ 2 * planeNormSq r - 3 * r ^ 4) := by nlinarith only [h]
      exact sub_nonpos.mpr (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hden).mp hh))
    · have hh := mul_nonneg hden.le (sub_nonneg.mpr (sub_nonpos.mp h))
      nlinarith only [hh]
  · rw [← horder', ← hid]
    constructor <;> intro h
    · have hh : 0 ≤ (1 + r ^ 2) * (3 * r ^ 4 - (1 + r) ^ 2 * planeNormSq r) := by nlinarith only [h]
      exact (mul_nonneg_iff_of_pos_left hden).mp hh
    · have hh := mul_nonneg hden.le h
      nlinarith only [hh]

private theorem sphere_quad (x : UnitSphere) : quad |x.val 0| |x.val 1| |x.val 2| = 1 := by
  have hn : ‖(x : Space)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.property
  have hs : ‖(x : Space)‖^2 = 1 := by rw [hn, one_pow]
  simpa only [quad, sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc] using hs

private theorem plane_coords (r a b c M : ℝ) (hr : 1 ≤ r) (hM : 0 < M)
    (hQ : quad a b c = 1) (h : cyclicTriple (u r) (v r) (a / M) (b / M) (c / M)) :
    cyclicTriple (r / Real.sqrt (planeNormSq r)) ((r - 1) / Real.sqrt (planeNormSq r)) a b c := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < Real.sqrt (planeNormSq r) := Real.sqrt_pos.2 (planeNormSq_pos r hr0)
  let L := M / r ^ 2
  have hL : 0 < L := by positivity
  have hp (A : ℝ) (hA : A / M = u r) : A = r * L := by
    rw [div_eq_iff hM.ne'] at hA
    dsimp [L]
    unfold u at hA
    rw [hA]
    field_simp
  have hq (B : ℝ) (hB : B / M = v r) : B = (r - 1) * L := by
    rw [div_eq_iff hM.ne'] at hB
    dsimp [L]
    unfold v u at hB
    rw [hB]
    field_simp
  have hz (C : ℝ) (hC : C / M = 0) : C = 0 := (div_eq_zero_iff.mp hC).resolve_right hM.ne'
  have hL' : L = 1 / Real.sqrt (planeNormSq r) := by
    have hh : L ^ 2 * planeNormSq r = 1 := by
      rcases h with ⟨ha, hb, hc⟩ | ⟨hb, hc, ha⟩ | ⟨hc, ha, hb⟩
      · rw [hp _ ha, hq _ hb, hz _ hc] at hQ
        unfold quad at hQ
        unfold planeNormSq
        linear_combination hQ
      · rw [hz _ ha, hp _ hb, hq _ hc] at hQ
        unfold quad at hQ
        unfold planeNormSq
        linear_combination hQ
      · rw [hq _ ha, hz _ hb, hp _ hc] at hQ
        unfold quad at hQ
        unfold planeNormSq
        linear_combination hQ
    apply (eq_div_iff hs.ne').2
    have hsq : (L * Real.sqrt (planeNormSq r)) ^ 2 = 1 := by
      rwa [mul_pow, Real.sq_sqrt (planeNormSq_pos r hr0).le]
    exact (sq_eq_sq₀ (mul_nonneg hL.le hs.le) (by norm_num : (0:ℝ) ≤ 1)).mp
      (by simpa only [one_pow] using hsq)
  have hp' (A : ℝ) (hA : A / M = u r) : A = r / Real.sqrt (planeNormSq r) := by
    rw [hp A hA, hL', mul_one_div]
  have hq' (B : ℝ) (hB : B / M = v r) : B = (r - 1) / Real.sqrt (planeNormSq r) := by
    rw [hq B hB, hL', mul_one_div]
  rcases h with ⟨ha, hb, hc⟩ | ⟨hb, hc, ha⟩ | ⟨hc, ha, hb⟩
  · exact Or.inl ⟨hp' _ ha, hq' _ hb, hz _ hc⟩
  · exact Or.inr (Or.inl ⟨hp' _ hb, hq' _ hc, hz _ ha⟩)
  · exact Or.inr (Or.inr ⟨hp' _ hc, hq' _ ha, hz _ hb⟩)

private theorem score_diagonal (r : ℝ) (x : UnitSphere) (hx : Diagonal x.val) :
    score r x.val = diagonalMargin r := by
  have hQ := sphere_quad x
  rcases hx with ⟨h₁, h₂⟩
  rw [h₁, h₂] at hQ
  have h3 : 3 * |x.val 2| ^ 2 = 1 := by unfold quad at hQ; linarith only [hQ]
  unfold score linearMax diagonalMargin
  rw [h₁, h₂, max_self, max_self]
  field_simp
  linear_combination (1 + r) ^ 2 * h3

private theorem score_plane (r : ℝ) (hr : 1 ≤ r) (x : Space) (hx : Plane r x) :
    score r x = planeMargin r := by
  have hr0 : 0 < r := by linarith
  let n := Real.sqrt (planeNormSq r)
  have hn : 0 < n := Real.sqrt_pos.2 (planeNormSq_pos r hr0)
  have hn2 : n ^ 2 = planeNormSq r := Real.sq_sqrt (planeNormSq_pos r hr0).le
  let A := r / n
  let B := (r - 1) / n
  have hf : r * A = r ^ 2 / n := by dsimp [A]; ring
  have h₁ : A + r * B = r ^ 2 / n := by dsimp [A, B]; ring
  have h₂ : B ≤ r ^ 2 / n := by
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith [sq_nonneg (r - 1)]
  have h0 : linearMax r A B 0 = r ^ 2 / n := by
    simp only [linearMax, mul_zero, add_zero, zero_add, hf, h₁, max_eq_right h₂, max_self]
  have hm : linearMax r |x 0| |x 1| |x 2| = r ^ 2 / n := by
    rcases hx with ⟨ha, hb, hc⟩ | ⟨hb, hc, ha⟩ | ⟨hc, ha, hb⟩
    · rw [ha, hb, hc]; exact h0
    · rw [ha, hb, hc]
      exact (linearMax_rotate r B 0 A).trans ((linearMax_rotate r A B 0).trans h0)
    · rw [ha, hb, hc]; exact (linearMax_rotate r A B 0).trans h0
  unfold score planeMargin
  rw [hm, div_pow, hn2, div_div, mul_comm (planeNormSq r), ← pow_mul]

private theorem point_bound (r : ℝ) (hr : 1 ≤ r) (x : UnitSphere) :
    margin r ≤ score r x.val ∧
    (score r x.val = margin r → Diagonal x.val ∨ Plane r x.val) := by
  let a := |x.val 0|
  let b := |x.val 1|
  let c := |x.val 2|
  let M := linearMax r a b c
  have hr0 : 0 < r := by linarith
  have hQ : quad a b c = 1 := sphere_quad x
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have h₁ : a + r * b ≤ M := le_max_left _ _
  have h₂ : b + r * c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : c + r * a ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := by
    by_contra! hM
    have ha0 : a = 0 := by linarith only [ha, h₁, hM, mul_nonneg hr0.le hb]
    have hb0 : b = 0 := by linarith only [hb, h₂, hM, mul_nonneg hr0.le hc]
    have hc0 : c = 0 := by linarith only [hc, h₃, hM, mul_nonneg hr0.le ha]
    simp [quad, ha0, hb0, hc0] at hQ
  have hbody : linearMax r (a / M) (b / M) (c / M) ≤ 1 := by
    simp only [linearMax, max_le_iff]
    refine ⟨le_of_mul_le_mul_right ?_ hM, le_of_mul_le_mul_right ?_ hM,
      le_of_mul_le_mul_right ?_ hM⟩
    · simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne', one_mul] using h₁
    · simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne', one_mul] using h₂
    · simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne', one_mul] using h₃
  obtain ⟨hle, heq⟩ := body r (a / M) (b / M) (c / M) hr
    (div_nonneg ha hM.le) (div_nonneg hb hM.le) (div_nonneg hc hM.le) hbody
  have hQ' : quad (a / M) (b / M) (c / M) = 1 / M ^ 2 := by
    simp only [quad, div_pow, ← add_div]
    rw [show a ^ 2 + b ^ 2 + c ^ 2 = 1 from hQ]
  have hK : 0 < K r := by
    apply lt_of_lt_of_le _ (le_max_left (D r) (P r))
    unfold D d
    positivity
  have hd : 0 < 1 + r ^ 2 := by positivity
  rw [hQ'] at hle
  constructor
  · rw [margin_recip r hr0]
    change 1 / ((1 + r ^ 2) * K r) ≤ M ^ 2 / (1 + r ^ 2)
    apply (div_le_div_iff₀ (mul_pos hd hK) hd).2
    have hm := (div_le_iff₀ (sq_pos_of_pos hM)).mp hle
    have hh := mul_le_mul_of_nonneg_left hm hd.le
    nlinarith only [hh]
  · intro hs
    rw [margin_recip r hr0] at hs
    change M ^ 2 / (1 + r ^ 2) = 1 / ((1 + r ^ 2) * K r) at hs
    have h := (div_eq_div_iff hd.ne' (mul_pos hd hK).ne').mp hs
    have hmK : M ^ 2 * K r = 1 := by
      have hh : (1 + r ^ 2) * (M ^ 2 * K r - 1) = 0 := by nlinarith only [h]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd.ne')
    have hqK : quad (a / M) (b / M) (c / M) = K r := by
      rw [hQ']
      exact (div_eq_iff (sq_pos_of_pos hM).ne').2 (by linarith only [hmK])
    rcases heq hqK with ⟨_, h₁', h₂'⟩ | ⟨_, hp⟩
    · exact Or.inl ⟨(div_left_inj' hM.ne').mp h₁', (div_left_inj' hM.ne').mp h₂'⟩
    · exact Or.inr (plane_coords r a b c M hr hM hQ hp)

private theorem normalized_point (a b c : ℝ) (h : quad a b c = 1) :
    (WithLp.toLp 2 ![a, b, c] : Space) ∈ UnitSphere := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  simpa [quad, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc] using h

/-- Both candidate orbits have actual representatives on the real unit sphere. -/
theorem orbit_witnesses (r : ℝ) (hr : 1 ≤ r) :
    (∃ x : UnitSphere, Diagonal x.val ∧ score r x.val = (1 + r) ^ 2 / (3 * (1 + r ^ 2))) ∧
    (∃ x : UnitSphere, Plane r x.val ∧
      score r x.val = r ^ 4 / ((1 + r ^ 2) * (r ^ 2 + (r - 1) ^ 2))) := by
  let t := 1 / Real.sqrt 3
  have ht : quad t t t = 1 := by
    have h : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    unfold quad
    dsimp [t]
    rw [div_pow, h]
    norm_num
  let x : UnitSphere := ⟨WithLp.toLp 2 ![t, t, t], normalized_point t t t ht⟩
  have hx : Diagonal x.val := ⟨rfl, rfl⟩
  have hr0 : 0 < r := by linarith
  let n := Real.sqrt (planeNormSq r)
  have hn : 0 < n := Real.sqrt_pos.2 (planeNormSq_pos r hr0)
  have hn2 : n ^ 2 = planeNormSq r := Real.sq_sqrt (planeNormSq_pos r hr0).le
  have hyQ : quad (r / n) ((r - 1) / n) 0 = 1 := by
    simp only [quad, div_pow, ← add_div, zero_pow (by decide : 2 ≠ 0), add_zero, hn2]
    exact div_self (planeNormSq_pos r hr0).ne'
  let y : UnitSphere := ⟨WithLp.toLp 2 ![r / n, (r - 1) / n, 0], normalized_point _ _ _ hyQ⟩
  have hy : Plane r y.val := Or.inl
    ⟨abs_of_nonneg (div_nonneg hr0.le hn.le), abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) hn.le),
      abs_zero⟩
  exact ⟨⟨x, hx, score_diagonal r x hx⟩, ⟨y, hy, score_plane r hr y.val hy⟩⟩

/-- The sharp lower bound on the whole real sphere and its complete equality locus. -/
theorem exact_margin (r : ℝ) (hr : 1 ≤ r) :
    IsLeast (Set.range (fun x : UnitSphere => score r x.val)) (margin r) ∧
      ∀ x : UnitSphere, score r x.val = margin r ↔
        (r ≤ Real.goldenRatio ∧ Plane r x.val) ∨ (Real.goldenRatio ≤ r ∧ Diagonal x.val) := by
  have hb := branches r hr
  obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := orbit_witnesses r hr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases le_total Real.goldenRatio r with h | h
    · exact ⟨x, hx.trans (min_eq_left (hb.2.mpr h)).symm⟩
    · exact ⟨y, hy.trans (min_eq_right (hb.1.mpr h)).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact (point_bound r hr z).1
  · intro z
    constructor
    · intro hs
      rcases (point_bound r hr z).2 hs with hd | hp
      · have he := (score_diagonal r z hd).symm.trans hs
        exact Or.inr ⟨hb.2.mp (he.trans_le (min_le_right _ _)), hd⟩
      · have he := (score_plane r hr z.val hp).symm.trans hs
        exact Or.inl ⟨hb.1.mp (he.trans_le (min_le_left _ _)), hp⟩
    · rintro (⟨h, hp⟩ | ⟨h, hd⟩)
      · exact (score_plane r hr z.val hp).trans (min_eq_right (hb.1.mpr h)).symm
      · exact (score_diagonal r z hd).trans (min_eq_left (hb.2.mpr h)).symm


private theorem planeMargin_inverse (r : ℝ) (hr : 0 < r) :
    planeMargin r = 1 / (1 + (1 - u r * (1 - u r)) ^ 2) := by
  simp only [planeMargin, planeNormSq, u]
  field_simp
  ring

/-- The golden ratio is the unique best parameter of this cyclic family. -/
theorem golden_ratio_optimum :
    margin Real.goldenRatio = (5 + 2 * Real.sqrt 5) / 15 ∧
      ∀ r : ℝ, 1 ≤ r → r ≠ Real.goldenRatio → margin r < margin Real.goldenRatio := by
  let f := Real.goldenRatio
  have hf : 1 < f := Real.one_lt_goldenRatio
  have hf0 : 0 < f := Real.goldenRatio_pos
  have hf2 : f < 2 := Real.goldenRatio_lt_two
  have hφ := branches f hf.le
  have hdiag : margin f = diagonalMargin f := min_eq_left (hφ.2.mpr le_rfl)
  have hplane : margin f = planeMargin f := min_eq_right (hφ.1.mpr le_rfl)
  constructor
  · change margin f = _
    have hval : (5 + 2 * Real.sqrt 5) / 15 = (3 + 4 * f) / 15 := by
      unfold f Real.goldenRatio
      ring
    rw [hdiag, hval]
    unfold diagonalMargin
    apply (div_eq_div_iff (by positivity) (by norm_num)).2
    have h := Real.goldenRatio_sq
    change f ^ 2 = f + 1 at h
    linear_combination (-12 * f - 6) * h
  · intro r hr hne
    have hr0 : 0 < r := by linarith
    change margin r < margin f
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hplane, margin, min_eq_right ((branches r hr).1.mpr h.le),
        planeMargin_inverse r hr0, planeMargin_inverse f hf0]
      have hu : u f < u r := one_div_lt_one_div_of_lt hr0 h
      have hf' : 1 / 2 < u f := one_div_lt_one_div_of_lt hf0 hf2
      have hp := mul_pos (sub_pos.mpr hu) (show 0 < u r + u f - 1 by linarith)
      have ht : 1 - u f * (1 - u f) < 1 - u r * (1 - u r) := by nlinarith only [hp]
      have hz : 0 ≤ 1 - u f * (1 - u f) := by nlinarith [sq_nonneg (u f - 1 / 2)]
      have hs := pow_lt_pow_left₀ ht hz (by decide : 2 ≠ 0)
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hs])
    · rw [hdiag, margin, min_eq_left ((branches r hr).2.mpr h.le)]
      unfold diagonalMargin
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      have hmul : 1 < f * r := by
        nlinarith only [mul_pos (sub_pos.mpr hf) (sub_pos.mpr (hf.trans h)), hf, h]
      have hh := mul_pos (sub_pos.mpr h) (sub_pos.mpr hmul)
      nlinarith only [hh]

private theorem margin_gt_half (r : ℝ) (hr : 1 ≤ r) :
    (1 / 2 : ℝ) < margin r ↔ 1 < r ∧ r < 2 + Real.sqrt 3 := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 1 + r ^ 2 := by positivity
  have hN := planeNormSq_pos r hr0
  have hP : (1 / 2 : ℝ) < planeMargin r ↔ 1 < r := by
    unfold planeMargin
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (mul_pos hden hN)]
    have hid : 2 * r ^ 4 - (1 + r ^ 2) * planeNormSq r =
        (r - 1) * (2 * r ^ 2 - r + 1) := by
      unfold planeNormSq
      ring
    have hp : 0 < 2 * r ^ 2 - r + 1 := by nlinarith [sq_nonneg (r - 1)]
    have hiff : 0 < (r - 1) * (2 * r ^ 2 - r + 1) ↔ 1 < r := by
      rw [mul_pos_iff_of_pos_right hp, sub_pos]
    rw [← hiff, ← hid]
    constructor <;> intro h <;> linarith only [h]
  have hD : (1 / 2 : ℝ) < diagonalMargin r ↔ r < 2 + Real.sqrt 3 := by
    unfold diagonalMargin
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    have hs1 : 1 < Real.sqrt 3 := by nlinarith [sq_nonneg (Real.sqrt 3 - 1)]
    have hp : 0 < r - 2 + Real.sqrt 3 := by linarith
    have hid : 2 * (1 + r) ^ 2 - 3 * (1 + r ^ 2) =
        (2 + Real.sqrt 3 - r) * (r - 2 + Real.sqrt 3) := by linear_combination -hs
    have hiff : 0 < (2 + Real.sqrt 3 - r) * (r - 2 + Real.sqrt 3) ↔ r < 2 + Real.sqrt 3 := by
      rw [mul_pos_iff_of_pos_right hp, sub_pos]
    rw [← hiff, ← hid]
    constructor <;> intro h <;> linarith only [h]
  rw [margin, lt_min_iff, hD, hP, and_comm]

/-- The strict 45 - degree antipodal caps cover every unit vector exactly on this interval. -/
theorem strict_cap_cover_iff (r : ℝ) (hr : 1 ≤ r) :
    (∀ x : UnitSphere, ∃ i : Fin 6,
      (1 / 2 : ℝ) < (inner ℝ x.val (‖axis r i‖⁻¹ • axis r i)) ^ 2) ↔
      1 < r ∧ r < 2 + Real.sqrt 3 := by
  rw [← margin_gt_half r hr]
  have hmin := (exact_margin r hr).1
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hmin.1
    obtain ⟨i, hi⟩ := h x
    have hmax := score_isGreatest r (by linarith) x.val
    exact (hi.trans_le (hmax.2 ⟨i, rfl⟩)).trans_eq hx
  · intro h x
    have hmax := score_isGreatest r (by linarith) x.val
    obtain ⟨i, hi⟩ := hmax.1
    exact ⟨i, (h.trans_le (hmin.2 ⟨x, rfl⟩)).trans_eq hi.symm⟩

/-- Chapter 9's axes have sharp squared margin three fifths, with only diagonal minimizers. -/
theorem chapter_nine_margin :
    axis (2 : ℝ) = RationalSixAxisCover.axis ∧
      IsLeast (Set.range (fun x : UnitSphere => score 2 x.val)) (3 / 5) ∧
      ∀ x : UnitSphere, score 2 x.val = 3 / 5 ↔ Diagonal x.val := by
  have hφ := Real.goldenRatio_lt_two
  have hm : margin 2 = 3 / 5 := by
    rw [margin, min_eq_left ((branches 2 (by norm_num)).2.mpr hφ.le)]
    norm_num [diagonalMargin]
  obtain ⟨hmin, heq⟩ := exact_margin 2 (by norm_num)
  refine ⟨rfl, hm ▸ hmin, fun x => ?_⟩
  rw [← hm, heq x]
  simp [not_le_of_gt hφ, hφ.le]

end D5.S3.Geometry.Orthogonality.CyclicSixAxisMargin
