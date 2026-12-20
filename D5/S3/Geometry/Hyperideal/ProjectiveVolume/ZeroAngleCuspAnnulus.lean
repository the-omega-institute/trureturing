/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Actual octahedral reflections preserve ideal ray scale and return by a cusp translation with a sharp packing bound. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus

open ConicalCuspFirstJet

def lor (p r : LorentzPoint) : ℝ :=
  -p.t * r.t + p.x * r.x + p.y * r.y + p.z * r.z

def q (p : LorentzPoint) : ℝ := (screenCoordinates 1 p).1
def u (p : LorentzPoint) : ℝ := (screenCoordinates 1 p).2
def v (p : LorentzPoint) : ℝ := (axialCoordinates 1 p).2

/-- On the unit sheet below height one all opposite faces are strict. -/
private theorem inactive_faces_strict (p : LorentzPoint) (hq : 0 < q p) (hq1 : q p < 1)
    (huu : |u p| ≤ q p) (hvv : |v p| ≤ q p)
    (hunit : lor p p = -1) (a b : ℝ)
    (hs : a=1 ∨ a= -1) (ht : b=1 ∨ b= -1) :
    lor ⟨1, -1, a, b⟩ p < 0 := by
  have hprod : (p.t+p.x)*q p=1+p.y^2+p.z^2 := by
    simp only [q, screenCoordinates, one_mul] at *
    unfold lor at *
    nlinarith only [hunit]
  have hbig : q p < p.t+p.x := by
    have hsq : (q p)^2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hq1)]
    by_contra! hab
    have hh := mul_le_mul_of_nonneg_right hab hq.le
    nlinarith only [hprod, hsq, hh, sq_nonneg p.y, sq_nonneg p.z]
  obtain ⟨hu0,hu1⟩ := abs_le.mp huu
  obtain ⟨hv0,hv1⟩ := abs_le.mp hvv
  rcases hs with (rfl|rfl) <;> rcases ht with (rfl|rfl) <;>
    simp [lor, u, v, screenCoordinates, axialCoordinates] at * <;> linarith

/-- At positive height below one, all eight face inequalities cut out the square
in the two screen coordinates. The four faces opposite the ideal ray are strict. -/
theorem section_square (p : LorentzPoint) (hq : 0 < q p) (hq1 : q p < 1)
    (hunit : lor p p = -1) :
    (∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        lor ⟨1, 1, a, b⟩ p ≤ 0 ∧ lor ⟨1, -1, a, b⟩ p < 0) ↔
      |u p| ≤ q p ∧ |v p| ≤ q p := by
  constructor
  · intro h
    have hpp := (h 1 1 (Or.inl rfl) (Or.inl rfl)).1
    have hnn := (h (-1) (-1) (Or.inr rfl) (Or.inr rfl)).1
    have hpn := (h 1 (-1) (Or.inl rfl) (Or.inr rfl)).1
    have hnp := (h (-1) 1 (Or.inr rfl) (Or.inl rfl)).1
    simp [lor] at hpp hnn hpn hnp
    simp only [abs_le, q, u, v, screenCoordinates, axialCoordinates, one_mul]
    exact ⟨⟨by linarith only [hnn], by linarith only [hpp]⟩,
      ⟨by linarith only [hnp], by linarith only [hpn]⟩⟩
  · rintro ⟨hu, hv⟩ a b ha hb
    refine ⟨?_, inactive_faces_strict p hq hq1 hu hv hunit a b ha hb⟩
    obtain ⟨hulo, huhi⟩ := abs_le.mp hu
    obtain ⟨hvlo, hvhi⟩ := abs_le.mp hv
    rcases ha with (rfl | rfl) <;> rcases hb with (rfl | rfl) <;>
      simp [lor, q, u, v, screenCoordinates, axialCoordinates] at * <;> linarith

/-- The two adjacent ideal vertex horoballs are disjoint when the
product of their cutoff levels is at most one half. The equality locus is the edge between the defining rays. -/
private theorem adjacent_horoball_identity (p : LorentzPoint) (hunit : lor p p = -1) :
    2*q p*(p.t-p.y)-1 =
      (p.t-p.x-p.y)^2 + p.z^2 := by
  simp only [q, screenCoordinates, one_mul, lor] at *
  linear_combination -hunit

private theorem adjacent_disjoint (p : LorentzPoint) (hunit : lor p p = -1) (A B : ℝ)
    (hq : 0<q p) (hb : 0<B) (hAB : 2*A*B≤1)
    (hx : q p < A) (hy : p.t-p.y < B) : False := by
  have hprod := adjacent_horoball_identity p hunit
  have h₁ := mul_lt_mul_of_pos_left hy hq
  have h₂ := mul_lt_mul_of_pos_right hx hb
  nlinarith only [hprod,h₁,h₂,hAB,
    sq_nonneg (p.t-p.x-p.y), sq_nonneg p.z]

/-- An exact unit point of the common octahedral edge gives every positive
pair of levels whose product is one half. -/
private theorem contact_witness (A B : ℝ) (ha : 0 < A) (hb : 0 < B) (hAB : 2*A*B=1) :
    let p : LorentzPoint := ⟨A + B, B, A, 0⟩
    0 < p.t ∧ lor p p = -1 ∧ q p = A ∧ p.t - p.y = B := by
  simp only [lor, q, screenCoordinates, one_mul, mul_zero, add_zero]
  refine ⟨add_pos ha hb, ?_, ?_, ?_⟩
  · linear_combination -hAB
  · ring
  · ring

/-- The open adjacent horoballs meet precisely above the product cutoff. -/
theorem adjacent_horoballs_overlap_iff (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    (∃ p : LorentzPoint, 0 < p.t ∧ lor p p = -1 ∧ q p < A ∧ p.t - p.y < B) ↔
      1 < 2 * A * B := by
  constructor
  · rintro ⟨p, htime, hunit, hx, hy⟩
    have hq : 0 < q p := by
      by_contra! h
      simp only [q, screenCoordinates, one_mul, sub_nonpos] at h
      have hsq := mul_self_le_mul_self htime.le h
      unfold lor at hunit
      nlinarith only [hunit, hsq, sq_nonneg p.y, sq_nonneg p.z]
    by_contra! hAB
    exact adjacent_disjoint p hunit A B hq hb hAB hx hy
  · intro hAB
    have hB : 0 < 2 * B := by positivity
    have hlo : 1 / (2 * B) < A := (div_lt_iff₀ hB).2 (by linarith only [hAB])
    let a := (A + 1 / (2 * B)) / 2
    have hal : 1 / (2 * B) < a := by dsimp [a]; linarith only [hlo]
    have hax : a < A := by dsimp [a]; linarith only [hlo]
    have ha0 : 0 < a := lt_trans (by positivity) hal
    let b := 1 / (2 * a)
    have hb0 : 0 < b := by dsimp [b]; positivity
    have hx := (div_lt_iff₀ hB).1 hal
    have hby : b < B := (div_lt_iff₀ (by positivity)).2 (by linarith only [hx])
    have hab : 2 * a * b = 1 := mul_div_cancel₀ 1 (by positivity : (2 * a : ℝ) ≠ 0)
    obtain ⟨ht, hn, hq, hk⟩ := contact_witness a b ha0 hb0 hab
    exact ⟨⟨a + b, b, a, 0⟩, ht, hn, hq.trans_lt hax, hk.trans_lt hby⟩

/-- At the boundary product the two horospheres have exactly one common
point, on the edge between the defining rays. -/
theorem adjacent_contact (A B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hAB : 2 * A * B = 1) :
    ∃! p : LorentzPoint, 0 < p.t ∧ lor p p = -1 ∧ q p = A ∧ p.t - p.y = B := by
  refine ⟨⟨A + B, B, A, 0⟩, contact_witness A B ha hb hAB, ?_⟩
  rintro p ⟨_, hn, hq, hy⟩
  have hs := adjacent_horoball_identity p hn
  rw [hq, hy, hAB, sub_self] at hs
  have hz : p.z = 0 := by
    by_contra! h
    nlinarith only [hs, sq_pos_of_ne_zero h, sq_nonneg (p.t - p.x - p.y)]
  have he : p.t - p.x - p.y = 0 := by
    by_contra! h
    nlinarith only [hs, sq_pos_of_ne_zero h, sq_nonneg p.z]
  have hx : p.t - p.x = A := by simpa [q, screenCoordinates] using hq
  cases p
  simp only [LorentzPoint.mk.injEq] at *
  exact ⟨by linarith only [hx, hy, he], by linarith only [hx, hy, he],
    by linarith only [hx, hy, he], hz⟩

#print axioms section_square
#print axioms adjacent_horoballs_overlap_iff
#print axioms adjacent_contact

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus
