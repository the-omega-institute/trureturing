/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricLabelFan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricLabelFan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A face-to-face tetrahedral fan recovers arbitrary signed scalar labels as differences of two squared edge lengths. All cells have determinant one and adjacent cells agree on their common triangular face. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricLabelFan
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATCoordinateClearing

abbrev Point (K : Type*) := Fin 3 → K
def axis {K : Type*} [Zero K] [One K] : Point K := ![1,0,0]
def tip {K : Type*} [Field K] (w : ℕ → K) (i : ℕ) : Point K := ![(w i+1)/2,1,i]

def spokes {K : Type*} [Field K] (w : ℕ → K) (i : ℕ) : Spokes K := ![axis,tip w i,tip w (i+1)]

def left {K : Type*} [Sub K] (L : Lengths K) := L 1-L 3
def right {K : Type*} [Sub K] (L : Lengths K) := L 2-L 4

theorem decode (w : ℕ → ℚ) (i : ℕ) :
    left (squared (spokes w i))=w i ∧ right (squared (spokes w i))=w (i+1) := by
  constructor <;> simp [left,right,squared,spokes,tip,axis,pair,Fin.sum_univ_three] <;> ring

theorem volume (w : ℕ → ℚ) (i : ℕ) : (Matrix.of (spokes w i)).det=1 := by
  simp [Matrix.det_fin_three,spokes,tip,axis]

theorem seam (w : ℕ → ℚ) (i : ℕ) :
    let A := squared (spokes w i)
    let B := squared (spokes w (i+1))
    (A 0,A 2,A 4)=(B 0,B 1,B 3) := by simp [squared,spokes]

/-- Barycentric membership in the closed convex hull of 0, axis, tip i, tip (i+1). -/
def inside (w : ℕ → ℝ) (i : ℕ) (p : Point ℝ) := ∃ b c d : ℝ,
    0≤b ∧ 0≤c ∧ 0≤d ∧ b+c+d≤1 ∧ p 0=b+c*tip w i 0+d*tip w (i+1) 0 ∧
    p 1=c+d ∧ p 2=c*i+d*(i+1:ℕ)

def face (w : ℕ → ℝ) (j : ℕ) (p : Point ℝ) := ∃ b d : ℝ,
    0≤b ∧ 0≤d ∧ b+d≤1 ∧ p 0=b+d*tip w j 0 ∧ p 1=d ∧ p 2=d*j

def spine (p : Point ℝ) := 0≤p 0 ∧ p 0≤1 ∧ p 1=0 ∧ p 2=0

private theorem sector (w : ℕ → ℝ) (i : ℕ) (p : Point ℝ) (h : inside w i p) :
    0≤p 1 ∧ (i:ℝ)*p 1≤p 2 ∧ p 2≤((i:ℝ)+1)*p 1 := by
  obtain ⟨b,c,d,_,hc,hd,_,_,y,z⟩ := h
  push_cast at z
  rw [y,z]
  constructor
  · positivity
  constructor <;> nlinarith

theorem adjacent (w : ℕ → ℝ) (i : ℕ) (p : Point ℝ) :
    inside w i p ∧ inside w (i+1) p ↔ face w (i+1) p := by
  constructor
  · rintro ⟨h,g⟩
    have low := (sector w (i+1) p g).2.1
    obtain ⟨b,c,d,hb,hc,hd,cap,x,y,z⟩ := h
    rw [y,z] at low
    push_cast at low
    have zero : c=0 := by nlinarith
    subst c
    exact ⟨b,d,hb,hd,by simpa using cap,by simpa using x,by simpa using y,by simpa using z⟩
  · rintro ⟨b,d,hb,hd,cap,x,y,z⟩
    constructor
    · exact ⟨b,0,d,hb,le_rfl,hd,by simpa using cap,by simpa using x,by simpa using y,by simpa using z⟩
    · exact ⟨b,d,0,hb,hd,le_rfl,by simpa using cap,by simpa using x,by simpa using y,by simpa using z⟩

theorem separated (w : ℕ → ℝ) (i j : ℕ) (gap : i+1<j) (p : Point ℝ) :
    inside w i p ∧ inside w j p ↔ spine p := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨nn,_,hi⟩ := sector w i p h
    have lo := (sector w j p g).2.1
    have sep : (i:ℝ)+1<j := by exact_mod_cast gap
    have zero : p 1=0 := by
      by_contra! ne
      exact (not_lt_of_ge (lo.trans hi)) (mul_lt_mul_of_pos_right sep (lt_of_le_of_ne nn (Ne.symm ne)))
    obtain ⟨b,c,d,hb,hc,hd,cap,x,y,z⟩ := h
    have ec : c=0 := by linarith
    have ed : d=0 := by linarith
    subst c d
    simp only [zero_mul,add_zero] at x z cap
    exact ⟨x ▸ hb,x ▸ cap,zero,z⟩
  · rintro ⟨lo,hi,y,z⟩
    have inCell (k : ℕ) : inside w k p :=
      ⟨p 0,0,0,lo,le_rfl,le_rfl,by simpa using hi,by simp,by simpa using y,by simpa using z⟩
    exact ⟨inCell i,inCell j⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricLabelFan
