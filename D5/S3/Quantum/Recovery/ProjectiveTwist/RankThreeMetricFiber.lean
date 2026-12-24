/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber
   mirror-E: none(waiver:anchored-rank-three-metric-fiber-cardinality)
   anchors: []
   utility: none
   digest: The strictly concave determinant vertex exactly classifies the positive metrics on an actual consistent rank-three intensity line. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PivotDisk
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace RTRankThreeMetricFiber

/-- Coordinates of the Hermitian matrix [[1,x+iy],[x−iy,b]] after
putting the unit anchor at e₀. -/
def detAt (x y b u w v t : ℝ) : ℝ :=
  b + t*v - ((x+t*u)^2+(y+t*w)^2)

def quadraticMass (u w : ℝ) : ℝ := u^2+w^2
def linearSlope (x y u w v : ℝ) : ℝ := v-2*(x*u+y*w)
noncomputable def center (x y u w v : ℝ) : ℝ :=
  linearSlope x y u w v / (2 * quadraticMass u w)
noncomputable def peak (x y b u w v : ℝ) : ℝ :=
  b-x^2-y^2 + (linearSlope x y u w v)^2 / (4*quadraticMass u w)

private theorem mass_positive (u w : ℝ) (h : u ≠ 0 ∨ w ≠ 0) :
    0 < quadraticMass u w := by
  unfold quadraticMass
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg w)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero h)

private theorem square_completion (x y b u w v t : ℝ)
    (hm : 0 < quadraticMass u w) :
    detAt x y b u w v t =
      peak x y b u w v - quadraticMass u w * (t-center x y u w v)^2 := by
  unfold peak center detAt
  have hz : quadraticMass u w ≠ 0 := hm.ne'
  field_simp
  unfold linearSlope quadraticMass
  ring

/-- The quadratic form of [[1,x+iy],[x−iy,b]] on a spinor with
components p+iq and r+is. In particular, at e₀ its value is 1. -/
noncomputable def form (x y b p q r s : ℝ) : ℝ :=
  RT.PivotDisk.quad 1 b x y p q r s

private theorem positive_on_spinors (x y b : ℝ) (hd : 0 < b-x^2-y^2)
    (p q r s : ℝ) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) :
    0 < form x y b p q r s := by
  simpa only [form] using
    (RT.PivotDisk.positive_iff 1 b x y (by norm_num)).mpr (by linarith) p q r s hn

/-- One distinct source ray forces every nonzero intensity-preserving
direction to move one of the two off-diagonal real coordinates. -/
private theorem offdiag_direction (x y b u w v p q r s : ℝ)
    (hn : r ≠ 0 ∨ s ≠ 0) (hdir : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (hi : form (x+u) (y+w) (b+v) p q r s = form x y b p q r s) :
    u ≠ 0 ∨ w ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨rfl,rfl⟩
  have hv : v ≠ 0 := by simpa using hdir
  have hp : 0 < r^2+s^2 := mass_positive r s hn
  simp only [add_zero] at hi
  unfold form RT.PivotDisk.quad at hi
  have hz : v*(r^2+s^2) = 0 := by linarith only [hi]
  exact (mul_ne_zero hv hp.ne') hz

/-- After the actual anchor normalization, a consistent rank-three
intensity fiber is one affine line. A nonzero determinant target D
cuts this line in zero, one, or two positive metric solutions, exactly
according as D is above, at, or below its explicit maximum determinant.
The last conjunct certifies positivity on actual nonzero complex spinors
for every root, without a separate numerical eigenvalue test. -/
private theorem exact_rank_three_line_fiber
    (x y b u w v p q r s D : ℝ)
    (hD : 0 < D)
    (hn : r ≠ 0 ∨ s ≠ 0)
    (hdir : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (hi : form (x+u) (y+w) (b+v) p q r s = form x y b p q r s) :
    (let m := quadraticMass u w
     let c := center x y u w v
     let P := peak x y b u w v
     let ρ := Real.sqrt ((P-D)/m)
     (P < D → ∀ t, detAt x y b u w v t ≠ D) ∧
     (P = D → ∀ t, detAt x y b u w v t = D ↔ t = c) ∧
     (D < P → 0 < ρ ∧ ∀ t,
       detAt x y b u w v t = D ↔ t = c-ρ ∨ t = c+ρ) ∧
     (∀ t, detAt x y b u w v t = D →
       ∀ p q r s : ℝ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) →
       0 < form (x+t*u) (y+t*w) (b+t*v) p q r s)) := by
  dsimp only
  let m := quadraticMass u w
  let c := center x y u w v
  let P := peak x y b u w v
  let ρ := Real.sqrt ((P-D)/m)
  have hm : 0 < m := mass_positive u w (offdiag_direction x y b u w v p q r s hn hdir hi)
  have he (t : ℝ) : detAt x y b u w v t = P-m*(t-c)^2 :=
    square_completion x y b u w v t hm
  change (P < D → ∀ t, detAt x y b u w v t ≠ D) ∧
    (P = D → ∀ t, detAt x y b u w v t = D ↔ t = c) ∧
    (D < P → 0 < ρ ∧ ∀ t, detAt x y b u w v t = D ↔ t = c-ρ ∨ t = c+ρ) ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro h t ht
    rw [he] at ht
    have hnon := mul_nonneg hm.le (sq_nonneg (t-c))
    linarith
  · intro h t
    rw [he]
    constructor
    · intro ht
      have hz : m*(t-c)^2 = 0 := by linarith
      have hz' := (mul_eq_zero.mp hz).resolve_left hm.ne'
      nlinarith only [hz']
    · rintro rfl
      simp [h]
  · intro h
    have hp : 0 < (P-D)/m := div_pos (sub_pos.mpr h) hm
    have hr : 0 < ρ := Real.sqrt_pos.2 hp
    have hrsq : ρ^2 = (P-D)/m := Real.sq_sqrt hp.le
    have hrm : m*ρ^2 = P-D := by rw [hrsq, mul_comm, div_mul_cancel₀ _ hm.ne']
    refine ⟨hr, fun t => ?_⟩
    rw [he]
    constructor
    · intro ht
      have hz : (t-c)^2 = ρ^2 := by
        apply mul_left_cancel₀ hm.ne'
        linarith only [ht,hrm]
      have hz' : (t-c-ρ)*(t-c+ρ) = 0 := by nlinarith only [hz]
      rcases mul_eq_zero.mp hz' with hz' | hz'
      · right
        linarith
      · left
        linarith
    · rintro (rfl|rfl) <;> nlinarith only [hrm]
  · intro t ht p' q' r' s' h'
    apply positive_on_spinors _ _ _ _ p' q' r' s' h'
    unfold detAt at ht
    linarith only [ht,hD]


abbrev SpinorCoordinates := ℝ × ℝ × ℝ × ℝ

noncomputable def intensity (x y b : ℝ) (c : SpinorCoordinates) : ℝ :=
  form x y b c.1 c.2.1 c.2.2.1 c.2.2.2

private theorem intensity_along_line (x y b u w v t : ℝ) (c : SpinorCoordinates)
    (hi : intensity (x+u) (y+w) (b+v) c = intensity x y b c) :
    intensity (x+t*u) (y+t*w) (b+t*v) c = intensity x y b c := by
  unfold intensity form at hi ⊢
  have E : form (x+t*u) (y+t*w) (b+t*v) c.1 c.2.1 c.2.2.1 c.2.2.2 =
      (1-t) * form x y b c.1 c.2.1 c.2.2.1 c.2.2.2 +
      t * form (x+u) (y+w) (b+v) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    unfold form RT.PivotDisk.quad
    ring
  unfold form at E
  rw [E, hi]
  ring

/-- Exact determinant roots on a supplied intensity-preserving affine line. Every
root preserves the prescribed ray intensities and defines a form that is positive
on each nonzero spinor. -/
theorem exact_rank_three_metric_fiber {ι : Type*}
    (c : ι → SpinorCoordinates) (j : ι) (x y b u w v D : ℝ)
    (hD : 0 < D)
    (hn : (c j).2.2.1 ≠ 0 ∨ (c j).2.2.2 ≠ 0)
    (hdir : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (hi : ∀ i, intensity (x+u) (y+w) (b+v) (c i) = intensity x y b (c i)) :
    (let m := quadraticMass u w
     let t₀ := center x y u w v
     let P := peak x y b u w v
     let ρ := Real.sqrt ((P-D)/m)
     (P < D → ∀ t, detAt x y b u w v t ≠ D) ∧
     (P = D → ∀ t, detAt x y b u w v t = D ↔ t = t₀) ∧
     (D < P → 0 < ρ ∧ ∀ t,
       detAt x y b u w v t = D ↔ t = t₀-ρ ∨ t = t₀+ρ) ∧
     (∀ t, detAt x y b u w v t = D →
       (∀ i, intensity (x+t*u) (y+t*w) (b+t*v) (c i) = intensity x y b (c i)) ∧
       (∀ p q r s : ℝ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) →
       0 < form (x+t*u) (y+t*w) (b+t*v) p q r s))) := by
  have h := exact_rank_three_line_fiber x y b u w v
    (c j).1 (c j).2.1 (c j).2.2.1 (c j).2.2.2 D hD hn hdir (hi j)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro t ht
  exact ⟨fun i => intensity_along_line x y b u w v t (c i) (hi i), h.2.2.2 t ht⟩

/-- An exhaustive affine parametrization identifies the full prescribed-intensity
metric fiber with the determinant roots on the supplied line. -/
noncomputable def fullMetricFiberEquiv {ι : Type*}
    (c : ι → SpinorCoordinates) (x y b u w v D : ℝ)
    (hdir : u ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0)
    (hi : ∀ i, intensity (x+u) (y+w) (b+v) (c i) = intensity x y b (c i))
    (hspan : ∀ x' y' b' : ℝ,
      (∀ i, intensity x' y' b' (c i) = intensity x y b (c i)) →
        ∃ t : ℝ, x' = x+t*u ∧ y' = y+t*w ∧ b' = b+t*v) :
    {t : ℝ // detAt x y b u w v t = D} ≃
      {q : ℝ × ℝ × ℝ //
        (∀ i, intensity q.1 q.2.1 q.2.2 (c i) = intensity x y b (c i)) ∧
          q.2.2 - (q.1^2 + q.2.1^2) = D} := by
  let f : {t : ℝ // detAt x y b u w v t = D} →
      {q : ℝ × ℝ × ℝ //
        (∀ i, intensity q.1 q.2.1 q.2.2 (c i) = intensity x y b (c i)) ∧
          q.2.2 - (q.1^2 + q.2.1^2) = D} := fun t =>
    ⟨(x+t*u, y+t*w, b+t*v),
      fun i => intensity_along_line x y b u w v t (c i) (hi i), t.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a a' h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    rcases hdir with hu | hw | hv
    · have hcoord := congrArg Prod.fst he
      exact mul_right_cancel₀ hu (add_left_cancel hcoord)
    · have hcoord := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
      exact mul_right_cancel₀ hw (add_left_cancel hcoord)
    · have hcoord := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
      exact mul_right_cancel₀ hv (add_left_cancel hcoord)
  · rintro ⟨⟨x', y', b'⟩, hq, hd⟩
    obtain ⟨t, rfl, rfl, rfl⟩ := hspan x' y' b' hq
    exact ⟨⟨t, hd⟩, rfl⟩

end RTRankThreeMetricFiber

#print axioms RTRankThreeMetricFiber.exact_rank_three_metric_fiber
