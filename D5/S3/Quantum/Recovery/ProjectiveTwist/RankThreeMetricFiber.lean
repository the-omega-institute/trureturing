/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber
   mirror-E: none(waiver:anchored-rank-three-metric-fiber-cardinality)
   anchors: []
   utility: none
   digest: The strictly concave determinant vertex exactly classifies the positive metrics on an actual consistent rank-three intensity line. -/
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
def form (x y b p q r s : ℝ) : ℝ :=
  p^2+q^2+2*(p*(x*r-y*s)+q*(x*s+y*r))+b*(r^2+s^2)

private theorem form_square_completion (x y b p q r s : ℝ) :
    form x y b p q r s =
      (p+x*r-y*s)^2+(q+x*s+y*r)^2+(b-x^2-y^2)*(r^2+s^2) := by
  unfold form
  ring

private theorem positive_on_spinors (x y b : ℝ) (hd : 0 < b-x^2-y^2)
    (p q r s : ℝ) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) :
    0 < form x y b p q r s := by
  rw [form_square_completion]
  by_cases hr : r = 0 ∧ s = 0
  · rcases hr with ⟨rfl,rfl⟩
    simp at hn ⊢
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg q)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg p) (sq_pos_of_ne_zero h)
  · have hpos : 0 < r^2+s^2 := mass_positive r s (by by_cases h0 : r = 0; exact Or.inr (fun hs => hr ⟨h0,hs⟩); exact Or.inl h0)
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos hd hpos)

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
  unfold form at hi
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


/-- Real coordinates of the determinant-one complex unitary whose rows
are (conj a, conj b) and (−b, a): it sends the unit anchor to e₀ and
preserves the norm of every spinor. -/
theorem physical_unitary_anchor (a b c d : ℝ)
    (h : a^2+b^2+c^2+d^2=1) :
    (a*a+b*b+c*c+d*d=1) ∧ (a*b-b*a+c*d-d*c=0) ∧
    (-c*a+d*b+a*c-b*d=0) ∧ (-c*b-d*a+a*d+b*c=0) ∧
    (a*a+b*b-(-c*c-d*d)=1) ∧
    (∀ p q r s : ℝ,
      (a*p+b*q+c*r+d*s)^2 + (a*q-b*p+c*s-d*r)^2 +
      (-c*p+d*q+a*r-b*s)^2 + (-c*q-d*p+a*s+b*r)^2 = p^2+q^2+r^2+s^2) := by
  refine ⟨by nlinarith only [h], by ring, by ring, by ring, by nlinarith only [h], ?_⟩
  intro p q r s
  trans (p^2+q^2+r^2+s^2)*(a^2+b^2+c^2+d^2)
  · ring
  · rw [h,mul_one]

abbrev SpinorCoordinates := ℝ × ℝ × ℝ × ℝ

def intensity (x y b : ℝ) (c : SpinorCoordinates) : ℝ :=
  form x y b c.1 c.2.1 c.2.2.1 c.2.2.2

private theorem intensity_along_line (x y b u w v t : ℝ) (c : SpinorCoordinates)
    (hi : intensity (x+u) (y+w) (b+v) c = intensity x y b c) :
    intensity (x+t*u) (y+t*w) (b+t*v) c = intensity x y b c := by
  unfold intensity form at hi ⊢
  have E : form (x+t*u) (y+t*w) (b+t*v) c.1 c.2.1 c.2.2.1 c.2.2.2 =
      (1-t) * form x y b c.1 c.2.1 c.2.2.1 c.2.2.2 +
      t * form (x+u) (y+w) (b+v) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    unfold form
    ring
  unfold form at E
  rw [E, hi]
  ring

/-- Exact cardinality of the rank-three physical intensity/determinant fiber.
The supplied affine parametrization must be the full, consistent rank-three
intensity solution; the theorem certifies all actual ray intensities at every
root and positivity on every nonzero spinor. It does not test phases. -/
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

end RTRankThreeMetricFiber

#print axioms RTRankThreeMetricFiber.physical_unitary_anchor
#print axioms RTRankThreeMetricFiber.exact_rank_three_metric_fiber
