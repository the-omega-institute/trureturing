/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricRigidGluing
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricRigidGluing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly angle-preserving positive metric cells joined along a complete triangular face have the same scale. Prescribed signed labels and face identifications have an explicit rational decision criterion. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricAngleRigidity
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricFanReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidGluing
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronRational KleinOctantSATMetricBisectors
open KleinOctantSATMetricAngleRigidity KleinOctantSATMetricLabelFan
variable {V E : Type*}

/-- Faces opposite O, A, B, C, in squared-edge order OA, OB, OC, AB, AC, BC. -/
def edges : Fin 4 → Fin 3 → Fin 6 := ![![3,4,5],![1,2,5],![0,2,4],![0,1,3]]

structure Join (V : Type*) where
  src : V
  dst : V
  first : Fin 4
  second : Fin 4
  perm : Equiv.Perm (Fin 3)

def agrees (s : Join V) (A B : Lengths ℚ) :=
  ∀ k, A (edges s.first k)=B (edges s.second (s.perm k))

private theorem factor (a : ℚ) (i : Fin 6) : scale a i=a*scale 1 i := by
  fin_cases i <;> simp [scale,mul_comm]

private theorem limits : ∀ f k, scale (1:ℚ) (edges f k)≤2 := by decide +kernel
private theorem longest : ∀ f, ∃ k, scale (1:ℚ) (edges f k)=2 := by decide +kernel

theorem seam_iff (s : Join V) {a b : ℚ} (ha : 0<a) (hb : 0<b) :
    agrees s (scale a) (scale b) ↔ a=b ∧ agrees s (scale 1) (scale 1) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := longest s.first
    obtain ⟨j,hj⟩ := longest s.second
    have x := h i
    have y := h (s.perm.symm j)
    simp only [factor a,factor b,hi] at x
    simp only [factor a,factor b,Equiv.apply_symm_apply,hj] at y
    have u := mul_le_mul_of_nonneg_left (limits s.second (s.perm i)) hb.le
    have v := mul_le_mul_of_nonneg_left (limits s.first (s.perm.symm j)) ha.le
    have eq : a=b := by linarith
    subst b
    refine ⟨rfl,fun k => ?_⟩
    have g := h k
    rw [factor a,factor a] at g
    exact mul_left_cancel₀ ha.ne' g
  · rintro ⟨rfl,h⟩ k
    rw [factor a,factor a,h k]

def feasible (joins : E → Join V) (z : V → ℚ) :=
  ∃ L : V → Lengths ℚ, (∀ v, 0<L v 0 ∧ probes (L v) ∧ left (L v)=z v) ∧
    ∀ e, agrees (joins e) (L (joins e).src) (L (joins e).dst)

def conditions (joins : E → Join V) (z : V → ℚ) :=
  (∀ v, z v<0) ∧ ∀ e, z (joins e).src=z (joins e).dst ∧ agrees (joins e) (scale 1) (scale 1)

theorem admissible (joins : E → Join V) (z : V → ℚ) : feasible joins z ↔ conditions joins z := by
  constructor
  · rintro ⟨L,h,g⟩
    have shape (v : V) : 0 < -z v ∧ L v=scale (-z v) := by
      obtain ⟨a,_,eq⟩ := (rigid _).mp (h v).2.1
      have lab := (h v).2.2
      have pos := (h v).1
      rw [eq] at lab pos
      simp [left,scale] at lab pos
      have az : a = -z v := by linarith
      exact ⟨az ▸ pos,az ▸ eq⟩
    refine ⟨fun v => by have := (shape v).1; linarith, fun e => ?_⟩
    have edge := g e
    rw [(shape _).2,(shape _).2] at edge
    have pair := (seam_iff _ (shape _).1 (shape _).1).mp edge
    exact ⟨neg_inj.mp pair.1,pair.2⟩
  · rintro ⟨h,g⟩
    refine ⟨fun v => scale (-z v),fun v => ?_,fun e => ?_⟩
    · have pos := neg_pos.mpr (h v)
      exact ⟨pos,scale_probes _ pos.ne',by simp [left,scale]; ring⟩
    · exact (seam_iff _ (neg_pos.mpr (h _)) (neg_pos.mpr (h _))).mpr ⟨congrArg Neg.neg (g e).1,(g e).2⟩

def check {n m : ℕ} (joins : Fin m → Join (Fin n)) (z : Fin n → ℚ) : Bool :=
  decide ((∀ v, z v<0) ∧ ∀ e, z (joins e).src=z (joins e).dst ∧
    ∀ k, scale (1:ℚ) (edges (joins e).first k)=scale 1 (edges (joins e).second ((joins e).perm k)))

theorem check_iff {n m : ℕ} (joins : Fin m → Join (Fin n)) (z : Fin n → ℚ) :
    check joins z=true ↔ feasible joins z := by
  rw [admissible]
  exact decide_eq_true_iff

theorem fan_cell_fails (w : ℕ → ℚ) (i : ℕ) : ¬probes (squared (spokes w i)) := by
  intro h
  obtain ⟨a,_,eq⟩ := (rigid _).mp h
  have s := congrFun eq 0
  have t := congrFun eq 2
  simp [squared,spokes,axis,KleinOctantSATCoordinateClearing.pair,Fin.sum_univ_three,scale] at s
  subst a
  simp [squared,spokes,tip,KleinOctantSATCoordinateClearing.pair,Fin.sum_univ_three,scale] at t
  nlinarith [sq_nonneg (w (i+1)+1),show (0:ℚ)≤(i:ℚ) by positivity,sq_nonneg (i:ℚ)]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidGluing
