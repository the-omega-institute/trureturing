/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Classical
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Classical. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Assembly

noncomputable section

open Set

namespace Pineda42339

namespace CauchyEdge

def slope {k l : ℝ} (e : CauchyEdge k l) (t : ℝ) : ℝ := -k * e.velocity t

theorem slope_deriv {k l : ℝ} (e : CauchyEdge k l) {t : ℝ} (ht : t ∈ Icc 0 l) :
    HasDerivWithinAt (e.slope) (-(k ^ 2) * e.value t) (Icc 0 l) t := by
  convert (e.velocityDeriv t ht).const_mul (-k) using 1
  · funext x
    unfold slope
    ring
  · ring

def ofClassical {k l : ℝ} (hk : k ≠ 0) (u du : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 l, HasDerivWithinAt u (du t) (Icc 0 l) t)
    (hdu : ∀ t ∈ Icc 0 l, HasDerivWithinAt du (-(k ^ 2) * u t) (Icc 0 l) t) :
    CauchyEdge k l where
  value := u
  velocity := fun t => -du t / k
  valueDeriv t ht := by
    convert hu t ht using 1
    field_simp
  velocityDeriv t ht := by
    convert ((hdu t ht).neg.div_const k) using 1
    field_simp

theorem ofClassical_slope {k l : ℝ} (hk : k ≠ 0) (u du : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 l, HasDerivWithinAt u (du t) (Icc 0 l) t)
    (hdu : ∀ t ∈ Icc 0 l, HasDerivWithinAt du (-(k ^ 2) * u t) (Icc 0 l) t) (t : ℝ) :
    (ofClassical hk u du hu hdu).slope t = du t := by
  change -k * (-du t / k) = du t
  field_simp

end CauchyEdge

namespace Pendants

def outwardSum {k : ℝ} {ls : List ℝ} (ps : Pendants k ls) : ℝ :=
  ∑ i : Fin ls.length, (ps.atIndex i).slope 0

theorem outwardSum_eq {k : ℝ} {ls : List ℝ} (ps : Pendants k ls) :
    ps.outwardSum = -k * ps.velocitySum := by
  simp only [outwardSum, CauchyEdge.slope, Finset.mul_sum, ps.velocitySum_eq_sum]

def HasBoundaryConditions {k U : ℝ} {ls : List ℝ} (ps : Pendants k ls) : Prop :=
  ∀ i : Fin ls.length, (ps.atIndex i).value 0 = U ∧ (ps.atIndex i).slope ls[i] = 0

theorem boundary_iff {k U : ℝ} {ls : List ℝ} (ps : Pendants k ls) (hk : k ≠ 0) :
    ps.HasBoundaryConditions (U := U) ↔ ps.satisfies U := by
  constructor
  · intro h
    apply ps.satisfies_of_indexed
    intro i
    exact ⟨(h i).1, (mul_eq_zero.mp (h i).2).resolve_left (neg_ne_zero.mpr hk)⟩
  · intro h i
    obtain ⟨hv, hn⟩ := ps.matches_atIndex h i
    refine ⟨hv, ?_⟩
    change -k * (ps.atIndex i).velocity ls[i] = 0
    rw [hn, mul_zero]

end Pendants

namespace SpinalMode

def leftSlope {k last : ℝ} {xs : List Attachment} (m : SpinalMode k last xs) : ℝ :=
  -k * m.initial.2

/-- The ordinary signed derivative traces at each vertex, with incoming
spine derivative taken outward by reversing its sign. -/
def ClassicalKirchhoff {k last : ℝ} : {xs : List Attachment} → SpinalMode k last xs → Prop
  | _, .finish e => e.slope last = 0
  | (g, _) :: _, .cons e ps m =>
    m.initial.1 = e.value g ∧ ps.HasBoundaryConditions (U := e.value g) ∧
      (-e.slope g + m.leftSlope + ps.outwardSum = 0) ∧ m.ClassicalKirchhoff

theorem classical_iff {k last : ℝ} {xs : List Attachment} (m : SpinalMode k last xs) (hk : k ≠ 0) :
    (m.leftSlope = 0 ∧ m.ClassicalKirchhoff) ↔ (m.initial.2 = 0 ∧ m.satisfies) := by
  have hmul : ∀ a : ℝ, -k * a = 0 ↔ a = 0 :=
    fun a => ⟨fun he => (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hk), by rintro rfl; simp⟩
  rw [leftSlope, hmul]
  have h : m.ClassicalKirchhoff ↔ m.satisfies := by
    induction m with
    | finish e => exact hmul (e.velocity last)
    | @cons g ls rest e ps m ih =>
      change (m.initial.1 = e.value g ∧ ps.HasBoundaryConditions (U := e.value g) ∧
        (-e.slope g + m.leftSlope + ps.outwardSum = 0) ∧ m.ClassicalKirchhoff) ↔
        (m.initial.1 = e.value g ∧ ps.satisfies (e.value g) ∧
          (m.initial.2 + ps.velocitySum = e.velocity g) ∧ m.satisfies)
      have ht : -e.slope g + m.leftSlope + ps.outwardSum =
          -k * ((m.initial.2 + ps.velocitySum) - e.velocity g) := by
        rw [ps.outwardSum_eq]
        unfold CauchyEdge.slope leftSlope
        ring
      rw [ps.boundary_iff hk, ht, hmul, sub_eq_zero, ih]
  rw [h]

/-- The eigenvalues for the edgewise classical equation and unscaled vertex
conditions on this interval layout. The witness frequency is positive. -/
def ClassicalEigenvalues (last : ℝ) (xs : List Attachment) : Set ℝ :=
  {ev | ∃ k > 0, ev = k ^ 2 ∧
    ∃ m : SpinalMode k last xs, m.leftSlope = 0 ∧ m.ClassicalKirchhoff ∧ ¬m.allZero}

theorem square_mem_classicalEigenvalues {k last : ℝ} {xs : List Attachment} (hk : 0 < k) :
    k ^ 2 ∈ ClassicalEigenvalues last xs ↔ k ∈ Frequencies last xs := by
  constructor
  · rintro ⟨j, hj, he, m, hN, hm, hn⟩
    have hprod : (k - j) * (k + j) = 0 := by nlinarith only [he]
    have hkj : k = j := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (add_pos hk hj).ne')
    subst j
    obtain ⟨hN, hm⟩ := (m.classical_iff hk.ne').1 ⟨hN, hm⟩
    exact ⟨hk, m, hN, hm, hn⟩
  · rintro ⟨_, m, hN, hm, hn⟩
    obtain ⟨hN, hm⟩ := (m.classical_iff hk.ne').2 ⟨hN, hm⟩
    exact ⟨k, hk, rfl, m, hN, hm, hn⟩

theorem isLeast_classicalEigenvalues_iff {k last : ℝ} {xs : List Attachment} (hk : 0 < k) :
    IsLeast (ClassicalEigenvalues last xs) (k ^ 2) ↔ IsLeast (Frequencies last xs) k := by
  have hmono : StrictMonoOn (fun x : ℝ => x ^ 2) (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    exact pow_lt_pow_left₀ hab ha.le (by decide)
  refine ⟨fun h => ⟨(square_mem_classicalEigenvalues hk).1 h.1, ?_⟩,
    fun h => ⟨(square_mem_classicalEigenvalues hk).2 h.1, ?_⟩⟩
  · intro j hj
    exact (hmono.le_iff_le hk hj.1).mp (h.2 ((square_mem_classicalEigenvalues hj.1).2 hj))
  · rintro ev ⟨j, hj, rfl, m, hN, hm, hn⟩
    have hmem : j ^ 2 ∈ ClassicalEigenvalues last xs := ⟨j, hj, rfl, m, hN, hm, hn⟩
    exact (hmono.le_iff_le hk hj).mpr (h.2 ((square_mem_classicalEigenvalues hj).1 hmem))

theorem first_classical_eigenmode_all_extrema {k last : ℝ} {xs : List Attachment}
    (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1) (hf : FitsAlong (totalLength last xs) 0 xs)
    (hoc : ∀ e ∈ xs, e.2 ≠ []) (hk : 0 < k)
    (hmin : IsLeast (ClassicalEigenvalues last xs) (k ^ 2))
    (m : SpinalMode k last xs) (hN : m.leftSlope = 0) (hm : m.ClassicalKirchhoff)
    (hn : ¬m.allZero) (p q : ModePoint last xs)
    (hp : ∀ r, m.valueAt r ≤ m.valueAt p) (hq : ∀ r, m.valueAt q ≤ m.valueAt r) :
    p.pathDistance q = totalLength last xs := by
  obtain ⟨hN, hm⟩ := (m.classical_iff hk.ne').1 ⟨hN, hm⟩
  exact first_mode_all_extrema hlast hg hf hoc ((isLeast_classicalEigenvalues_iff hk).1 hmin)
    m hN hm hn p q hp hq

end SpinalMode
end Pineda42339
