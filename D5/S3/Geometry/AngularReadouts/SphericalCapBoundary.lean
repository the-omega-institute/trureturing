/- GID: D5/S3/Geometry/AngularReadouts/SphericalCapBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SphericalCapBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In units of a right angle, the area and extra base angles give each complementary disk a positive integer and each exceptional interior vertex one unit. Their sum is at most eight. -/
import D5.S3.Geometry.AngularReadouts.SphericalCapStars

namespace D5.S3.Geometry.AngularReadouts.SphericalCapBoundary
open SphericalCapStars
set_option autoImplicit false
open scoped BigOperators

/-- For a boundary circuit whose exposed hypotenuses meet it twice by their
    two ends, interior hypotenuse rays add two base corners in their fan. -/
theorem circuit_even {ι : Type*} [Fintype ι] (inside : ι → ℕ)
    (exposed : ι → Bool) (next : Equiv.Perm ι) :
    Even (∑ i, (2 * inside i + (exposed i).toNat + (exposed (next i)).toNat)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Equiv.sum_comp next (fun i => (exposed i).toNat)]
  exact ⟨(∑ i, inside i) + ∑ i, (exposed i).toNat,by ring⟩

/-- Gauss–Bonnet for a complementary geodesic disk is the input equation.
    The base corners are paired on this circuit. -/
theorem disk_lower (N R B : ℕ) (A d : ℝ) (positive : 0 < A) (extra : 0 ≤ d)
    (paired : Even B) (turn : A + d*B = 4 + 2*(N : ℝ) - R - (B : ℝ)/2) :
    1 ≤ A + d*B := by
  obtain ⟨k,rfl⟩ := paired
  let charge : ℤ := 4 + 2*(N : ℤ) - R - k
  have eq : A + d*(↑(k+k) : ℝ) = (charge : ℝ) := by
    dsimp [charge]
    push_cast at turn ⊢
    linarith
  have pos : 0 < charge := by
    exact_mod_cast (show (0 : ℝ) < charge by
      rw [← eq]
      exact add_pos_of_pos_of_nonneg positive (mul_nonneg extra (by positivity)))
  rw [eq]
  exact_mod_cast (show (1 : ℤ) ≤ charge by omega)

/-- Each interior vertex with at least one base corner uses one unit. -/
theorem exceptional_charge {ι : Type*} [Fintype ι] (s : SphericalCapStars.Star ι) (t : ℝ)
    (lo : 1/2 < t) (hi : t < 1) (hasBase : 0 < baseCorners s)
    (angles : (pivots s : ℝ) + (baseCorners s : ℝ)*t = 4) :
    (t-1/2) * (baseCorners s : ℝ) = 1 := by
  rcases interior_cases s t lo hi angles with h | ⟨b,_,rfl⟩ | ⟨b,_,rfl⟩
  · omega
  · rw [b]; norm_num
  · rw [b]; norm_num

/-- Every base corner appears once on a boundary fan or at an interior vertex.
    The second type is indexed here only when it carries a base corner. -/
theorem disk_and_vertex_bound {D V : Type*} [Fintype D] [Fintype V] (F : ℕ)
    (area : D → ℝ) (boundary : D → ℕ) (interior : V → ℕ) (d : ℝ)
    (disk : ∀ i, 1 ≤ area i + d*boundary i) (vertex : ∀ v, d*interior v = 1)
    (corners : (∑ i, boundary i) + (∑ v, interior v) = 2*F)
    (sphere : (∑ i, area i) + 2*d*F = 8) :
    Fintype.card D + Fintype.card V ≤ 8 := by
  have bd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => disk i)
  have iv : (∑ v, d*(interior v : ℝ)) = ∑ _ : V, (1 : ℝ) :=
    Finset.sum_congr rfl fun v _ => vertex v
  have counts : (∑ i, (boundary i : ℝ)) + (∑ v, (interior v : ℝ)) = 2*(F : ℝ) := by
    exact_mod_cast corners
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at bd iv
  exact_mod_cast (show (Fintype.card D : ℝ) + (Fintype.card V : ℝ) ≤ 8 by
    nlinarith [congrArg (fun x : ℝ => d*x) counts])

/-- With quarter-turns π/4 as units, the two local angle types are 2 and
    1 plus a positive excess. The step may vary from face to face. -/
theorem positive_integral_mass (mass : ℝ) (charge : ℤ)
    (positive : 0 < mass) (eq : mass = charge) : 1 ≤ mass := by
  have pos : 0 < charge := by exact_mod_cast (eq ▸ positive : (0 : ℝ) < charge)
  rw [eq]
  exact_mod_cast (show (1 : ℤ) ≤ charge by omega)

theorem mixed_disk (N R B : ℕ) (A excess : ℝ) (positive : 0 < A)
    (nonneg : 0 ≤ excess) (turn : A + excess = 8 + 4*(N : ℝ) - 2*R - B) :
    1 ≤ A + excess := by
  apply positive_integral_mass _ (8 + 4*(N : ℤ) - 2*R - B) (by linarith)
  push_cast
  exact turn

theorem mixed_interior (R B : ℕ) (excess : ℝ) (positive : 0 < excess)
    (angles : 2*(R : ℝ) + B + excess = 8) : 1 ≤ excess := by
  apply positive_integral_mass _ (8 - 2*(R : ℤ) - B) positive
  push_cast
  linarith

/-- A boundary circuit may contain caps of different steps and either role
    of a shared wall. Each extra base angle is counted at its own vertex. -/
theorem mixed_bound {D V : Type*} [Fintype D] [Fintype V]
    (area boundary : D → ℝ) (interior : V → ℝ) (tileArea : ℝ)
    (disk : ∀ i, 1 ≤ area i + boundary i) (vertex : ∀ i, 1 ≤ interior i)
    (excess_sum : (∑ i, boundary i) + (∑ v, interior v) = tileArea)
    (sphere : (∑ i, area i) + tileArea = 16) :
    Fintype.card D + Fintype.card V ≤ 16 := by
  have bd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => disk i)
  have iv := Finset.sum_le_sum (s := Finset.univ) (fun i _ => vertex i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at bd iv
  exact_mod_cast (show (Fintype.card D : ℝ) + (Fintype.card V : ℝ) ≤ 16 by linarith)

end D5.S3.Geometry.AngularReadouts.SphericalCapBoundary
