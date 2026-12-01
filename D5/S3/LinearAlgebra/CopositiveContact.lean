/- GID: D5/S3/LinearAlgebra/CopositiveContact
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/CopositiveContact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Off-diagonal copositive contact, positive-entry minimization, and the order-four SPN theorem. -/

module

public import D5.S3.LinearAlgebra.Copositive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-!
# Off-diagonal contact and small-order copositive matrices

The contact equivalence is the distinct-index case of Dickinson, Dür, Gijben
and Hildebrand, *Irreducible elements of the copositive cone*, Linear Algebra
and its Applications 439 (2013), Theorem 2.6, DOI 10.1016/j.laa.2012.10.014.
The order-four conclusion is Diananda's theorem.
-/

@[expose] public section


open Matrix Filter Set
open scoped BigOperators Topology

namespace D5.S3.LinearAlgebra.Copositive

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

section Pair

/-- The symmetric matrix with a unit at each of the two off-diagonal positions. -/
noncomputable def offDiagPair (i j : ι) : Matrix ι ι ℝ := by
  classical
  exact fun r s =>
    (Pi.single i (1 : ℝ) : ι → ℝ) r * (Pi.single j (1 : ℝ) : ι → ℝ) s +
      (Pi.single j (1 : ℝ) : ι → ℝ) r * (Pi.single i (1 : ℝ) : ι → ℝ) s

private theorem offDiagPair_symm (i j : ι) : (offDiagPair i j).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro r s
  simp only [star_trivial, offDiagPair]
  ring

open scoped Classical in
private theorem offDiagPair_apply_of_ne {i j : ι} (hij : i ≠ j) (r s : ι) :
    offDiagPair i j r s = if (r = i ∧ s = j) ∨ (r = j ∧ s = i) then 1 else 0 := by
  classical
  have hs (a b : ι) : (Pi.single a (1 : ℝ) : ι → ℝ) b = if b = a then 1 else 0 := by
    by_cases hab : b = a
    · subst b
      simp
    · simp only [Pi.single_eq_of_ne hab, if_neg hab]
  by_cases hri : r = i
  · subst r
    simp [offDiagPair, hs, hij, hij.symm]
  by_cases hrj : r = j
  · subst r
    simp [offDiagPair, hs, hij, hij.symm]
  simp [offDiagPair, hs, hri, hrj]

private theorem offDiagPair_nonneg (i j r s : ι) : 0 ≤ offDiagPair i j r s := by
  classical
  have hs (k l : ι) : 0 ≤ (Pi.single k (1 : ℝ) : ι → ℝ) l := by
    by_cases h : l = k <;> simp [Pi.single_apply, h]
  exact add_nonneg (mul_nonneg (hs i r) (hs j s)) (mul_nonneg (hs j r) (hs i s))

open scoped Classical in
private theorem offDiagPair_mulVec (i j : ι) (v : ι → ℝ) (r : ι) :
    (offDiagPair i j *ᵥ v) r =
      (Pi.single i (1 : ℝ) : ι → ℝ) r * v j + (Pi.single j (1 : ℝ) : ι → ℝ) r * v i := by
  classical
  calc
    (offDiagPair i j *ᵥ v) r =
        (Pi.single i (1 : ℝ) : ι → ℝ) r * (Pi.single j 1 ⬝ᵥ v) +
          (Pi.single j (1 : ℝ) : ι → ℝ) r * (Pi.single i 1 ⬝ᵥ v) := by
      simp only [Matrix.mulVec_apply_eq_sum, offDiagPair, dotProduct, Finset.mul_sum,
        add_mul, Finset.sum_add_distrib, mul_assoc]
    _ = _ := by simp only [single_one_dotProduct]

private theorem offDiagPair_mulVec_at_left {i j : ι} (hij : i ≠ j) (v : ι → ℝ) :
    (offDiagPair i j *ᵥ v) i = v j := by
  classical
  simp [offDiagPair_mulVec, Pi.single_apply, hij, hij.symm]

private theorem offDiagPair_mulVec_at_right {i j : ι} (hij : i ≠ j) (v : ι → ℝ) :
    (offDiagPair i j *ᵥ v) j = v i := by
  classical
  simp [offDiagPair_mulVec, Pi.single_apply, hij, hij.symm]

theorem quad_sub_offDiagPair (x : ι → ℝ) (i j : ι) (ε : ℝ) :
    x ⬝ᵥ ((A - ε • offDiagPair i j) *ᵥ x) =
      x ⬝ᵥ (A *ᵥ x) - 2 * ε * x i * x j := by
  classical
  have hv : offDiagPair i j *ᵥ x = x j • Pi.single i 1 + x i • Pi.single j 1 := by
    funext r
    rw [offDiagPair_mulVec]
    change (Pi.single i (1 : ℝ) : ι → ℝ) r * x j +
        (Pi.single j (1 : ℝ) : ι → ℝ) r * x i =
      x j * (Pi.single i (1 : ℝ) : ι → ℝ) r + x i * (Pi.single j (1 : ℝ) : ι → ℝ) r
    ring
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, dotProduct_sub, dotProduct_smul,
    dotProduct_add, dotProduct_single_one, smul_eq_mul]
  ring

end Pair

private theorem dot_mulVec_comm (hA : A.IsHermitian) (v w : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  simpa only [hA.isSymm.eq] using Matrix.dotProduct_transpose_mulVec A v w

private theorem continuous_quad (A : Matrix ι ι ℝ) :
    Continuous (fun x : ι → ℝ => x ⬝ᵥ (A *ᵥ x)) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private def unitOrthant : Set (ι → ℝ) :=
  {v | (∀ r, 0 ≤ v r) ∧ v ⬝ᵥ v = 1}

private theorem sq_euclidean_norm (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.toLp_apply, dotProduct, pow_two]

private theorem isCompact_unitOrthant : IsCompact (unitOrthant : Set (ι → ℝ)) := by
  let O : Set (ι → ℝ) := {v | ∀ r, 0 ≤ v r}
  have hO : IsClosed O := by
    rw [show O = ⋂ r : ι, {v : ι → ℝ | 0 ≤ v r} by ext v; simp [O]]
    exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
  let S := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hEq : (unitOrthant : Set (ι → ℝ)) = WithLp.ofLp '' S ∩ O := by
    ext v
    change ((∀ r, 0 ≤ v r) ∧ v ⬝ᵥ v = 1) ↔ v ∈ WithLp.ofLp '' S ∧ v ∈ O
    constructor
    · rintro ⟨hv, hv₁⟩
      let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hs : ‖w‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [sq_euclidean_norm, hv₁, one_pow]
      have hn : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hs
      exact ⟨⟨w, by simpa only [S, Metric.mem_sphere, dist_zero_right] using hn, rfl⟩, hv⟩
    · rintro ⟨⟨w, hw, rfl⟩, hv⟩
      have hn : ‖w‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hw
      refine ⟨hv, ?_⟩
      rw [← sq_euclidean_norm]
      change ‖w‖ ^ 2 = (1 : ℝ)
      simp [hn]
  rw [hEq]
  exact (hS.image (PiLp.continuous_ofLp 2 _)).inter_right hO

private theorem exists_unit_orthant_scale (v : ι → ℝ) (hv : ∀ r, 0 ≤ v r) (hv0 : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s • v ∈ unitOrthant ∧ s ^ 2 * (v ⬝ᵥ v) = 1 := by
  have hd₀ : 0 ≤ v ⬝ᵥ v := dotProduct_nonneg_of_nonneg hv hv
  have hd : 0 < v ⬝ᵥ v := lt_of_le_of_ne hd₀ (Ne.symm (mt dotProduct_self_eq_zero.mp hv0))
  let d := Real.sqrt (v ⬝ᵥ v)
  have hdpos : 0 < d := Real.sqrt_pos.2 hd
  let s := d⁻¹
  have hs : 0 < s := inv_pos.mpr hdpos
  have hd2 : d ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hd.le
  have hs2 : s ^ 2 * (v ⬝ᵥ v) = 1 := by
    rw [← hd2]
    change (d⁻¹) ^ 2 * d ^ 2 = (1 : ℝ)
    rw [← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow]
  refine ⟨s, hs, ⟨fun r => mul_nonneg hs.le (hv r), ?_⟩, hs2⟩
  calc
    (s • v) ⬝ᵥ (s • v) = s ^ 2 * (v ⬝ᵥ v) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    _ = 1 := hs2

private theorem quad_smul_vec (A : Matrix ι ι ℝ) (v : ι → ℝ) (s : ℝ) :
    (s • v) ⬝ᵥ (A *ᵥ (s • v)) = s ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private theorem exists_negative_orthant_minimizer (hA : A.IsHermitian) (hnot : ¬ COP A) :
    ∃ x ∈ unitOrthant, x ⬝ᵥ (A *ᵥ x) < 0 ∧
      ∀ v : ι → ℝ, (∀ r, 0 ≤ v r) →
        (x ⬝ᵥ (A *ᵥ x)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  have hbad : ∃ v : ι → ℝ, (∀ r, 0 ≤ v r) ∧ v ⬝ᵥ (A *ᵥ v) < 0 := by
    by_contra h
    apply hnot
    refine ⟨hA, fun v hv => le_of_not_gt ?_⟩
    exact fun hn => h ⟨v, hv, hn⟩
  obtain ⟨v, hv, hvlt⟩ := hbad
  have hv0 : v ≠ 0 := by
    intro he
    simpa [he] using hvlt
  obtain ⟨s, hs, hsu, _⟩ := exists_unit_orthant_scale v hv hv0
  obtain ⟨x, hx, hxMin⟩ :=
    isCompact_unitOrthant.exists_isMinOn ⟨s • v, hsu⟩ (continuous_quad A).continuousOn
  have hlt : (s • v) ⬝ᵥ (A *ᵥ (s • v)) < 0 := by
    rw [quad_smul_vec]
    exact mul_neg_of_pos_of_neg (pow_pos hs _) hvlt
  refine ⟨x, hx, (isMinOn_iff.mp hxMin _ hsu).trans_lt hlt, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  obtain ⟨t, _, htu, htOne⟩ := exists_unit_orthant_scale w hw hw0
  have hmin := isMinOn_iff.mp hxMin _ htu
  rw [quad_smul_vec] at hmin
  calc
    (x ⬝ᵥ (A *ᵥ x)) * (w ⬝ᵥ w) ≤ (t ^ 2 * (w ⬝ᵥ (A *ᵥ w))) * (w ⬝ᵥ w) :=
      mul_le_mul_of_nonneg_right hmin (dotProduct_nonneg_of_nonneg hw hw)
    _ = w ⬝ᵥ (A *ᵥ w) := by
      rw [show (t ^ 2 * (w ⬝ᵥ (A *ᵥ w))) * (w ⬝ᵥ w) =
        (t ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ (A *ᵥ w)) by ring, htOne, one_mul]

private theorem mulVec_eq_rayleigh_of_pos (hA : A.IsHermitian) {x : ι → ℝ}
    (hx : x ∈ unitOrthant)
    (hmin : ∀ v : ι → ℝ, (∀ r, 0 ≤ v r) →
      (x ⬝ᵥ (A *ᵥ x)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    {r : ι} (hr : 0 < x r) :
    (A *ᵥ x) r = (x ⬝ᵥ (A *ᵥ x)) * x r := by
  classical
  let value := x ⬝ᵥ (A *ᵥ x)
  let M := A - value • (1 : Matrix ι ι ℝ)
  have hshift (v : ι → ℝ) :
      v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - value * (v ⬝ᵥ v) := by
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hs : COP M := by
    refine ⟨hA.sub (Matrix.isHermitian_one.smul (show IsSelfAdjoint value from star_trivial value)),
      fun v hv => ?_⟩
    rw [hshift, sub_nonneg]
    exact hmin v hv
  have hxq : x ⬝ᵥ (M *ᵥ x) = 0 := by
    rw [hshift, hx.2, mul_one]
    exact sub_self _
  have hg := hs.mulVec_eq_zero_of_pos hx.1 hxq hr
  change ((A - value • (1 : Matrix ι ι ℝ)) *ᵥ x) r = 0 at hg
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hg
  change (A *ᵥ x) r - value * x r = 0 at hg
  exact sub_eq_zero.mp hg

private theorem two_mul_le_unit {x : ι → ℝ} (hx : x ∈ unitOrthant)
    {i j : ι} (hij : i ≠ j) : 2 * x i * x j ≤ 1 := by
  classical
  have hp : x i ^ 2 + x j ^ 2 ≤ x ⬝ᵥ x := by
    change x i ^ 2 + x j ^ 2 ≤ ∑ r, x r * x r
    calc
      x i ^ 2 + x j ^ 2 = ∑ r ∈ ({i, j} : Finset ι), x r * x r := by
        simp [hij, pow_two]
      _ ≤ ∑ r, x r * x r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => mul_self_nonneg (x r))
  rw [hx.2] at hp
  nlinarith only [hp, sq_nonneg (x i - x j)]

/-- Relative irreducibility in a distinct off-diagonal direction yields a contact zero. -/
theorem COP.exists_contact_of_forall_not_cop_sub_offDiagPair (hA : COP A)
    {i j : ι} (hij : i ≠ j)
    (hirr : ∀ ε : ℝ, 0 < ε → ¬ COP (A - ε • offDiagPair i j)) :
    ∃ z : ι → ℝ, (∀ r, 0 ≤ z r) ∧ z ≠ 0 ∧ z ⬝ᵥ (A *ᵥ z) = 0 ∧
      0 < z i + z j ∧ (A *ᵥ z) i = 0 ∧ (A *ᵥ z) j = 0 := by
  classical
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  let M (k : ℕ) := A - ε k • offDiagPair i j
  have hM (k : ℕ) : (M k).IsHermitian :=
    hA.isHermitian.sub ((offDiagPair_symm i j).smul (show IsSelfAdjoint (ε k) from star_trivial _))
  have hmin (k : ℕ) := exists_negative_orthant_minimizer (hM k) (hirr (ε k) (hε k))
  choose x hx hxneg hxmin using hmin
  obtain ⟨z, hz, φ, hφ, hlim⟩ := isCompact_unitOrthant.tendsto_subseq hx
  let u (k : ℕ) := x (φ k)
  let e (k : ℕ) := ε (φ k)
  let N (k : ℕ) := M (φ k)
  let value (k : ℕ) := u k ⬝ᵥ (N k *ᵥ u k)
  have hulim : Tendsto u atTop (𝓝 z) := hlim
  have helim : Tendsto e atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hu (k : ℕ) : u k ∈ unitOrthant := hx (φ k)
  have hvalue (k : ℕ) : value k < 0 := hxneg (φ k)
  have hq (k : ℕ) :
      value k = u k ⬝ᵥ (A *ᵥ u k) - 2 * e k * u k i * u k j :=
    quad_sub_offDiagPair (u k) i j (e k)
  have hprod (k : ℕ) : 2 * e k * u k i * u k j ≤ e k := by
    calc
      2 * e k * u k i * u k j = e k * (2 * u k i * u k j) := by ring
      _ ≤ e k * 1 := mul_le_mul_of_nonneg_left (two_mul_le_unit (hu k) hij) (hε (φ k)).le
      _ = e k := mul_one _
  have hAq (k : ℕ) : 0 ≤ u k ⬝ᵥ (A *ᵥ u k) := hA.quad_nonneg (hu k).1
  have hvaluelow (k : ℕ) : -e k ≤ value k := by linarith only [hq k, hprod k, hAq k]
  have hvaluelim : Tendsto value atTop (𝓝 0) := by
    have hh : Tendsto (fun k => -value k) atTop (𝓝 0) :=
      squeeze_zero (fun k => neg_nonneg.mpr (hvalue k).le)
        (fun k => by linarith only [hvaluelow k]) helim
    simpa only [neg_neg, neg_zero] using hh.neg
  have hzq : z ⬝ᵥ (A *ᵥ z) = 0 := by
    have hh : Tendsto (fun k => u k ⬝ᵥ (A *ᵥ u k)) atTop (𝓝 0) :=
      squeeze_zero hAq (fun k => by linarith only [hq k, hvalue k, hprod k]) helim
    exact tendsto_nhds_unique (((continuous_quad A).tendsto z).comp hulim) hh
  have hi (k : ℕ) : 0 < u k i := by
    by_contra hn
    have hz' : u k i = 0 := le_antisymm (le_of_not_gt hn) ((hu k).1 i)
    have heq : value k = u k ⬝ᵥ (A *ᵥ u k) := by simpa [hz'] using hq k
    have hneg := hvalue k
    rw [heq] at hneg
    exact (not_lt_of_ge (hAq k)) hneg
  have hj (k : ℕ) : 0 < u k j := by
    by_contra hn
    have hz' : u k j = 0 := le_antisymm (le_of_not_gt hn) ((hu k).1 j)
    have heq : value k = u k ⬝ᵥ (A *ᵥ u k) := by simpa [hz'] using hq k
    have hneg := hvalue k
    rw [heq] at hneg
    exact (not_lt_of_ge (hAq k)) hneg
  have hactive (k : ℕ) (r : ι) (hr : 0 < u k r) : (N k *ᵥ u k) r = value k * u k r :=
    mulVec_eq_rayleigh_of_pos (hM (φ k)) (hu k) (hxmin (φ k)) hr
  have hucoord (r : ι) : Tendsto (fun k => u k r) atTop (𝓝 (z r)) :=
    ((continuous_apply r).tendsto z).comp hulim
  have hgradLim (r : ι) : Tendsto (fun k => (A *ᵥ u k) r) atTop (𝓝 ((A *ᵥ z) r)) :=
    (((continuous_apply r).comp (continuous_const.matrix_mulVec continuous_id)).tendsto z).comp hulim
  have hgrad (r s : ι)
      (he : ∀ v : ι → ℝ, (offDiagPair i j *ᵥ v) r = v s)
      (hr : ∀ k, 0 < u k r) : (A *ᵥ z) r = 0 := by
    have heq (k : ℕ) : (A *ᵥ u k) r = value k * u k r + e k * u k s := by
      have hh := hactive k r (hr k)
      change ((A - e k • offDiagPair i j) *ᵥ u k) r = value k * u k r at hh
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec] at hh
      change (A *ᵥ u k) r - e k * (offDiagPair i j *ᵥ u k) r = value k * u k r at hh
      rw [he] at hh
      exact sub_eq_iff_eq_add.mp hh
    have ht : Tendsto (fun k => (A *ᵥ u k) r) atTop (𝓝 0) := by
      simp_rw [heq]
      simpa only [zero_mul, add_zero] using
        (hvaluelim.mul (hucoord r)).add (helim.mul (hucoord s))
    exact tendsto_nhds_unique (hgradLim r) ht
  have hzgi : (A *ᵥ z) i = 0 := hgrad i j (offDiagPair_mulVec_at_left hij) hi
  have hzgj : (A *ᵥ z) j = 0 := hgrad j i (offDiagPair_mulVec_at_right hij) hj
  have hz0 : z ≠ 0 := by
    intro he
    have hh := hz.2
    simp [he] at hh
  have hcontact : 0 < z i + z j := by
    by_contra hnot
    have hzi : z i = 0 := by linarith only [le_of_not_gt hnot, hz.1 i, hz.1 j]
    have hzj : z j = 0 := by linarith only [le_of_not_gt hnot, hz.1 i, hz.1 j]
    have hFz : offDiagPair i j *ᵥ z = 0 := by
      funext r
      simp only [offDiagPair_mulVec, hzi, hzj, mul_zero, add_zero, Pi.zero_apply]
    have hNz (k : ℕ) : N k *ᵥ z = A *ᵥ z := by
      change (A - e k • offDiagPair i j) *ᵥ z = A *ᵥ z
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hFz, smul_zero, sub_zero]
    have hsupport : ∀ᶠ k in atTop, ∀ r, 0 < z r → 0 < u k r := by
      refine Filter.eventually_all.mpr fun r => ?_
      by_cases hr : 0 < z r
      · exact ((hucoord r).eventually_const_lt hr).mono (fun _ hk _ => hk)
      · exact Eventually.of_forall fun _ h => (hr h).elim
    have hdotlim : Tendsto (fun k => z ⬝ᵥ u k) atTop (𝓝 1) := by
      rw [← hz.2]
      exact ((continuous_const.dotProduct continuous_id).tendsto z).comp hulim
    obtain ⟨k, hsk, hdk⟩ := (hsupport.and (hdotlim.eventually_const_lt zero_lt_one)).exists
    have heq : z ⬝ᵥ (N k *ᵥ u k) = value k * (z ⬝ᵥ u k) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rcases (hz.1 r).eq_or_lt with hr | hr
      · simp [← hr]
      · rw [hactive k r (hsk r hr)]
        ring
    have hnonneg : 0 ≤ z ⬝ᵥ (N k *ᵥ u k) := by
      rw [dot_mulVec_comm (hM (φ k)), hNz]
      exact dotProduct_nonneg_of_nonneg (hu k).1 (hA.mulVec_nonneg_of_zero hz.1 hzq)
    rw [heq] at hnonneg
    exact (not_lt_of_ge hnonneg) (mul_neg_of_neg_of_pos (hvalue k) hdk)
  exact ⟨z, hz.1, hz0, hzq, hcontact, hzgi, hzgj⟩

/-- For distinct indices, relative irreducibility is equivalent to a contact zero. -/
theorem COP.forall_not_cop_sub_offDiagPair_iff (hA : COP A) {i j : ι} (hij : i ≠ j) :
    (∀ ε : ℝ, 0 < ε → ¬ COP (A - ε • offDiagPair i j)) ↔
      ∃ z : ι → ℝ, (∀ r, 0 ≤ z r) ∧ z ≠ 0 ∧ z ⬝ᵥ (A *ᵥ z) = 0 ∧
        0 < z i + z j ∧ (A *ᵥ z) i = 0 ∧ (A *ᵥ z) j = 0 := by
  refine ⟨hA.exists_contact_of_forall_not_cop_sub_offDiagPair hij, ?_⟩
  rintro ⟨z, hz, _, hzq, hcontact, hzi, hzj⟩ ε hε hM
  have hv := hM.quad_nonneg hz
  rw [quad_sub_offDiagPair, hzq, zero_sub] at hv
  have hprod : z i = 0 ∨ z j = 0 := by
    by_contra h
    have hni : z i ≠ 0 := fun hi => h (Or.inl hi)
    have hnj : z j ≠ 0 := fun hj => h (Or.inr hj)
    have hpos := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε)
      (lt_of_le_of_ne (hz i) hni.symm)) (lt_of_le_of_ne (hz j) hnj.symm)
    exact (not_lt_of_ge hv) (neg_neg_of_pos hpos)
  have hMq : z ⬝ᵥ ((A - ε • offDiagPair i j) *ᵥ z) = 0 := by
    rw [quad_sub_offDiagPair, hzq]
    rcases hprod with hi | hj
    · simp [hi]
    · simp [hj]
  rcases hprod with hi | hj
  · have hm := hM.mulVec_nonneg_of_zero hz hMq i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec] at hm
    change 0 ≤ (A *ᵥ z) i - ε * (offDiagPair i j *ᵥ z) i at hm
    rw [hzi, offDiagPair_mulVec_at_left hij, zero_sub] at hm
    exact (not_lt_of_ge hm) (neg_neg_of_pos (mul_pos hε (by simpa [hi] using hcontact)))
  · have hm := hM.mulVec_nonneg_of_zero hz hMq j
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec] at hm
    change 0 ≤ (A *ᵥ z) j - ε * (offDiagPair i j *ᵥ z) j at hm
    rw [hzj, offDiagPair_mulVec_at_right hij, zero_sub] at hm
    exact (not_lt_of_ge hm) (neg_neg_of_pos (mul_pos hε (by simpa [hj] using hcontact)))

open scoped Classical in
/-- A copositive matrix admits a lower copositive matrix in its entry box whose positive
off-diagonal entries are relatively irreducible. -/
theorem COP.exists_irreducible_offDiag_below {C : Matrix ι ι ℝ} (hC : COP C) :
    ∃ B : Matrix ι ι ℝ, COP B ∧
      (∀ r s, B r s ∈ Icc (if r = s then C r s else min 0 (C r s)) (C r s)) ∧
      ∀ i j, i ≠ j → 0 < B i j → ∀ δ : ℝ, 0 < δ → ¬ COP (B - δ • offDiagPair i j) := by
  classical
  let lo (r s : ι) := if r = s then C r s else min 0 (C r s)
  let box : Set (Matrix ι ι ℝ) := {B | ∀ r s, B r s ∈ Icc (lo r s) (C r s)}
  let K := box ∩ {B : Matrix ι ι ℝ | COP B}
  have hbox : IsCompact box := by
    have hh : IsCompact {B : ι → ι → ℝ | ∀ r s, B r s ∈ Icc (lo r s) (C r s)} :=
      isCompact_pi_infinite (s := fun r => {v : ι → ℝ | ∀ s, v s ∈ Icc (lo r s) (C r s)})
        (fun r => isCompact_pi_infinite (fun s => isCompact_Icc (a := lo r s) (b := C r s)))
    exact hh
  have hK : IsCompact K := hbox.inter_right isClosed_COP
  have hCK : C ∈ K := by
    refine ⟨fun r s => ⟨?_, le_rfl⟩, hC⟩
    by_cases hrs : r = s
    · simp [lo, hrs]
    · simp [lo, hrs, min_le_right]
  let f (B : Matrix ι ι ℝ) := ∑ r, ∑ s, if r = s then 0 else B r s
  have hf : Continuous f := by
    apply continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => ?_
    by_cases hrs : r = s
    · simpa only [if_pos hrs] using (continuous_const :
        Continuous (fun _ : Matrix ι ι ℝ => (0 : ℝ)))
    · simp only [if_neg hrs]
      exact continuous_id.matrix_elem r s
  obtain ⟨B, hB, hmin⟩ := hK.exists_isMinOn ⟨C, hCK⟩ hf.continuousOn
  refine ⟨B, hB.2, hB.1, fun i j hij hBij δ hδ hδCop => ?_⟩
  let t := min δ (B i j) / 2
  have hhalf : 0 < min δ (B i j) := lt_min hδ hBij
  have ht : 0 < t := half_pos hhalf
  have htδ : t ≤ δ := (half_le_self hhalf.le).trans (min_le_left _ _)
  have htBij : t ≤ B i j := (half_le_self hhalf.le).trans (min_le_right _ _)
  let D := B - t • offDiagPair i j
  have hDsym : D.IsHermitian := (hB.2 : COP B).isHermitian.sub
    ((offDiagPair_symm i j).smul (show IsSelfAdjoint t from star_trivial _))
  have hDCop : COP D := by
    refine hδCop.of_le hDsym fun r s => ?_
    change B r s - δ * offDiagPair i j r s ≤ B r s - t * offDiagPair i j r s
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right htδ (offDiagPair_nonneg i j r s)) _
  have hDB (r s : ι) : D r s ≤ B r s := by
    change B r s - t * offDiagPair i j r s ≤ B r s
    exact sub_le_self _ (mul_nonneg ht.le (offDiagPair_nonneg i j r s))
  have hDentry (r s : ι) : D r s = B r s -
      t * (if (r = i ∧ s = j) ∨ (r = j ∧ s = i) then 1 else 0) := by
    change B r s - t * offDiagPair i j r s = _
    rw [offDiagPair_apply_of_ne hij]
  have hDK : D ∈ K := by
    refine ⟨fun r s => ⟨?_, (hDB r s).trans (hB.1 r s).2⟩, hDCop⟩
    by_cases hp : (r = i ∧ s = j) ∨ (r = j ∧ s = i)
    · have he : B r s = B i j := by
        rcases hp with ⟨hr, hs⟩ | ⟨hr, hs⟩
        · rw [hr, hs]
        · rw [hr, hs]
          exact (hB.2 : COP B).isHermitian.isSymm.apply i j
      have hn : r ≠ s := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij
        · exact hij.symm
      have hBpos : 0 < B r s := by simpa only [he] using hBij
      have hCpos : 0 < C r s := hBpos.trans_le (hB.1 r s).2
      rw [hDentry, if_pos hp, mul_one, he]
      simp only [lo, if_neg hn, min_eq_left hCpos.le]
      exact sub_nonneg.mpr htBij
    · have he : D r s = B r s := by simp only [hDentry, if_neg hp, mul_zero, sub_zero]
      rw [he]
      exact (hB.1 r s).1
  have hDij : D i j < B i j := by
    rw [hDentry, if_pos (Or.inl ⟨rfl, rfl⟩), mul_one]
    exact sub_lt_self _ ht
  have hterm (r s : ι) : (if r = s then 0 else D r s) ≤ (if r = s then 0 else B r s) := by
    by_cases hrs : r = s <;> simp [hrs, hDB]
  have hrow : (∑ s, if i = s then 0 else D i s) < ∑ s, if i = s then 0 else B i s := by
    apply Finset.sum_lt_sum (fun s _ => hterm i s)
    exact ⟨j, Finset.mem_univ j, by simpa only [if_neg hij] using hDij⟩
  have hlt : f D < f B := by
    apply Finset.sum_lt_sum (fun r _ => Finset.sum_le_sum (fun s _ => hterm r s))
    exact ⟨i, Finset.mem_univ i, hrow⟩
  exact (not_lt_of_ge (isMinOn_iff.mp hmin D hDK)) hlt

/-- A copositive matrix with nonpositive off-diagonal entries is positive semidefinite. -/
theorem COP.posSemidef_of_offDiag_nonpos (hA : COP A)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA.isHermitian
  intro x
  let y (i : ι) := |x i|
  have hq := hA.quad_nonneg (x := y) (fun i => abs_nonneg (x i))
  have hle : y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.dot_mulVec_eq_sum_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro i _
    change |x i| * A i j * |x j| ≤ x i * A i j * x j
    calc
      |x i| * A i j * |x j| = (|x i| * |x j|) * A i j := by ring
      _ ≤ (x i * x j) * A i j := by
        by_cases hij : i = j
        · subst j
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg (x i))]
        · apply mul_le_mul_of_nonpos_right _ (hoff i j hij)
          rw [← abs_mul]
          exact le_abs_self _
      _ = x i * A i j * x j := by ring
  simpa only [star_trivial] using hq.trans hle

private theorem card_support_ge_two_of_pos_diag (hA : COP A) (hd : ∀ r, 0 < A r r)
    {z : ι → ℝ} (hz : ∀ r, 0 ≤ z r) (hzq : z ⬝ᵥ (A *ᵥ z) = 0)
    {r : ι} (hr : 0 < z r) : 2 ≤ (positiveSupport z).card := by
  classical
  by_contra hn
  have hc : (positiveSupport z).card ≤ 1 := by omega
  have hsingle (s : ι) (hs : s ≠ r) : z s = 0 := by
    apply le_antisymm _ (hz s)
    apply le_of_not_gt
    intro hpos
    exact hs ((Finset.card_le_one.mp hc) s (mem_positiveSupport.mpr hpos) r
      (mem_positiveSupport.mpr hr))
  have he : (A *ᵥ z) r = A r r * z r := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Fintype.sum_eq_single r (fun s hs => by rw [hsingle s hs, mul_zero])
  have hg := hA.mulVec_eq_zero_of_pos hz hzq hr
  rw [he] at hg
  exact (mul_pos (hd r) hr).ne' hg

private theorem two_support_excludes_both_endpoints (hA : COP A) (hd : ∀ r, 0 < A r r)
    {z : ι → ℝ} (hz : ∀ r, 0 ≤ z r) (hzq : z ⬝ᵥ (A *ᵥ z) = 0)
    {i j : ι} (hij : i ≠ j) (hAij : 0 < A i j) (hc : (positiveSupport z).card ≤ 2)
    (hi : 0 < z i) (hj : 0 < z j) : False := by
  classical
  have hp : ({i, j} : Finset ι) ⊆ positiveSupport z := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_positiveSupport.mpr hi
    · exact mem_positiveSupport.mpr hj
  have hs : ({i, j} : Finset ι) = positiveSupport z :=
    Finset.eq_of_subset_of_card_le hp (by simpa [hij] using hc)
  have hv (r : ι) (hr : r ∉ ({i, j} : Finset ι)) : z r = 0 := by
    apply le_antisymm _ (hz r)
    apply le_of_not_gt
    intro h
    apply hr
    rw [hs]
    exact mem_positiveSupport.mpr h
  have he : (A *ᵥ z) i = A i i * z i + A i j * z j := by
    rw [Matrix.mulVec_apply_eq_sum]
    calc
      (∑ r, A i r * z r) = ∑ r ∈ ({i, j} : Finset ι), A i r * z r := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun r _ hr => by rw [hv r hr, mul_zero])
      _ = _ := by simp [hij]
  have hg := hA.mulVec_eq_zero_of_pos hz hzq hi
  rw [he] at hg
  exact (add_pos (mul_pos (hd i) hi) (mul_pos hAij hj)).ne' hg

private theorem spn_of_card_le_four_of_pos_diag {C : Matrix ι ι ℝ} (hC : COP C)
    (hn : Fintype.card ι ≤ 4) (hd : ∀ r, 0 < C r r) : SPN C := by
  classical
  obtain ⟨B, hB, hbox, hirr⟩ := hC.exists_irreducible_offDiag_below
  refine SPN.of_le ?_ hC.isHermitian (fun i j => (hbox i j).2)
  have hBd (r : ι) : 0 < B r r := by
    have hdiag : B r r = C r r := by
      have hlo := (hbox r r).1
      rw [if_pos rfl] at hlo
      exact le_antisymm (hbox r r).2 hlo
    rw [hdiag]
    exact hd r
  by_cases hpos : ∃ i j, i ≠ j ∧ 0 < B i j
  · obtain ⟨i, j, hij, hBij⟩ := hpos
    obtain ⟨z, hz, _, hzq, hcontact, hgi, hgj⟩ :=
      hB.exists_contact_of_forall_not_cop_sub_offDiagPair hij (hirr i j hij hBij)
    have hs₂ : 2 ≤ (positiveSupport z).card := by
      by_cases hi : 0 < z i
      · exact card_support_ge_two_of_pos_diag hB hBd hz hzq hi
      · have hj : 0 < z j := by linarith only [hcontact, le_of_not_gt hi]
        exact card_support_ge_two_of_pos_diag hB hBd hz hzq hj
    by_cases hs₃ : Fintype.card ι - 1 ≤ (positiveSupport z).card
    · exact hB.spn_of_large_zero_support hz hzq hs₃
    have hc : (positiveSupport z).card ≤ 2 := by omega
    have houtside : ∃ r, (B *ᵥ z) r = 0 ∧ r ∉ positiveSupport z := by
      by_cases hi : 0 < z i
      · refine ⟨j, hgj, fun hj => ?_⟩
        exact two_support_excludes_both_endpoints hB hBd hz hzq hij hBij hc hi
          (mem_positiveSupport.mp hj)
      · exact ⟨i, hgi, fun hi' => hi (mem_positiveSupport.mp hi')⟩
    obtain ⟨r, hrg, hrs⟩ := houtside
    have hsub : insert r (positiveSupport z) ⊆ zeroGradient B z := by
      intro s hs
      apply mem_zeroGradient.mpr
      rcases Finset.mem_insert.mp hs with rfl | hsp
      · exact hrg
      · exact hB.mulVec_eq_zero_of_pos hz hzq (mem_positiveSupport.mp hsp)
    have hg := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hrs] at hg
    exact hB.spn_of_large_zero_support_and_gradient hz hzq (by omega) (by omega)
  · have hoff (i j : ι) (hij : i ≠ j) : B i j ≤ 0 :=
      le_of_not_gt (fun h => hpos ⟨i, j, hij, h⟩)
    exact spn_of_posSemidef (hB.posSemidef_of_offDiag_nonpos hoff)

/-- Every copositive real matrix of order at most four is SPN. -/
theorem COP.spn_of_card_le_four (hA : COP A) (hn : Fintype.card ι ≤ 4) : SPN A := by
  classical
  let F (ε : ℝ) := A + ε • (1 : Matrix ι ι ℝ)
  have hF : Continuous F :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : IsClosed (F ⁻¹' {B : Matrix ι ι ℝ | SPN B}) :=
    isClosed_SPN.preimage hF
  have hI : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosSemidef.one
  have hpos : Ioi (0 : ℝ) ⊆ F ⁻¹' {B : Matrix ι ι ℝ | SPN B} := by
    intro ε hε
    have hε' : 0 < ε := hε
    have hCop : COP (F ε) := hA.add ((spn_of_posSemidef hI).cop.smul hε'.le)
    refine spn_of_card_le_four_of_pos_diag hCop hn fun r => ?_
    change 0 < A r r + ε * (1 : Matrix ι ι ℝ) r r
    rw [Matrix.one_apply_eq, mul_one]
    exact add_pos_of_nonneg_of_pos (hA.diag_nonneg r) hε'
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have h : SPN (F 0) := closure_minimal hpos hpre hzero
  simpa [F] using h

/-- The copositive and SPN predicates agree in orders zero through four. -/
theorem cop_iff_spn_of_card_le_four (hn : Fintype.card ι ≤ 4) : COP A ↔ SPN A :=
  ⟨fun h => h.spn_of_card_le_four hn, SPN.cop⟩

end D5.S3.LinearAlgebra.Copositive
