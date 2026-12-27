/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distances between p-adic quaternion lattice classes are exponents of p in the norm. -/

/-
admission_basis: escape-witness
lattice, LatticeAdj, latticeGraph: definitions.  Consumer: the statement of `connected_and_dist`.
connected_and_dist: content.  escape_witness: right factors of norm `p` give a path, the norm of a
  normalised representative changes by at most one factor `p` along an edge, and every class has a
  rational representative.
Consumers: VertexCosets.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
import D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
import Batteries.Tactic.OpenPrivate
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic

/-!
# The graph of quaternion lattice classes over `ℚ_p`

Two homothety classes of lattices `g ℍ(ℤ_p)` are adjacent when they have representatives `L` and
`L'` with `p L ⊊ L' ⊊ L`.  A factorisation of a primitive quaternion into factors of norm `p` and a
factor of norm prime to `p` gives a path, and along an edge the norm of a normalised representative
changes by at most one power of `p`.  Approximating `p`-adic coordinates by rational numbers shows
that every class is reached.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph

open Quaternion
open scoped Pointwise
open ProjectiveQuaternions LatticeVertices PrimeNormFactors
open private toQ_eq_zero clsQ_smul cls_mul primitive_iff primitive_ne_zero exists_primitive from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private exists_smul_of_dvd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
open private actV_mul actV_clsQ std_mul std_smul std_star one_mem_std normSq_mem_std toQp_toQ
   toQ_mem_std normSq_toQp_toQ std_unit_image from
  D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices

noncomputable section

section Graph

variable {p : ℕ} [Fact p.Prime]

/-! ### Coordinate norms -/

/-- The largest `p`-adic norm of the four coordinates. -/
private def cmax (z : ℍ[ℚ_[p]]) : ℝ := max (max ‖z.re‖ ‖z.imI‖) (max ‖z.imJ‖ ‖z.imK‖)

private lemma cmax_le_iff {z : ℍ[ℚ_[p]]} {B : ℝ} :
    cmax z ≤ B ↔ ‖z.re‖ ≤ B ∧ ‖z.imI‖ ≤ B ∧ ‖z.imJ‖ ≤ B ∧ ‖z.imK‖ ≤ B := by
  simp only [cmax, max_le_iff, and_assoc]

private lemma re_le (z : ℍ[ℚ_[p]]) : ‖z.re‖ ≤ cmax z := (cmax_le_iff.mp le_rfl).1
private lemma imI_le (z : ℍ[ℚ_[p]]) : ‖z.imI‖ ≤ cmax z := (cmax_le_iff.mp le_rfl).2.1
private lemma imJ_le (z : ℍ[ℚ_[p]]) : ‖z.imJ‖ ≤ cmax z := (cmax_le_iff.mp le_rfl).2.2.1
private lemma imK_le (z : ℍ[ℚ_[p]]) : ‖z.imK‖ ≤ cmax z := (cmax_le_iff.mp le_rfl).2.2.2

private lemma cmax_nonneg (z : ℍ[ℚ_[p]]) : 0 ≤ cmax z := (norm_nonneg _).trans (re_le z)

private lemma mem_std_iff {z : ℍ[ℚ_[p]]} : z ∈ stdLattice p ↔ cmax z ≤ 1 := by
  simp only [stdLattice, Set.mem_ofPred_eq, PadicInt.mem_subring_iff, cmax_le_iff]

private lemma na_add {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x + y‖ ≤ B :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

private lemma na_sub {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]; exact na_add hx (by rwa [norm_neg])

private lemma na_mul {x y : ℚ_[p]} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hA : 0 ≤ A) :
    ‖x * y‖ ≤ A * B := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) hA

private lemma cmax_mul_le (a b : ℍ[ℚ_[p]]) : cmax (a * b) ≤ cmax a * cmax b := by
  have hA := cmax_nonneg a
  have h0 := re_le a; have h1 := imI_le a; have h2 := imJ_le a; have h3 := imK_le a
  have k0 := re_le b; have k1 := imI_le b; have k2 := imJ_le b; have k3 := imK_le b
  have m : ∀ {x y : ℚ_[p]}, ‖x‖ ≤ cmax a → ‖y‖ ≤ cmax b → ‖x * y‖ ≤ cmax a * cmax b :=
    fun hx hy => na_mul hx hy hA
  rw [cmax_le_iff, re_mul, imI_mul, imJ_mul, imK_mul]
  exact ⟨na_sub (na_sub (na_sub (m h0 k0) (m h1 k1)) (m h2 k2)) (m h3 k3),
    na_sub (na_add (na_add (m h0 k1) (m h1 k0)) (m h2 k3)) (m h3 k2),
    na_add (na_add (na_sub (m h0 k2) (m h1 k3)) (m h2 k0)) (m h3 k1),
    na_add (na_sub (na_add (m h0 k3) (m h1 k2)) (m h2 k1)) (m h3 k0)⟩

private lemma cmax_smul (c : ℚ_[p]) (z : ℍ[ℚ_[p]]) : cmax (c • z) = ‖c‖ * cmax z := by
  simp only [cmax, re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul, norm_mul,
    mul_max_of_nonneg _ _ (norm_nonneg c)]

private lemma cmax_coe (c : ℚ_[p]) : cmax (c : ℍ[ℚ_[p]]) = ‖c‖ := by
  simp [cmax]

private lemma cmax_pos {z : ℍ[ℚ_[p]]} (hz : z ≠ 0) : 0 < cmax z := by
  rcases (cmax_nonneg z).lt_or_eq with h | h
  · exact h
  · exfalso; apply hz
    obtain ⟨h0, h1, h2, h3⟩ := cmax_le_iff.mp h.symm.le
    ext
    · exact norm_le_zero_iff.mp h0
    · exact norm_le_zero_iff.mp h1
    · exact norm_le_zero_iff.mp h2
    · exact norm_le_zero_iff.mp h3

private lemma exists_norm_eq_max {a b : ℝ} (ha : ∃ w : ℚ_[p], ‖w‖ = a)
    (hb : ∃ w : ℚ_[p], ‖w‖ = b) : ∃ w : ℚ_[p], ‖w‖ = max a b := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

private lemma exists_norm_eq_cmax (z : ℍ[ℚ_[p]]) : ∃ w : ℚ_[p], ‖w‖ = cmax z :=
  exists_norm_eq_max (exists_norm_eq_max ⟨_, rfl⟩ ⟨_, rfl⟩)
    (exists_norm_eq_max ⟨_, rfl⟩ ⟨_, rfl⟩)

private lemma norm_le_inv_of_lt_one {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using h)
  simpa using this

private lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma normSq_unit_ne_zero (g : ℍ[ℚ_[p]]ˣ) : normSq (g : ℍ[ℚ_[p]]) ≠ 0 := by
  intro h
  have := congrArg normSq g.mul_inv
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

private lemma unit_ne_zero (g : ℍ[ℚ_[p]]ˣ) : (g : ℍ[ℚ_[p]]) ≠ 0 := by
  intro h; apply normSq_unit_ne_zero g; rw [h, map_zero]

/-! ### Lattices `g ℍ(ℤ_p)` -/

/-- The lattice `g ℍ(ℤ_p)`. -/
def lattice (g : ℍ[ℚ_[p]]) : Set ℍ[ℚ_[p]] := (fun z => g * z) '' stdLattice p

private lemma mul_mem_lat (g : ℍ[ℚ_[p]]) {z : ℍ[ℚ_[p]]} (hz : z ∈ stdLattice p) :
    g * z ∈ lattice g := ⟨z, hz, rfl⟩

private lemma self_mem_lat (g : ℍ[ℚ_[p]]) : g ∈ lattice g := by
  have := mul_mem_lat g (one_mem_std (p := p)); rwa [mul_one] at this

private lemma lat_one : lattice (1 : ℍ[ℚ_[p]]) = stdLattice p := by
  simp [lattice]

private lemma lat_mul (a b : ℍ[ℚ_[p]]) : lattice (a * b) = (fun z => a * z) '' lattice b := by
  simp only [lattice, Set.image_image, mul_assoc]

private lemma smul_lat (c : ℚ_[p]) (b : ℍ[ℚ_[p]]) : c • lattice b = lattice ((c : ℍ[ℚ_[p]]) * b) :=
    by
  change (fun z => c • z) '' ((fun z => b * z) '' stdLattice p) =
    (fun z => (c : ℍ[ℚ_[p]]) * b * z) '' stdLattice p
  simp only [Set.image_image, coe_mul_eq_smul, smul_mul_assoc]

private lemma image_mul_smul (a : ℍ[ℚ_[p]]) (c : ℚ_[p]) (S : Set ℍ[ℚ_[p]]) :
    (fun z => a * z) '' (c • S) = c • ((fun z => a * z) '' S) := by
  change (fun z => a * z) '' ((fun z => c • z) '' S) = (fun z => c • z) '' ((fun z => a * z) '' S)
  simp only [Set.image_image, mul_smul_comm]

private lemma lat_eq_std {m : ℍ[ℚ_[p]]} (hm : m ∈ stdLattice p) (hN : ‖normSq m‖ = 1) :
    lattice m = stdLattice p := by
  rw [lattice, std_unit_image hm hN]; simp

private lemma smul_lat_subset {a b : ℚ_[p]} (ha : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) (g : ℍ[ℚ_[p]]) :
    b • lattice g ⊆ a • lattice g := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hab : a⁻¹ * b ∈ PadicInt.subring p := by
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [PadicInt.mem_subring_iff, norm_mul, norm_inv]
    calc ‖a‖⁻¹ * ‖b‖ ≤ ‖a‖⁻¹ * ‖a‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  refine ⟨g * ((a⁻¹ * b) • w), mul_mem_lat g (std_smul hab hw), ?_⟩
  change a • (g * ((a⁻¹ * b) • w)) = b • (g * w)
  rw [mul_smul_comm, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private lemma norm_le_of_smul_lat_subset (g : ℍ[ℚ_[p]]ˣ) {a b : ℚ_[p]}
    (h : b • lattice (g : ℍ[ℚ_[p]]) ⊆ a • lattice (g : ℍ[ℚ_[p]])) : ‖b‖ ≤ ‖a‖ := by
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h (Set.smul_mem_smul_set (self_mem_lat (g : ℍ[ℚ_[p]])))
  beta_reduce at e
  have e' : (g : ℍ[ℚ_[p]]) * (a • w) = (g : ℍ[ℚ_[p]]) * (b : ℍ[ℚ_[p]]) := by
    rw [mul_smul_comm, e, mul_coe_eq_smul]
  have e'' := congrArg QuaternionAlgebra.re ((Units.mul_right_inj g).mp e')
  simp only [re_smul, smul_eq_mul, re_coe] at e''
  rw [← e'', norm_mul]
  have := (mem_std_iff.mp hw).trans' (re_le w)
  nlinarith [norm_nonneg a, norm_nonneg w.re]

/-- `g` fixes the standard vertex iff `g ℍ(ℤ_p)` is homothetic to `ℍ(ℤ_p)`. -/
private lemma mem_stab_iff (g : ℍ[ℚ_[p]]ˣ) :
    g ∈ stab p ↔ ∃ c : ℚ_[p], c ≠ 0 ∧ lattice (g : ℍ[ℚ_[p]]) = c • stdLattice p := Iff.rfl

/-- Representatives of one vertex give homothetic lattices. -/
private lemma vtx_eq_iff (g h : ℍ[ℚ_[p]]ˣ) :
    (g : Vertex p) = h ↔ ∃ c : ℚ_[p], c ≠ 0 ∧ lattice (h : ℍ[ℚ_[p]]) =
      c • lattice (g : ℍ[ℚ_[p]]) := by
  rw [QuotientGroup.eq, mem_stab_iff]
  constructor
  · rintro ⟨c, hc, he'⟩
    refine ⟨c, hc, ?_⟩
    calc lattice (h : ℍ[ℚ_[p]])
        = (fun z => (g : ℍ[ℚ_[p]]) * z) '' lattice ((g⁻¹ * h : ℍ[ℚ_[p]]ˣ) : ℍ[ℚ_[p]]) := by
          rw [← lat_mul, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
      _ = c • lattice (g : ℍ[ℚ_[p]]) := by rw [he', image_mul_smul]; rfl
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, ?_⟩
    rw [Units.val_mul, lat_mul, he, image_mul_smul, ← lat_mul, Units.inv_mul, lat_one]

/-- A nonzero scalar as a unit. -/
private def scU (c : ℚ_[p]) (hc : c ≠ 0) : ℍ[ℚ_[p]]ˣ :=
  ⟨(c : ℍ[ℚ_[p]]), ((c⁻¹ : ℚ_[p]) : ℍ[ℚ_[p]]),
    by rw [← coe_mul, mul_inv_cancel₀ hc, coe_one], by rw [← coe_mul, inv_mul_cancel₀ hc, coe_one]⟩

private lemma scU_mul_vtx (c : ℚ_[p]) (hc : c ≠ 0) (g : ℍ[ℚ_[p]]ˣ) :
    ((scU c hc * g : ℍ[ℚ_[p]]ˣ) : Vertex p) = (g : Vertex p) := by
  rw [vtx_eq_iff]
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [smul_lat, Units.val_mul]
  change lattice (g : ℍ[ℚ_[p]]) = lattice (((c⁻¹ : ℚ_[p]) : ℍ[ℚ_[p]]) * ((c : ℍ[ℚ_[p]]) * (g :
    ℍ[ℚ_[p]])))
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ hc, coe_one, one_mul]

/-- Every vertex has a representative `g` with `max ‖gᵢ‖ = 1`. -/
private lemma exists_norm_rep (x : Vertex p) :
    ∃ g : ℍ[ℚ_[p]]ˣ, (g : Vertex p) = x ∧ cmax (g : ℍ[ℚ_[p]]) = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hpos := cmax_pos (unit_ne_zero g)
  obtain ⟨w, hw⟩ := exists_norm_eq_cmax (g : ℍ[ℚ_[p]])
  have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
  refine ⟨scU w⁻¹ (inv_ne_zero hw0) * g, scU_mul_vtx _ _ g, ?_⟩
  change cmax (((w⁻¹ : ℚ_[p]) : ℍ[ℚ_[p]]) * (g : ℍ[ℚ_[p]])) = 1
  rw [coe_mul_eq_smul, cmax_smul, norm_inv, ← hw, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]

/-- Two normalised representatives of one vertex have norms of equal size. -/
private lemma norm_normSq_eq_of_vtx_eq {g h : ℍ[ℚ_[p]]ˣ} (hg : cmax (g : ℍ[ℚ_[p]]) = 1)
    (hh : cmax (h : ℍ[ℚ_[p]]) = 1) (e : (g : Vertex p) = h) :
    ‖normSq (h : ℍ[ℚ_[p]])‖ = ‖normSq (g : ℍ[ℚ_[p]])‖ := by
  obtain ⟨a, ha, he⟩ := (vtx_eq_iff g h).mp e
  have h1 := self_mem_lat (h : ℍ[ℚ_[p]])
  rw [he] at h1
  obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := h1
  beta_reduce at hgu
  have h2 : a • (g : ℍ[ℚ_[p]]) ∈ lattice (h : ℍ[ℚ_[p]]) := by
    rw [he]; exact Set.smul_mem_smul_set (self_mem_lat _)
  obtain ⟨w, hw, hhw⟩ := h2
  beta_reduce at hhw
  have huw : u * w = 1 := by
    have e1 : a • ((g : ℍ[ℚ_[p]]) * (u * w)) = a • ((g : ℍ[ℚ_[p]]) * 1) := by
      rw [mul_one]
      show _ = a • (g : ℍ[ℚ_[p]])
      rw [← hhw, ← hgu, smul_mul_assoc, mul_assoc]
    exact (Units.mul_right_inj g).mp (smul_right_injective _ ha e1)
  have hNu : ‖normSq u‖ = 1 := by
    have e1 : ‖normSq u‖ * ‖normSq w‖ = 1 := by
      rw [← norm_mul, ← map_mul, huw, map_one, norm_one]
    have := (PadicInt.mem_subring_iff p).mp (normSq_mem_std hu)
    have := (PadicInt.mem_subring_iff p).mp (normSq_mem_std hw)
    nlinarith [norm_nonneg (normSq u), norm_nonneg (normSq w)]
  have ha1 : 1 ≤ ‖a‖ := by
    have h3 := cmax_mul_le (g : ℍ[ℚ_[p]]) u
    rw [hg, one_mul] at h3
    have hgu1 : cmax ((g : ℍ[ℚ_[p]]) * u) ≤ 1 := h3.trans (mem_std_iff.mp hu)
    have e2 : cmax (h : ℍ[ℚ_[p]]) = ‖a‖ * cmax ((g : ℍ[ℚ_[p]]) * u) := by rw [← hgu, cmax_smul]
    rw [hh] at e2
    nlinarith [cmax_nonneg ((g : ℍ[ℚ_[p]]) * u), norm_nonneg a]
  have ha2 : ‖a‖ ≤ 1 := by
    have h3 := cmax_mul_le (h : ℍ[ℚ_[p]]) w
    rw [hh, one_mul, hhw, cmax_smul, hg, mul_one] at h3
    exact h3.trans (mem_std_iff.mp hw)
  rw [← hgu, normSq_smul, map_mul, norm_mul, norm_mul, hNu, norm_pow,
    le_antisymm ha2 ha1]
  ring

/-- The basic step: if `p L ⊊ c L' ⊊ L` for normalised `L = g ℍ(ℤ_p)` and `L' = h ℍ(ℤ_p)`, then
`‖N(g)‖` and `‖N(h)‖` differ by the factor `p`. -/
private lemma norm_normSq_step {g h : ℍ[ℚ_[p]]ˣ} (hg : cmax (g : ℍ[ℚ_[p]]) = 1)
    (hh : cmax (h : ℍ[ℚ_[p]]) = 1) {c : ℚ_[p]}
    (h1 : (p : ℚ_[p]) • lattice (g : ℍ[ℚ_[p]]) ⊂ c • lattice (h : ℍ[ℚ_[p]]))
    (h2 : c • lattice (h : ℍ[ℚ_[p]]) ⊂ lattice (g : ℍ[ℚ_[p]])) :
    ‖normSq (h : ℍ[ℚ_[p]])‖ ≤ p * ‖normSq (g : ℍ[ℚ_[p]])‖ ∧
      ‖normSq (g : ℍ[ℚ_[p]])‖ ≤ p * ‖normSq (h : ℍ[ℚ_[p]])‖ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hp1 := one_lt_p (p := p)
  -- `c h = g m`
  obtain ⟨m, hm, hcm⟩ : ∃ m ∈ stdLattice p, (g : ℍ[ℚ_[p]]) * m = c • (h : ℍ[ℚ_[p]]) :=
    h2.subset (Set.smul_mem_smul_set (self_mem_lat _))
  -- `p g = c h n`
  obtain ⟨_, ⟨n, hn, rfl⟩, hpn'⟩ := h1.subset (Set.smul_mem_smul_set (self_mem_lat (g : ℍ[ℚ_[p]])))
  beta_reduce at hpn'
  have hmn : m * n = ((p : ℚ_[p]) : ℍ[ℚ_[p]]) := by
    apply (Units.mul_right_inj g).mp
    rw [← mul_assoc, hcm, mul_coe_eq_smul, ← hpn', smul_mul_assoc]
  -- `m` is not a unit of `ℍ(ℤ_p)`
  have hmlt : ‖normSq m‖ < 1 := by
    refine lt_of_le_of_ne ((PadicInt.mem_subring_iff p).mp (normSq_mem_std hm)) fun hN => ?_
    apply h2.ne
    rw [smul_lat, coe_mul_eq_smul, ← hcm, lat_mul, lat_eq_std hm hN]; rfl
  have hnlt : ‖normSq n‖ < 1 := by
    refine lt_of_le_of_ne ((PadicInt.mem_subring_iff p).mp (normSq_mem_std hn)) fun hN => ?_
    apply h1.ne
    rw [smul_lat, smul_lat, coe_mul_eq_smul, coe_mul_eq_smul, ← hpn', ← smul_mul_assoc, lat_mul,
      lat_eq_std hn hN]
    rfl
  have hprod : ‖normSq m‖ * ‖normSq n‖ = (p : ℝ)⁻¹ ^ 2 := by
    rw [← norm_mul, ← map_mul, hmn, normSq_coe, norm_pow, hpn]
  have hm1 := norm_le_inv_of_lt_one hmlt
  have hn1 := norm_le_inv_of_lt_one hnlt
  have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hNm : ‖normSq m‖ = (p : ℝ)⁻¹ := by
    refine le_antisymm hm1 ?_
    by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg (normSq m), norm_nonneg (normSq n)]
  -- the size of `c`
  have hc1 : ‖c‖ ≤ 1 := by
    have e1 : cmax (c • (h : ℍ[ℚ_[p]])) = ‖c‖ := by rw [cmax_smul, hh, mul_one]
    have := cmax_mul_le (g : ℍ[ℚ_[p]]) m
    rw [hcm, e1, hg, one_mul] at this
    exact this.trans (mem_std_iff.mp hm)
  have hc2 : (p : ℝ)⁻¹ ≤ ‖c‖ := by
    have e1 : cmax ((p : ℚ_[p]) • (g : ℍ[ℚ_[p]])) = (p : ℝ)⁻¹ := by rw [cmax_smul, hg, mul_one, hpn]
    have := cmax_mul_le (c • (h : ℍ[ℚ_[p]])) n
    rw [smul_mul_assoc, hpn', e1, cmax_smul, hh, mul_one] at this
    have hn' := mem_std_iff.mp hn
    nlinarith [norm_nonneg c, cmax_nonneg n]
  have key : ‖c‖ ^ 2 * ‖normSq (h : ℍ[ℚ_[p]])‖ = ‖normSq (g : ℍ[ℚ_[p]])‖ * (p : ℝ)⁻¹ := by
    rw [← hNm, ← norm_pow, ← norm_mul, ← norm_mul, ← normSq_smul, ← hcm, map_mul]
  have hpq : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  set A := ‖normSq (g : ℍ[ℚ_[p]])‖ with hAdef
  set B := ‖normSq (h : ℍ[ℚ_[p]])‖ with hBdef
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  rcases lt_or_eq_of_le hc1 with hlt | heq
  · have hcq : ‖c‖ = (p : ℝ)⁻¹ := le_antisymm (norm_le_inv_of_lt_one hlt) hc2
    rw [hcq] at key
    have hB' : B = p * A := by
      linear_combination (p : ℝ) ^ 2 * key + (-B * ((p : ℝ) * (p : ℝ)⁻¹ + 1) + (p : ℝ) * A) * hpq
    refine ⟨hB'.le, ?_⟩
    rw [hB']; nlinarith
  · rw [heq] at key
    have hB' : B = A * (p : ℝ)⁻¹ := by linear_combination key
    refine ⟨?_, ?_⟩
    · rw [hB']; nlinarith
    · have e : (p : ℝ) * (A * (p : ℝ)⁻¹) = A := by
        rw [show (p : ℝ) * (A * (p : ℝ)⁻¹) = A * ((p : ℝ) * (p : ℝ)⁻¹) by ring, hpq, mul_one]
      rw [hB', e]

/-! ### The graph of lattice classes -/

variable (p) in
/-- Serre's adjacency of lattice classes: some representatives `L` of `x` and `L'` of `y` satisfy
`p L ⊊ L' ⊊ L`. -/
def LatticeAdj (x y : Vertex p) : Prop :=
  ∃ g h : ℍ[ℚ_[p]]ˣ, (g : Vertex p) = x ∧ (h : Vertex p) = y ∧
    (p : ℚ_[p]) • lattice (g : ℍ[ℚ_[p]]) ⊂ lattice (h : ℍ[ℚ_[p]]) ∧
      lattice (h : ℍ[ℚ_[p]]) ⊂ lattice (g : ℍ[ℚ_[p]])

private lemma smul_ssubset {a : ℚ_[p]} (ha : a ≠ 0) {S T : Set ℍ[ℚ_[p]]} (h : S ⊂ T) :
    a • S ⊂ a • T :=
  (smul_right_injective ℍ[ℚ_[p]] ha).image_strictMono h

private lemma latticeAdj_irrefl (x : Vertex p) : ¬ LatticeAdj p x x := by
  rintro ⟨g, h, hg, hh, h1, h2⟩
  obtain ⟨e, he, hl⟩ := (vtx_eq_iff g h).mp (hg.trans hh.symm)
  rw [hl] at h1 h2
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hS : lattice (g : ℍ[ℚ_[p]]) = (1 : ℚ_[p]) • lattice (g : ℍ[ℚ_[p]]) := (one_smul _ _).symm
  have he1 : ‖e‖ ≤ 1 := by
    have := norm_le_of_smul_lat_subset g (a := 1) (b := e) (by rw [← hS]; exact h2.subset)
    rwa [norm_one] at this
  have he2 : ‖(p : ℚ_[p])‖ ≤ ‖e‖ := norm_le_of_smul_lat_subset g h1.subset
  rcases lt_or_eq_of_le he1 with hlt | heq
  · have := norm_le_inv_of_lt_one hlt
    apply h1.not_superset
    exact smul_lat_subset hp0 (by rw [hpn]; exact this) _
  · apply h2.not_superset
    intro z hz
    exact smul_lat_subset (b := 1) he (by rw [heq]; exact norm_one.le) (g : ℍ[ℚ_[p]])
      (by rwa [one_smul])

variable (p) in
/-- The graph on the lattice classes with Serre's adjacency. -/
def latticeGraph : SimpleGraph (Vertex p) where
  Adj x y := LatticeAdj p x y ∨ LatticeAdj p y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> exact latticeAdj_irrefl x h⟩

/-- Moving an adjacency to normalised representatives. -/
private lemma latticeAdj_norm {x y : Vertex p} (hxy : LatticeAdj p x y) {g₀ h₀ : ℍ[ℚ_[p]]ˣ}
    (hg₀ : (g₀ : Vertex p) = x) (hh₀ : (h₀ : Vertex p) = y) :
    ∃ c : ℚ_[p], (p : ℚ_[p]) • lattice (g₀ : ℍ[ℚ_[p]]) ⊂ c • lattice (h₀ : ℍ[ℚ_[p]]) ∧
      c • lattice (h₀ : ℍ[ℚ_[p]]) ⊂ lattice (g₀ : ℍ[ℚ_[p]]) := by
  obtain ⟨g, h, hg, hh, h1, h2⟩ := hxy
  obtain ⟨a, ha, hga⟩ := (vtx_eq_iff g g₀).mp (hg.trans hg₀.symm)
  obtain ⟨b, hb, hhb⟩ := (vtx_eq_iff h h₀).mp (hh.trans hh₀.symm)
  refine ⟨a * b⁻¹, ?_, ?_⟩
  · rw [hga, hhb, smul_smul (a * b⁻¹) b, mul_assoc, inv_mul_cancel₀ hb, mul_one, smul_comm]
    exact smul_ssubset ha h1
  · rw [hga, hhb, smul_smul (a * b⁻¹) b, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    exact smul_ssubset ha h2

/-- Along an edge the norm of a normalised representative changes by at most a factor `p`. -/
private lemma adj_norm_le {x y : Vertex p} (hxy : (latticeGraph p).Adj x y) {g h : ℍ[ℚ_[p]]ˣ}
    (hg : (g : Vertex p) = x) (hgc : cmax (g : ℍ[ℚ_[p]]) = 1) (hh : (h : Vertex p) = y)
    (hhc : cmax (h : ℍ[ℚ_[p]]) = 1) :
    ‖normSq (h : ℍ[ℚ_[p]])‖ ≤ p * ‖normSq (g : ℍ[ℚ_[p]])‖ := by
  rcases hxy with hxy | hxy
  · obtain ⟨c, h1, h2⟩ := latticeAdj_norm hxy hg hh
    exact (norm_normSq_step hgc hhc h1 h2).1
  · obtain ⟨c, h1, h2⟩ := latticeAdj_norm hxy hh hg
    exact (norm_normSq_step hhc hgc h1 h2).2

/-- Lower bound along walks. -/
private lemma norm_le_of_walk {x y : Vertex p} (w : (latticeGraph p).Walk x y) {g h : ℍ[ℚ_[p]]ˣ}
    (hg : (g : Vertex p) = x) (hgc : cmax (g : ℍ[ℚ_[p]]) = 1) (hh : (h : Vertex p) = y)
    (hhc : cmax (h : ℍ[ℚ_[p]]) = 1) :
    ‖normSq (h : ℍ[ℚ_[p]])‖ ≤ (p : ℝ) ^ w.length * ‖normSq (g : ℍ[ℚ_[p]])‖ := by
  induction w generalizing g with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, pow_zero, one_mul]
    exact (norm_normSq_eq_of_vtx_eq hgc hhc (hg.trans hh.symm)).le
  | @cons u z v hadj w ih =>
    obtain ⟨k, hk, hkc⟩ := exists_norm_rep z
    have h1 := ih (g := k) hk hkc hh
    have h2 := adj_norm_le hadj hg hgc hk hkc
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ w.length := by positivity
    nlinarith

/-- Left multiplication by a unit is an automorphism of the graph. -/
private lemma adj_smul {x y : Vertex p} (hxy : (latticeGraph p).Adj x y) (u : ℍ[ℚ_[p]]ˣ) :
    (latticeGraph p).Adj (u • x) (u • y) := by
  have key : ∀ {x y : Vertex p}, LatticeAdj p x y → LatticeAdj p (u • x) (u • y) := by
    rintro x y ⟨g, h, rfl, rfl, h1, h2⟩
    have inj : Function.Injective (fun z : ℍ[ℚ_[p]] => (u : ℍ[ℚ_[p]]) * z) :=
      fun a b e => (Units.mul_right_inj u).mp e
    refine ⟨u * g, u * h, rfl, rfl, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul, lat_mul, lat_mul, ← image_mul_smul]
      exact inj.image_strictMono h1
    · rw [Units.val_mul, Units.val_mul, lat_mul, lat_mul]
      exact inj.image_strictMono h2
  rcases hxy with h | h
  · exact Or.inl (key h)
  · exact Or.inr (key h)

private lemma actV_cls_eq_smul {z : ℍ[ℤ]} (hz : z ≠ 0) (v : Vertex p) :
    actV p (cls z) v = unitsQp p (Units.mk0 (toQ z) (toQ_eq_zero.not.mpr hz)) • v :=
  actV_clsQ _ v

/-- `v_p` is adjacent to `[π] v_p` when `N(π) = p`. -/
private lemma adj_vstd {π : ℍ[ℤ]} (hπ : normSq π = p) :
    (latticeGraph p).Adj (stdVertex p) (actV p (cls π) (stdVertex p)) := by
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hπ.symm)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hp1 := one_lt_p (p := p)
  obtain ⟨U0, hU0⟩ : ∃ U0 : ℍ[ℚ_[p]]ˣ,
      U0 = unitsQp p (Units.mk0 (toQ π) (toQ_eq_zero.not.mpr hπ0)) := ⟨_, rfl⟩
  have hval : (U0 : ℍ[ℚ_[p]]) = toQp p (toQ π) := by rw [hU0]; rfl
  have hstd : (U0 : ℍ[ℚ_[p]]) ∈ stdLattice p := by rw [hval]; exact toQ_mem_std π
  have hN : normSq (U0 : ℍ[ℚ_[p]]) = (p : ℚ_[p]) := by
    rw [hval, normSq_toQp_toQ, hπ, Int.cast_natCast]
  refine Or.inl ⟨1, U0, rfl, ?_, ?_, ?_⟩
  · rw [actV_cls_eq_smul hπ0, stdVertex, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, hU0]
  · rw [Units.val_one, lat_one, Set.ssubset_iff_subset_ne]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨star (U0 : ℍ[ℚ_[p]]) * z, std_mul (std_star hstd) hz, ?_⟩
      change (U0 : ℍ[ℚ_[p]]) * (star (U0 : ℍ[ℚ_[p]]) * z) = (p : ℚ_[p]) • z
      rw [← mul_assoc, self_mul_star, hN, coe_mul_eq_smul]
    · intro e
      have : (U0 : ℍ[ℚ_[p]]) ∈ (p : ℚ_[p]) • stdLattice p := by rw [e]; exact self_mem_lat _
      obtain ⟨w, hw, hpw⟩ := this
      have := congrArg (fun z => ‖normSq z‖) hpw
      simp only [normSq_smul, norm_mul, norm_pow, hpn, hN] at this
      have hw1 := (PadicInt.mem_subring_iff p).mp (normSq_mem_std hw)
      have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      nlinarith [norm_nonneg (normSq w)]
  · rw [Units.val_one, lat_one, Set.ssubset_iff_subset_ne]
    constructor
    · rintro _ ⟨z, hz, rfl⟩; exact std_mul hstd hz
    · intro e
      have : (1 : ℍ[ℚ_[p]]) ∈ lattice (U0 : ℍ[ℚ_[p]]) := by rw [e]; exact one_mem_std
      obtain ⟨w, hw, hpw⟩ := this
      have := congrArg (fun z => ‖normSq z‖) hpw
      simp only [map_mul, norm_mul, hN, hpn, map_one, norm_one] at this
      have hw1 := (PadicInt.mem_subring_iff p).mp (normSq_mem_std hw)
      have hq0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      nlinarith [mul_le_mul_of_nonneg_left hw1 hq0.le]

private lemma primitive_of_mul_right {y π : ℍ[ℤ]} (h : Primitive (y * π)) : Primitive y := by
  rw [primitive_iff] at h ⊢
  rintro ℓ hℓ ⟨d0, d1, d2, d3⟩
  obtain ⟨w, rfl⟩ := exists_smul_of_dvd d0 d1 d2 d3
  apply h ℓ hℓ
  rw [smul_mul_assoc]
  simp

/-- Upper bound: a path of length `v_p(N(q))` from `v_p` to `[q] v_p`. -/
private lemma exists_walk (n : ℕ) :
    ∀ q : ℍ[ℤ], Primitive q → padicValInt p (normSq q) = n →
      ∃ w : (latticeGraph p).Walk (stdVertex p) (actV p (cls q) (stdVertex p)), w.length = n := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
    intro q hq hv
    have hN0 : normSq q ≠ 0 := normSq_ne_zero.mpr (primitive_ne_zero hq)
    have hnd : ¬ (p : ℤ) ∣ normSq q := by
      intro hd
      have := (padicValInt_dvd_iff (p := p) 1 (normSq q)).mp (by rw [pow_one]; exact hd)
      omega
    rw [(actV_cls_stdVertex_iff hq).mpr hnd]
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro q hq hv
    have hN0 : normSq q ≠ 0 := normSq_ne_zero.mpr (primitive_ne_zero hq)
    have hd : (p : ℤ) ∣ normSq q := by
      have := (padicValInt_dvd_iff (p := p) 1 (normSq q)).mpr (Or.inr (by omega))
      rwa [pow_one] at this
    obtain ⟨y, π, hπ, rfl⟩ := (prime_dvd_normSq_iff hp q).mp hd
    have hy := primitive_of_mul_right hq
    have hπ0 : π ≠ 0 := by
      rintro rfl; rw [map_zero] at hπ; exact hp.ne_zero (by exact_mod_cast hπ.symm)
    have hvy : padicValInt p (normSq y) = n := by
      rw [map_mul, hπ, padicValInt_mul_eq_succ _ (normSq_ne_zero.mpr (primitive_ne_zero hy))] at hv
      omega
    obtain ⟨w, hw⟩ := ih y hy hvy
    have hadj := adj_smul (adj_vstd hπ)
      (unitsQp p (Units.mk0 (toQ y) (toQ_eq_zero.not.mpr (primitive_ne_zero hy))))
    rw [← actV_cls_eq_smul (primitive_ne_zero hy), ← actV_cls_eq_smul (primitive_ne_zero hy),
      ← actV_mul,
      ← cls_mul (primitive_ne_zero hy) hπ0] at hadj
    exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩

private lemma cmax_toQp_primitive {q : ℍ[ℤ]} (hq : Primitive q) : cmax (toQp p (toQ q)) = 1 := by
  refine le_antisymm (mem_std_iff.mp (toQ_mem_std q)) ?_
  by_contra hlt; push Not at hlt
  apply (primitive_iff q).mp hq p Fact.out
  rw [toQp_toQ] at hlt
  have k : ∀ x : ℤ, ‖(x : ℚ_[p])‖ < 1 → (p : ℤ) ∣ x :=
    fun x hx => Padic.norm_intCast_lt_one_iff.mp hx
  exact ⟨k _ ((re_le _).trans_lt hlt), k _ ((imI_le _).trans_lt hlt),
    k _ ((imJ_le _).trans_lt hlt), k _ ((imK_le _).trans_lt hlt)⟩

/-- Lower and upper bound together. -/
private theorem dist_eq {q : ℍ[ℤ]} (hq : Primitive q) :
    (latticeGraph p).dist (stdVertex p) (actV p (cls q) (stdVertex p)) =
      padicValInt p (normSq q) := by
  obtain ⟨w, hw⟩ := exists_walk (p := p) _ q hq rfl
  refine le_antisymm (by rw [← hw]; exact SimpleGraph.dist_le w) ?_
  obtain ⟨w', hw'⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨w⟩
  have hq0 : toQ q ≠ 0 := toQ_eq_zero.not.mpr (primitive_ne_zero hq)
  have key := norm_le_of_walk w'.reverse (g := unitsQp p (Units.mk0 (toQ q) hq0)) (h := 1)
    (by rw [actV_cls_eq_smul (primitive_ne_zero hq), stdVertex, MulAction.Quotient.smul_coe,
        smul_eq_mul, mul_one])
    (cmax_toQp_primitive hq) rfl (by rw [Units.val_one]; simp [cmax])
  rw [SimpleGraph.Walk.length_reverse, hw', Units.val_one, map_one, norm_one] at key
  have hval : ((unitsQp p (Units.mk0 (toQ q) hq0) : ℍ[ℚ_[p]]ˣ) : ℍ[ℚ_[p]]) = toQp p (toQ q) := rfl
  have hN0 : ((normSq q : ℤ) : ℚ_[p]) ≠ 0 := by
      exact_mod_cast normSq_ne_zero.mpr (primitive_ne_zero hq)
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans (one_lt_p (p := p))).ne'
  rw [hval, normSq_toQp_toQ, Padic.norm_eq_zpow_neg_valuation hN0, Padic.valuation_intCast,
    ← zpow_natCast, ← zpow_add₀ hp0] at key
  have := (one_le_zpow_iff_right₀ (one_lt_p (p := p))).mp key
  omega

/-! ### Approximation by rational quaternions -/

private lemma cmax_star (z : ℍ[ℚ_[p]]) : cmax (star z) = cmax z := by
  simp [cmax, norm_neg]

private lemma cmax_neg (z : ℍ[ℚ_[p]]) : cmax (-z) = cmax z := by
  simp [cmax, norm_neg]

private lemma norm_normSq_le (z : ℍ[ℚ_[p]]) : ‖normSq z‖ ≤ cmax z ^ 2 := by
  have h := cmax_mul_le z (star z)
  rw [self_mul_star, cmax_coe, cmax_star] at h
  rw [sq]; exact h

private lemma norm_one_add_eq_one {t : ℚ_[p]} (ht : ‖t‖ < 1) : ‖1 + t‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ht.ne'),
    norm_one, max_eq_left ht.le]

/-- A quaternion `1 + y` with `max ‖yᵢ‖ < 1` lies in `ℍ(ℤ_p)` and has unit norm. -/
private lemma one_add_mem {y : ℍ[ℚ_[p]]} (hy : cmax y < 1) :
    1 + y ∈ stdLattice p ∧ ‖normSq (1 + y)‖ = 1 := by
  have h0 := (re_le y).trans_lt hy
  have h1 := (imI_le y).trans_lt hy
  have h2 := (imJ_le y).trans_lt hy
  have h3 := (imK_le y).trans_lt hy
  refine ⟨mem_std_iff.mpr (cmax_le_iff.mpr ⟨?_, ?_, ?_, ?_⟩), ?_⟩
  · simp only [re_add, re_one]
    exact na_add norm_one.le h0.le
  · simp only [imI_add, imI_one, zero_add]; exact h1.le
  · simp only [imJ_add, imJ_one, zero_add]; exact h2.le
  · simp only [imK_add, imK_one, zero_add]; exact h3.le
  · have ht : normSq (1 + y) =
        1 + (2 * y.re + (y.re * y.re + y.imI * y.imI + y.imJ * y.imJ + y.imK * y.imK)) := by
      rw [normSq_def']
      simp only [re_add, imI_add, imJ_add, imK_add, re_one, imI_one, imJ_one, imK_one, zero_add]
      ring
    rw [ht]
    apply norm_one_add_eq_one
    have hc := cmax_nonneg y
    have h2n : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 2
    have hB : ‖2 * y.re + (y.re * y.re + y.imI * y.imI + y.imJ * y.imJ + y.imK * y.imK)‖ ≤
        cmax y := by
      have k : ∀ x : ℚ_[p], ‖x‖ ≤ cmax y → ‖x * x‖ ≤ cmax y := fun x hx => by
        rw [norm_mul]; nlinarith [norm_nonneg x]
      refine na_add ?_ (na_add (na_add (na_add (k _ (re_le y)) (k _ (imI_le y)))
        (k _ (imJ_le y))) (k _ (imK_le y)))
      rw [norm_mul]; nlinarith [norm_nonneg (2 : ℚ_[p]), norm_nonneg y.re, re_le y]
    exact hB.trans_lt hy

/-- Every lattice class is `[Z] v_p` for a rational quaternion `Z`. -/
private lemma exists_rat_vertex (x : Vertex p) :
    ∃ Z : ℍ[ℚ], ∃ hZ : Z ≠ 0, unitsQp p (Units.mk0 Z hZ) • stdVertex p = x := by
  obtain ⟨g, rfl, hg⟩ := exists_norm_rep x
  have hN0 : normSq (g : ℍ[ℚ_[p]]) ≠ 0 := normSq_unit_ne_zero g
  have hν : 0 < ‖normSq (g : ℍ[ℚ_[p]])‖ := norm_pos_iff.mpr hN0
  have hν1 : ‖normSq (g : ℍ[ℚ_[p]])‖ ≤ 1 := by
    have := norm_normSq_le (g : ℍ[ℚ_[p]]); rwa [hg, one_pow] at this
  obtain ⟨r0, h0⟩ := Padic.rat_dense p (g : ℍ[ℚ_[p]]).re hν
  obtain ⟨r1, h1⟩ := Padic.rat_dense p (g : ℍ[ℚ_[p]]).imI hν
  obtain ⟨r2, h2⟩ := Padic.rat_dense p (g : ℍ[ℚ_[p]]).imJ hν
  obtain ⟨r3, h3⟩ := Padic.rat_dense p (g : ℍ[ℚ_[p]]).imK hν
  set Z : ℍ[ℚ] := ⟨r0, r1, r2, r3⟩ with hZdef
  set D : ℍ[ℚ_[p]] := toQp p Z - (g : ℍ[ℚ_[p]]) with hDdef
  have hD : cmax D < ‖normSq (g : ℍ[ℚ_[p]])‖ := by
    have e0 : D.re = (r0 : ℚ_[p]) - (g : ℍ[ℚ_[p]]).re := by rw [hDdef, re_sub]; rfl
    have e1 : D.imI = (r1 : ℚ_[p]) - (g : ℍ[ℚ_[p]]).imI := by rw [hDdef, imI_sub]; rfl
    have e2 : D.imJ = (r2 : ℚ_[p]) - (g : ℍ[ℚ_[p]]).imJ := by rw [hDdef, imJ_sub]; rfl
    have e3 : D.imK = (r3 : ℚ_[p]) - (g : ℍ[ℚ_[p]]).imK := by rw [hDdef, imK_sub]; rfl
    simp only [cmax, max_lt_iff]
    rw [e0, e1, e2, e3, norm_sub_rev, norm_sub_rev (r1 : ℚ_[p]), norm_sub_rev (r2 : ℚ_[p]),
      norm_sub_rev (r3 : ℚ_[p])]
    exact ⟨⟨h0, h1⟩, h2, h3⟩
  have hZ : Z ≠ 0 := by
    intro hZ0
    have e : toQp p Z = 0 := by rw [hZ0]; ext <;> simp [toQp]
    rw [hDdef, e, zero_sub, cmax_neg, hg] at hD
    linarith
  refine ⟨Z, hZ, ?_⟩
  set U := unitsQp p (Units.mk0 Z hZ) with hU
  have hUv : (U : ℍ[ℚ_[p]]) = (g : ℍ[ℚ_[p]]) + D := by
    rw [hDdef]; change toQp p Z = _; abel
  set y : ℍ[ℚ_[p]] := (normSq (g : ℍ[ℚ_[p]]))⁻¹ • (star (g : ℍ[ℚ_[p]]) * D) with hydef
  have hy : cmax y < 1 := by
    rw [hydef, cmax_smul, norm_inv]
    have := cmax_mul_le (star (g : ℍ[ℚ_[p]])) D
    rw [cmax_star, hg, one_mul] at this
    calc ‖normSq (g : ℍ[ℚ_[p]])‖⁻¹ * cmax (star (g : ℍ[ℚ_[p]]) * D)
        ≤ ‖normSq (g : ℍ[ℚ_[p]])‖⁻¹ * cmax D := by gcongr
      _ < ‖normSq (g : ℍ[ℚ_[p]])‖⁻¹ * ‖normSq (g : ℍ[ℚ_[p]])‖ :=
          mul_lt_mul_of_pos_left hD (inv_pos.mpr hν)
      _ = 1 := inv_mul_cancel₀ hν.ne'
  obtain ⟨hstd, hN1⟩ := one_add_mem hy
  have hW : ((g⁻¹ * U : ℍ[ℚ_[p]]ˣ) : ℍ[ℚ_[p]]) = 1 + y := by
    apply (Units.mul_right_inj g).mp
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, hUv, mul_add, mul_one, hydef,
      mul_smul_comm, ← mul_assoc, self_mul_star, coe_mul_eq_smul, smul_smul, inv_mul_cancel₀ hN0,
      one_smul]
  rw [stdVertex, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  symm
  rw [QuotientGroup.eq, mem_stab_iff]
  exact ⟨1, one_ne_zero, by rw [hW, lat_eq_std hstd hN1, one_smul]⟩

/-- Every lattice class is `[z] v_p` for a primitive integer quaternion `z`. -/
private lemma exists_primitive_vertex (x : Vertex p) :
    ∃ z : ℍ[ℤ], Primitive z ∧ actV p (cls z) (stdVertex p) = x := by
  obtain ⟨Z, hZ, hx⟩ := exists_rat_vertex x
  obtain ⟨z, hz, c, hc, rfl⟩ := exists_primitive Z hZ
  refine ⟨z, hz, ?_⟩
  rw [← hx, cls, ← clsQ_smul hc, actV_clsQ hZ]

/-- **The distance formula.**  Let `p` be a prime.  The graph of quaternion lattice classes over
`ℚ_p` is connected, and for every primitive integer quaternion `q` the distance from the class
of `ℍ(ℤ_p)` to the class of `q ℍ(ℤ_p)` is the exponent of `p` in the norm of `q`. -/
theorem connected_and_dist :
    (latticeGraph p).Connected ∧ ∀ q : ℍ[ℤ], Primitive q →
      (latticeGraph p).dist (stdVertex p) (actV p (cls q) (stdVertex p)) =
        padicValInt p (normSq q) := by
  refine ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨stdVertex p, fun x => ?_⟩,
    fun q hq => dist_eq hq⟩
  obtain ⟨z, hz, rfl⟩ := exists_primitive_vertex x
  obtain ⟨w, -⟩ := exists_walk (p := p) _ z hz rfl
  exact ⟨w⟩

end Graph

end

end D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
