/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedEuclideanTemplates
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Euclidean pinned templates and normalized gains. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.Elimination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! Omega original.

# Euclidean templates with two successive clique attachments

The old labels are partitioned into two groups. The first fresh vertex sees every
old label; the second sees the second group and the first fresh vertex.
The scalar certificate records the strict excess of the balanced flow over the
Euclidean Jung threshold. A coordinate simplex is realized in the Euclidean
space of the stated dimension.
-/

open scoped BigOperators InnerProductSpace
open SimpleGraph.ChordalResidualExtension

namespace SimpleGraph.PinnedEuclidean

inductive Vertex (m n : ℕ)
  | a : Fin m → Vertex m n
  | b : Fin n → Vertex m n
  | p : Vertex m n
  | q : Vertex m n
  deriving DecidableEq, Fintype

namespace Vertex

def old {m n : ℕ} : Vertex m n → Prop
  | .a _ | .b _ => True
  | .p | .q => False

def compatible {m n : ℕ} : Vertex m n → Vertex m n → Prop
  | .a _, .q | .q, .a _ => False
  | _, _ => True

def tag {m n : ℕ} : Vertex m n → ℕ
  | .a _ => 0
  | .b _ => 1
  | .p => 2
  | .q => 3

def rank {m n : ℕ} : Vertex m n → ℕ
  | .q => 0
  | .p => 1
  | .a i => 2 + i.val
  | .b j => 2 + m + j.val

end Vertex

def graph (m n : ℕ) : SimpleGraph (Vertex m n) where
  Adj u v := u ≠ v ∧ Vertex.compatible u v
  symm := ⟨by
    intro u v huv
    refine ⟨huv.1.symm, ?_⟩
    cases u <;> cases v <;> simpa [Vertex.compatible] using huv.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {m n : ℕ} : DecidableRel (graph m n).Adj := by
  intro u v
  cases u <;> cases v <;> simp [graph, Vertex.compatible] <;> infer_instance

theorem graph_isPEO (m n : ℕ) : (graph m n).IsPEO Vertex.rank := by
  constructor
  · intro u v huv
    cases u <;> cases v <;> simp_all [Vertex.rank, Fin.ext_iff]
    all_goals omega
  · intro v u hu w hw huw
    change Vertex.rank v < Vertex.rank u ∧ (v ≠ u ∧ Vertex.compatible v u) at hu
    change Vertex.rank v < Vertex.rank w ∧ (v ≠ w ∧ Vertex.compatible v w) at hw
    change u ≠ w ∧ Vertex.compatible u w
    refine ⟨huw, ?_⟩
    cases v <;> cases u <;> cases w <;>
      simp_all [Vertex.rank, Vertex.compatible]
    all_goals omega

theorem graph_isChordal (m n : ℕ) : (graph m n).IsChordal :=
  PinnedElimination.isChordal_of_isPEO (graph_isPEO m n)

def vertexEquiv (m n : ℕ) : Vertex m n ≃ ((Fin m ⊕ Fin n) ⊕ Bool) where
  toFun
    | .a i => .inl (.inl i)
    | .b j => .inl (.inr j)
    | .p => .inr false
    | .q => .inr true
  invFun
    | .inl (.inl i) => .a i
    | .inl (.inr j) => .b j
    | .inr false => .p
    | .inr true => .q
  left_inv := by intro v; cases v <;> rfl
  right_inv := by
    intro v
    cases v with
    | inl u => cases u <;> rfl
    | inr b => cases b <;> rfl

theorem sum_vertex {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (f : Vertex m n → A) :
    (∑ v, f v) = (∑ i, f (.a i)) + (∑ j, f (.b j)) + f .p + f .q := by
  calc
    _ = ∑ v : (Fin m ⊕ Fin n) ⊕ Bool, f ((vertexEquiv m n).symm v) :=
      ((vertexEquiv m n).symm.sum_comp f).symm
    _ = _ := by simp [vertexEquiv, Fintype.sum_sum_type, add_assoc, add_comm, add_left_comm]


section Sites

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n : ℕ}

noncomputable def gain (x : Fin m → E) (y z : Fin n → E) :
    Vertex m n → Vertex m n → E
  | .a i, .a j => (1 / 2 : ℝ) • (x i - x j)
  | .a i, .b j => (1 / 2 : ℝ) • (x i - y j)
  | .b j, .a i => -(1 / 2 : ℝ) • (x i - y j)
  | .b i, .b j => (1 / 2 : ℝ) • (z i - z j)
  | .a i, .p => x i
  | .p, .a i => -x i
  | .b i, .p => y i
  | .p, .b i => -y i
  | .b i, .q => z i
  | .q, .b i => -z i
  | _, _ => 0

theorem gain_skew (x : Fin m → E) (y z : Fin n → E) : Skew (gain x y z) := by
  intro u v
  cases u <;> cases v <;> simp [gain] <;> module

/-- The five geometric conditions on the three lists of sites. -/
structure SiteBounds (x : Fin m → E) (y z : Fin n → E) : Prop where
  x_diameter : ∀ i j, ‖x i - x j‖ ≤ 2
  z_diameter : ∀ i j, ‖z i - z j‖ ≤ 2
  cross : ∀ i j, ‖x i - y j‖ ≤ 2
  gap : ∀ j, ‖z j - y j‖ ≤ 1
  b_curl : ∀ i j, ‖(y i - y j) - (1 / 2 : ℝ) • (z i - z j)‖ ≤ 1

private theorem norm_half_le {v : E} (h : ‖v‖ ≤ 2) :
    ‖(1 / 2 : ℝ) • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private theorem norm_reverse_half_le {v : E} (h : ‖v‖ ≤ 2) :
    ‖-(1 / 2 : ℝ) • v‖ ≤ 1 := by
  simpa only [neg_smul, norm_neg] using norm_half_le h

theorem old_edge_cap {x : Fin m → E} {y z : Fin n → E}
    (h : SiteBounds x y z) (u v : Vertex m n) (hu : u.old) (hv : v.old) :
    ‖gain x y z u v‖ ≤ 1 := by
  cases u <;> cases v <;> simp_all only [Vertex.old, gain]
  · exact norm_half_le (h.x_diameter _ _)
  · exact norm_half_le (h.cross _ _)
  · exact norm_reverse_half_le (h.cross _ _)
  · exact norm_half_le (h.z_diameter _ _)

private theorem sorted_triangle_cap {x : Fin m → E} {y z : Fin n → E}
    (h : SiteBounds x y z) (u v w : Vertex m n)
    (huv : u.tag ≤ v.tag) (hvw : v.tag ≤ w.tag)
    (ht : Triangle (graph m n) u v w) :
    ‖holonomy (gain x y z) u v w‖ ≤ 1 := by
  cases u <;> cases v <;> cases w
  all_goals simp_all only [Vertex.tag, Vertex.compatible, Triangle, graph,
    not_false_eq_true, and_true, and_false, false_and, true_and, ne_eq, not_true_eq_false]
  all_goals try omega
  case a.a.a i j k =>
    have he : holonomy (gain x y z) (.a i) (.a j) (.a k) = 0 := by
      simp only [holonomy, gain]; module
    rw [he]; simp
  case a.a.b i j k =>
    have he : holonomy (gain x y z) (.a i) (.a j) (.b k) = 0 := by
      simp only [holonomy, gain]; module
    rw [he]; simp
  case a.b.b i j k =>
    have he : holonomy (gain x y z) (.a i) (.b j) (.b k) =
        (1 / 2 : ℝ) • ((z j - y j) - (z k - y k)) := by
      simp only [holonomy, gain]; module
    rw [he]
    apply norm_half_le
    calc
      _ ≤ ‖z j - y j‖ + ‖z k - y k‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [h.gap j, h.gap k]
  case b.b.b i j k =>
    have he : holonomy (gain x y z) (.b i) (.b j) (.b k) = 0 := by
      simp only [holonomy, gain]; module
    rw [he]; simp
  case a.a.p i j =>
    have he : holonomy (gain x y z) (.a i) (.a j) .p =
        -(1 / 2 : ℝ) • (x i - x j) := by
      simp only [holonomy, gain]; module
    rw [he]; exact norm_reverse_half_le (h.x_diameter _ _)
  case a.b.p i j =>
    have he : holonomy (gain x y z) (.a i) (.b j) .p =
        -(1 / 2 : ℝ) • (x i - y j) := by
      simp only [holonomy, gain]; module
    rw [he]; exact norm_reverse_half_le (h.cross _ _)
  case b.b.p i j =>
    have he : holonomy (gain x y z) (.b i) (.b j) .p =
        -((y i - y j) - (1 / 2 : ℝ) • (z i - z j)) := by
      simp only [holonomy, gain]; module
    rw [he, norm_neg]; exact h.b_curl _ _
  case b.b.q i j =>
    have he : holonomy (gain x y z) (.b i) (.b j) .q =
        -(1 / 2 : ℝ) • (z i - z j) := by
      simp only [holonomy, gain]; module
    rw [he]; exact norm_reverse_half_le (h.z_diameter _ _)
  case b.p.q i =>
    change ‖y i + 0 - z i‖ ≤ 1
    simpa only [add_zero, norm_sub_rev] using h.gap i

/-- A sorted-triple check suffices for all orientations of a skew gain. -/
theorem triangle_cap_of_sorted {V : Type*} (g : V → V → E) (hg : Skew g)
    (rank : V → ℕ) (G : SimpleGraph V)
    (h : ∀ u v w, rank u ≤ rank v → rank v ≤ rank w →
      Triangle G u v w → ‖holonomy g u v w‖ ≤ 1) :
    ∀ u v w, Triangle G u v w → ‖holonomy g u v w‖ ≤ 1 := by
  have hs (u v w : V) : ‖holonomy g v u w‖ = ‖holonomy g u v w‖ := by
    have he : holonomy g v u w = -holonomy g u v w := by
      simp only [holonomy]; rw [hg u v]; abel
    rw [he, norm_neg]
  have hr (u v w : V) : ‖holonomy g v w u‖ = ‖holonomy g u v w‖ := by
    rw [holonomy_rotate g hg]
  intro u v w ht
  have huv := ht.1
  have hvw := ht.2.1
  have huw := ht.2.2
  by_cases hab : rank u ≤ rank v
  · by_cases hbc : rank v ≤ rank w
    · exact h u v w hab hbc ht
    · by_cases hac : rank u ≤ rank w
      · have H := h u w v hac (by omega) ⟨huw, hvw.symm, huv⟩
        rw [hr v u w, hs u v w] at H
        exact H
      · have H := h w u v (by omega) hab ⟨huw.symm, huv, hvw.symm⟩
        rw [← hr w u v] at H
        exact H
  · by_cases hac : rank u ≤ rank w
    · have H := h v u w (by omega) hac ⟨huv.symm, huw, hvw⟩
      rw [hs] at H
      exact H
    · by_cases hbc : rank v ≤ rank w
      · have H := h v w u hbc (by omega) ⟨hvw, huw.symm, huv.symm⟩
        rw [hr] at H
        exact H
      · have H := h w v u (by omega) (by omega) ⟨hvw.symm, huv.symm, huw.symm⟩
        rw [← hs w v u, hr] at H
        exact H

theorem triangle_cap {x : Fin m → E} {y z : Fin n → E}
    (h : SiteBounds x y z) :
    ∀ u v w, Triangle (graph m n) u v w →
      ‖holonomy (gain x y z) u v w‖ ≤ 1 :=
  triangle_cap_of_sorted _ (gain_skew x y z) Vertex.tag _ (sorted_triangle_cap h)

end Sites

section Scalar

/-- A positive flow excess survives a sufficiently small copying correction. -/
theorem exists_positive_correction {N M r : ℝ} (hr : 0 ≤ r)
    (h : r * M < N) :
    ∃ b : ℝ, 0 < b ∧ N - b > r * (M + b) := by
  let b := (N - r * M) / (2 * (1 + r))
  have hd : 0 < 2 * (1 + r) := by positivity
  have hb : 0 < b := div_pos (by linarith) hd
  refine ⟨b, hb, ?_⟩
  have he : b * (2 * (1 + r)) = N - r * M :=
    div_mul_cancel₀ _ hd.ne'
  nlinarith

/-- The balanced second attachment is strictly more expensive than radius r. -/
theorem balanced_flow_excess {h r a t z : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    (ha : 0 < a) (hat : a < t) (hcircle : h + a ^ 2 = r ^ 2)
    (ht : z - r = t) :
    let M := t * r / a + Real.sqrt (h + t ^ 2) + t
    let N := t * r ^ 2 / a + h + t * z
    0 < M ∧ r * M < N := by
  dsimp
  have ht₀ : 0 < t := ha.trans hat
  have hq₀ : 0 ≤ Real.sqrt (h + t ^ 2) := Real.sqrt_nonneg _
  have hq : (Real.sqrt (h + t ^ 2)) ^ 2 = h + t ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hqr : r < Real.sqrt (h + t ^ 2) := by
    have hp : 0 < (t - a) * (t + a) := mul_pos (by linarith) (by linarith)
    by_contra hn
    have hle : Real.sqrt (h + t ^ 2) ≤ r := le_of_not_gt hn
    have hm : 0 ≤ (r - Real.sqrt (h + t ^ 2)) *
        (r + Real.sqrt (h + t ^ 2)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hex : 0 < Real.sqrt (h + t ^ 2) * (Real.sqrt (h + t ^ 2) - r) :=
    mul_pos (hr.trans hqr) (sub_pos.mpr hqr)
  have halg :
      (t * r ^ 2 / a + h + t * z) -
        r * (t * r / a + Real.sqrt (h + t ^ 2) + t) =
      Real.sqrt (h + t ^ 2) * (Real.sqrt (h + t ^ 2) - r) := by
    calc
      _ = h + t * (z - r) - r * Real.sqrt (h + t ^ 2) := by ring
      _ = h + t ^ 2 - r * Real.sqrt (h + t ^ 2) := by rw [ht]; ring
      _ = _ := by nlinarith [hq]
  constructor
  · positivity
  · linarith

noncomputable def ell (u : ℝ) : ℝ := 1 / (1 + u)
noncomputable def transverse (u : ℝ) : ℝ := 2 * (1 - u)
noncomputable def radius (u : ℝ) : ℝ := Real.sqrt 2 * Real.sqrt (ell u)
noncomputable def axial (u : ℝ) : ℝ := radius u * u
noncomputable def secondAxis (u : ℝ) : ℝ :=
  (17 / 10 + (7 / 10) * u) * Real.sqrt (ell u)
noncomputable def offset (u : ℝ) : ℝ := secondAxis u - radius u
noncomputable def mass (u : ℝ) : ℝ :=
  offset u * radius u / axial u +
    Real.sqrt (transverse u + offset u ^ 2) + offset u
noncomputable def pairing (u : ℝ) : ℝ :=
  offset u * radius u ^ 2 / axial u + transverse u + offset u * secondAxis u

/-- Algebraic conditions used by the Euclidean two-attachment construction. -/
structure ScalarCertificate (u : ℝ) : Prop where
  radius_pos : 0 < radius u
  axial_pos : 0 < axial u
  offset_gt_axial : axial u < offset u
  transverse_pos : 0 < transverse u
  pythagoras : transverse u + axial u ^ 2 = radius u ^ 2
  apex_cross : (Real.sqrt 2 - 1) ^ 2 * ell u + transverse u / 4 ≤ 4
  facet_cross : (1 + Real.sqrt 2 * u) ^ 2 * ell u + 5 / 2 - u / 2 ≤ 4
  site_gap : ((7 / 10) * (1 + u)) ^ 2 * ell u + transverse u / 4 ≤ 1
  mass_pos : 0 < mass u
  strict_excess : radius u * mass u < pairing u

theorem scalar_certificate {u : ℝ} (hu : 0 < u) (hu₃ : u ≤ 1 / 3) :
    ScalarCertificate u := by
  have hd : 0 < 1 + u := by linarith
  have hl₀ : 0 < ell u := by unfold ell; positivity
  have hl₁ : ell u ≤ 1 := by
    unfold ell
    exact (div_le_one hd).mpr (by linarith)
  have hel : ell u * (1 + u) = 1 := by
    unfold ell; exact div_mul_cancel₀ _ hd.ne'
  have hc₀ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc₁ : 1 < Real.sqrt 2 := by nlinarith
  have hc₂ : Real.sqrt 2 < 17 / 12 := by nlinarith
  have hc₃ : Real.sqrt 2 < 29 / 20 := by nlinarith
  have hs₀ : 0 < Real.sqrt (ell u) := Real.sqrt_pos.mpr hl₀
  have hs : (Real.sqrt (ell u)) ^ 2 = ell u := Real.sq_sqrt hl₀.le
  have hr₀ : 0 < radius u := mul_pos hc₀ hs₀
  have hr : radius u ^ 2 = 2 * ell u := by
    simp only [radius, mul_pow, hc, hs]
  have ha₀ : 0 < axial u := mul_pos hr₀ hu
  have hh₀ : 0 < transverse u := by unfold transverse; linarith
  have hat : axial u < offset u := by
    have hcu : (Real.sqrt 2 - 7 / 10) * (1 + u) < 1 := by
      have hm := mul_lt_mul_of_pos_right (sub_lt_sub_right hc₃ (7 / 10)) hd
      nlinarith
    have hx : Real.sqrt 2 * u <
        (17 / 10 + (7 / 10) * u) - Real.sqrt 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hx hs₀
    simpa only [axial, offset, secondAxis, radius] using
      (show Real.sqrt 2 * Real.sqrt (ell u) * u <
        (17 / 10 + (7 / 10) * u) * Real.sqrt (ell u) -
          Real.sqrt 2 * Real.sqrt (ell u) by nlinarith)
  have hpy : transverse u + axial u ^ 2 = radius u ^ 2 := by
    rw [axial, mul_pow, hr]
    unfold transverse
    have hel' := congrArg (fun v : ℝ => v * (1 - u)) hel
    nlinarith [hel']
  have hapex : (Real.sqrt 2 - 1) ^ 2 * ell u + transverse u / 4 ≤ 4 := by
    have hv₀ : 0 ≤ (Real.sqrt 2 - 1) ^ 2 := sq_nonneg _
    have hv₁ : (Real.sqrt 2 - 1) ^ 2 ≤ 1 := by nlinarith
    have hm := mul_le_mul hv₁ hl₁ hl₀.le (by norm_num : (0 : ℝ) ≤ 1)
    unfold transverse
    nlinarith
  have hfacet : (1 + Real.sqrt 2 * u) ^ 2 * ell u + 5 / 2 - u / 2 ≤ 4 := by
    have hu₂ : u ^ 2 ≤ u / 3 := by nlinarith
    have hcu := mul_le_mul_of_nonneg_right hc₂.le hu.le
    have hpoly : 0 ≤ 1 / 2 + (2 - 2 * Real.sqrt 2) * u - (3 / 2) * u ^ 2 := by
      nlinarith
    apply (mul_le_mul_iff_left₀ hd).mp
    have heq : (1 + u) *
        ((1 + Real.sqrt 2 * u) ^ 2 * ell u + 5 / 2 - u / 2) =
        (1 + Real.sqrt 2 * u) ^ 2 + (1 + u) * (5 / 2 - u / 2) := by
      calc
        _ = (1 + Real.sqrt 2 * u) ^ 2 * (ell u * (1 + u)) +
            (1 + u) * (5 / 2 - u / 2) := by ring
        _ = _ := by rw [hel]; ring
    rw [mul_comm _ (1 + u), heq]
    have hcu₂ : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by rw [mul_pow, hc]
    nlinarith [hcu₂]
  have hgap : ((7 / 10) * (1 + u)) ^ 2 * ell u + transverse u / 4 ≤ 1 := by
    have heq : ((7 / 10) * (1 + u)) ^ 2 * ell u =
        (49 / 100) * (1 + u) := by
      calc
        _ = (49 / 100) * (1 + u) * (ell u * (1 + u)) := by ring
        _ = _ := by rw [hel]; ring
    rw [heq]
    unfold transverse
    linarith
  have hex := balanced_flow_excess hh₀.le hr₀ ha₀ hat hpy
    (show secondAxis u - radius u = offset u from rfl)
  exact ⟨hr₀, ha₀, hat, hh₀, hpy, hapex, hfacet, hgap, hex.1, hex.2⟩

/-- All dimensions at least three have the same strict scalar certificate. -/
theorem all_dimensions_scalar (d : ℕ) (hd : 3 ≤ d) :
    ScalarCertificate (1 / (d : ℝ)) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply scalar_certificate
  · positivity
  · exact (div_le_div_iff₀ (by positivity : (0 : ℝ) < d) (by norm_num)).mpr (by linarith)

/-- The scalar radius is exactly twice the d-dimensional Euclidean Jung constant. -/
theorem radius_dimension (d : ℕ) (hd : 0 < d) :
    radius (1 / (d : ℝ)) = Real.sqrt (2 * d / (d + 1)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : ell (1 / (d : ℝ)) = (d : ℝ) / (d + 1) := by
    unfold ell
    field_simp
    <;> ring
  rw [radius, he, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end Scalar

section CoordinateSimplex

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

noncomputable def ones (d : ℕ) : Ambient d := WithLp.toLp 2 (fun _ => 1)

private theorem ones_ne_zero (d : ℕ) : ones d ≠ 0 := by
  intro h
  have hc := congrArg (fun v : Ambient d => v 0) h
  simpa [ones] using hc

noncomputable def centered (d : ℕ) (i : Fin (d + 1)) : Ambient d :=
  EuclideanSpace.single i 1 - (1 / (d + 1 : ℝ)) • ones d

private theorem inner_ones (d : ℕ) :
    ⟪ones d, ones d⟫_ℝ = d + 1 := by
  rw [PiLp.inner_apply]
  simp [ones]

private theorem centered_mem (d : ℕ) (i : Fin (d + 1)) :
    centered d i ∈ (ℝ ∙ ones d)ᗮ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [centered, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    inner_ones]
  simp [ones, hd]

noncomputable def centeredCoordinates (d : ℕ) :
    (ℝ ∙ ones d)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  letI : Fact (Module.finrank ℝ (Ambient d) = d + 1) := ⟨by simp [Ambient]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton d (ones_ne_zero d)).repr

/-- The centered coordinate simplex, transported to exactly d orthonormal coordinates. -/
noncomputable def simplex (d : ℕ) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.sqrt 2 • centeredCoordinates d ⟨centered d i, centered_mem d i⟩

theorem centered_inner (d : ℕ) (i j : Fin (d + 1)) :
    ⟪centered d i, centered d j⟫_ℝ =
      (if i = j then 1 else 0) - 1 / (d + 1 : ℝ) := by
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  simp only [centered, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    inner_ones, map_one, one_mul]
  simp only [ones, PiLp.single_apply, PiLp.toLp_apply, one_mul, mul_one]
  by_cases hij : i = j
  · subst j
    simp <;> field_simp <;> ring
  · simp [hij, Ne.symm hij] <;> field_simp <;> ring

theorem simplex_inner (d : ℕ) (i j : Fin (d + 1)) :
    ⟪simplex d i, simplex d j⟫_ℝ =
      2 * ((if i = j then 1 else 0) - 1 / (d + 1 : ℝ)) := by
  simp only [simplex, real_inner_smul_left, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map]
  change Real.sqrt 2 * (Real.sqrt 2 * ⟪centered d i, centered d j⟫_ℝ) = _
  have hc : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [centered_inner, ← mul_assoc, hc]

theorem simplex_norm_sq (d : ℕ) (i : Fin (d + 1)) :
    ‖simplex d i‖ ^ 2 = 2 * d / (d + 1) := by
  rw [← real_inner_self_eq_norm_sq, simplex_inner]
  simp only [ite_true]
  field_simp
  <;> ring

theorem simplex_distance_sq (d : ℕ) (i j : Fin (d + 1)) (hij : i ≠ j) :
    ‖simplex d i - simplex d j‖ ^ 2 = 4 := by
  rw [norm_sub_sq_real, simplex_norm_sq, simplex_norm_sq, simplex_inner]
  simp only [if_neg hij]
  field_simp
  <;> ring

theorem simplex_sum (d : ℕ) : ∑ i, simplex d i = 0 := by
  have hamb : ∑ i, centered d i = 0 := by
    ext j
    simp [centered, ones, Finset.sum_sub_distrib, PiLp.single_apply]
    all_goals (field_simp; try norm_num)
  have hsub : ∑ i : Fin (d + 1),
      (⟨centered d i, centered_mem d i⟩ : (ℝ ∙ ones d)ᗮ) = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, ZeroMemClass.coe_zero] using hamb
  simp only [simplex, ← Finset.smul_sum, ← map_sum, hsub, map_zero, smul_zero]

/-- The facet simplex, in the same d-dimensional target. -/
noncomputable def facet (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  simplex d i.succ + (1 / (d : ℝ)) • simplex d 0

theorem facet_inner (d : ℕ) (hd : 0 < d) (i j : Fin d) :
    ⟪facet d i, facet d j⟫_ℝ =
      2 * (if i = j then 1 else 0) - 2 / d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsucc : (i.succ = j.succ) ↔ i = j := Fin.succ_inj
  simp only [facet, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    simplex_inner, Fin.succ_ne_zero, (fun i => (Fin.succ_ne_zero i).symm), ite_false, ite_true, hsucc]
  split_ifs <;> field_simp <;> ring

theorem facet_orthogonal (d : ℕ) (hd : 0 < d) (i : Fin d) :
    ⟪simplex d 0, facet d i⟫_ℝ = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [facet, inner_add_right, real_inner_smul_right, simplex_inner,
    (fun i => (Fin.succ_ne_zero i).symm), if_false, if_true]
  field_simp
  <;> ring

theorem facet_sum (d : ℕ) (hd : 0 < d) : ∑ i, facet d i = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx := simplex_sum d
  rw [Fin.sum_univ_succ] at hx
  have htail : ∑ i : Fin d, simplex d i.succ = -simplex d 0 := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hx
  simp only [facet, Finset.sum_add_distrib, htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
  rw [mul_one_div_cancel hdR, one_smul, neg_add_cancel]

end CoordinateSimplex

section EuclideanSites

/-- Unit axial direction through the distinguished simplex vertex. -/
noncomputable def axis (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / radius (1 / (d : ℝ))) • simplex d 0

noncomputable def firstSites (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (ell (1 / (d : ℝ))) • axis d + (1 / 2 : ℝ) • facet d i

noncomputable def secondSites (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  secondAxis (1 / (d : ℝ)) • axis d + facet d i

private theorem norm_le_of_sq_le {F : Type*} [NormedAddCommGroup F] {v : F} {R : ℝ}
    (hR : 0 ≤ R) (h : ‖v‖ ^ 2 ≤ R ^ 2) : ‖v‖ ≤ R := by
  nlinarith [norm_nonneg v]

private theorem axial_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e v : F) (he : ‖e‖ ^ 2 = 1) (ho : ⟪e, v⟫_ℝ = 0) (a b : ℝ) :
    ‖a • e + b • v‖ ^ 2 = a ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he,
    real_inner_smul_left, real_inner_smul_right, ho]
  ring

theorem simplex_norm_radius (d : ℕ) (hd : 3 ≤ d) (i : Fin (d + 1)) :
    ‖simplex d i‖ = radius (1 / (d : ℝ)) := by
  have hcert := all_dimensions_scalar d hd
  have hs := simplex_norm_sq d i
  have hr := radius_dimension d (by omega : 0 < d)
  have hr₂ : radius (1 / (d : ℝ)) ^ 2 = 2 * d / (d + 1) := by
    rw [hr, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (simplex d i), hcert.radius_pos]

theorem axis_norm_sq (d : ℕ) (hd : 3 ≤ d) : ‖axis d‖ ^ 2 = 1 := by
  have hr := (all_dimensions_scalar d hd).radius_pos
  have hn : ‖axis d‖ = 1 := by
    rw [axis, norm_smul, Real.norm_of_nonneg (by positivity),
      simplex_norm_radius d hd, one_div_mul_cancel hr.ne']
  rw [hn]
  norm_num

theorem axis_facet_orthogonal (d : ℕ) (hd : 0 < d) (i : Fin d) :
    ⟪axis d, facet d i⟫_ℝ = 0 := by
  rw [axis, real_inner_smul_left, facet_orthogonal d hd, mul_zero]

theorem facet_norm_sq (d : ℕ) (hd : 0 < d) (i : Fin d) :
    ‖facet d i‖ ^ 2 = transverse (1 / (d : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, facet_inner d hd, ite_eq_left rfl]
  unfold transverse
  ring

theorem apex_axis (d : ℕ) (hd : 3 ≤ d) :
    simplex d 0 = radius (1 / (d : ℝ)) • axis d := by
  have hr := (all_dimensions_scalar d hd).radius_pos
  rw [axis, ← mul_smul, mul_one_div_cancel hr.ne', one_smul]

theorem facet_decomposition (d : ℕ) (hd : 3 ≤ d) (i : Fin d) :
    simplex d i.succ =
      facet d i - axial (1 / (d : ℝ)) • axis d := by
  have hr := (all_dimensions_scalar d hd).radius_pos
  have he : axial (1 / (d : ℝ)) * (1 / radius (1 / (d : ℝ))) =
      1 / (d : ℝ) := by
    unfold axial
    field_simp
    <;> ring
  rw [axis, ← mul_smul, he, facet]
  module

private theorem facet_difference_cap (d : ℕ) (hd : 0 < d) (i j : Fin d) :
    ‖facet d i - facet d j‖ ≤ 2 := by
  by_cases hij : i = j
  · subst j
    simp
  have he : facet d i - facet d j = simplex d i.succ - simplex d j.succ := by
    simp only [facet]
    module
  rw [he]
  apply norm_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [simplex_distance_sq d _ _ (fun h => hij (Fin.succ_injective _ h))]
  norm_num

private theorem facet_combination_bound (d : ℕ) (hd : 0 < d) (i j : Fin d) :
    ‖facet d i - (1 / 2 : ℝ) • facet d j‖ ^ 2 ≤ 5 / 2 - (1 / (d : ℝ)) / 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, facet_inner d hd, ite_true]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hu : 0 ≤ 1 / (d : ℝ) := by positivity
    ring_nf at hu ⊢
    linarith
  · simp only [if_neg hij, if_neg (Ne.symm hij), ite_true]
    ring_nf <;> linarith

/-- The actual sites in d-dimensional Euclidean space satisfy every geometric cap. -/
theorem euclidean_site_bounds (d : ℕ) (hd : 3 ≤ d) :
    SiteBounds (simplex d) (firstSites d) (secondSites d) := by
  let u : ℝ := 1 / (d : ℝ)
  have hd₀ : 0 < d := by omega
  have hc := all_dimensions_scalar d hd
  have he := axis_norm_sq d hd
  have hH (i : Fin d) := facet_norm_sq d hd₀ i
  have ho (i : Fin d) := axis_facet_orthogonal d hd₀ i
  have hs : (Real.sqrt (ell u)) ^ 2 = ell u := Real.sq_sqrt (by
    unfold ell u
    positivity)
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simp
    · apply norm_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 2)
      rw [simplex_distance_sq d i j hij]
      norm_num
  · intro i j
    have heq : secondSites d i - secondSites d j = facet d i - facet d j := by
      simp only [secondSites]
      module
    rw [heq]
    exact facet_difference_cap d hd₀ i j
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · have heq : simplex d 0 - firstSites d j =
          (radius u - Real.sqrt (ell u)) • axis d + (-1 / 2 : ℝ) • facet d j := by
        rw [apex_axis d hd]
        simp only [firstSites]
        dsimp [u]
        module
      rw [heq]
      apply norm_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 2)
      rw [axial_norm_sq _ _ he (ho j), hH j]
      have heq₂ : (radius u - Real.sqrt (ell u)) ^ 2 =
          (Real.sqrt 2 - 1) ^ 2 * ell u := by
        unfold radius
        calc
          _ = (Real.sqrt 2 - 1) ^ 2 * (Real.sqrt (ell u)) ^ 2 := by ring
          _ = _ := by rw [hs]
      have heq₃ : (radius u - Real.sqrt (ell u)) ^ 2 +
          (-1 / 2 : ℝ) ^ 2 * transverse u =
          (Real.sqrt 2 - 1) ^ 2 * ell u + transverse u / 4 := by
        rw [heq₂]
        ring
      change (radius u - Real.sqrt (ell u)) ^ 2 + (-1 / 2 : ℝ) ^ 2 * transverse u ≤ _
      rw [heq₃]
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hc.apex_cross
    · have ho₂ : ⟪axis d, facet d k - (1 / 2 : ℝ) • facet d j⟫_ℝ = 0 := by
        simp only [inner_sub_right, real_inner_smul_right, ho, mul_zero, sub_self]
      have heq : simplex d k.succ - firstSites d j =
          (-(axial u + Real.sqrt (ell u))) • axis d +
            (1 : ℝ) • (facet d k - (1 / 2 : ℝ) • facet d j) := by
        rw [facet_decomposition d hd]
        simp only [firstSites]
        dsimp [u]
        module
      rw [heq]
      apply norm_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 2)
      rw [axial_norm_sq _ _ he ho₂, one_pow, one_mul]
      have heq₂ : (-(axial u + Real.sqrt (ell u))) ^ 2 =
          (1 + Real.sqrt 2 * u) ^ 2 * ell u := by
        unfold axial radius
        calc
          _ = (1 + Real.sqrt 2 * u) ^ 2 * (Real.sqrt (ell u)) ^ 2 := by ring
          _ = _ := by rw [hs]
      rw [heq₂]
      have hb := facet_combination_bound d hd₀ k j
      have hh := hc.facet_cross
      dsimp [u] at *
      linarith
  · intro j
    have heq : secondSites d j - firstSites d j =
        (secondAxis u - Real.sqrt (ell u)) • axis d +
          (1 / 2 : ℝ) • facet d j := by
      simp only [secondSites, firstSites]
      dsimp [u]
      module
    rw [heq]
    apply norm_le_of_sq_le (by norm_num : (0 : ℝ) ≤ 1)
    rw [axial_norm_sq _ _ he (ho j), hH j]
    have heq₂ : (secondAxis u - Real.sqrt (ell u)) ^ 2 =
        ((7 / 10) * (1 + u)) ^ 2 * ell u := by
      unfold secondAxis
      calc
        _ = ((7 / 10) * (1 + u)) ^ 2 * (Real.sqrt (ell u)) ^ 2 := by ring
        _ = _ := by rw [hs]
    rw [heq₂]
    have hh := hc.site_gap
    dsimp [u] at *
    nlinarith
  · intro i j
    have heq : (firstSites d i - firstSites d j) -
        (1 / 2 : ℝ) • (secondSites d i - secondSites d j) = 0 := by
      simp only [firstSites, secondSites]
      module
    rw [heq]
    simp

/-- The all-dimensional gain, with its true Euclidean target. -/
noncomputable def euclideanGain (d : ℕ) :
    Vertex (d + 1) d → Vertex (d + 1) d → EuclideanSpace ℝ (Fin d) :=
  gain (simplex d) (firstSites d) (secondSites d)

theorem euclideanGain_skew (d : ℕ) : Skew (euclideanGain d) :=
  gain_skew _ _ _

theorem euclideanGain_old_cap (d : ℕ) (hd : 3 ≤ d)
    (u v : Vertex (d + 1) d) (hu : u.old) (hv : v.old) :
    ‖euclideanGain d u v‖ ≤ 1 :=
  old_edge_cap (euclidean_site_bounds d hd) u v hu hv

theorem euclideanGain_triangle_cap (d : ℕ) (hd : 3 ≤ d)
    (u v w : Vertex (d + 1) d) (ht : Triangle (graph (d + 1) d) u v w) :
    ‖holonomy (euclideanGain d) u v w‖ ≤ 1 :=
  triangle_cap (euclidean_site_bounds d hd) u v w ht

/-- The oriented balanced flow; reverse entries are obtained by skew symmetrization. -/
noncomputable def euclideanOrientedFlow (d : ℕ) :
    Vertex (d + 1) d → Vertex (d + 1) d → EuclideanSpace ℝ (Fin d)
  | .a i, .p =>
      if i = 0 then 0 else
        (offset (1 / (d : ℝ)) / ((d : ℝ) * axial (1 / (d : ℝ)))) • simplex d i
  | .b i, .q =>
      (1 / (d : ℝ)) • (facet d i + offset (1 / (d : ℝ)) • axis d)
  | .p, .q => -offset (1 / (d : ℝ)) • axis d
  | _, _ => 0

theorem flow_first_balance (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin (d + 1), euclideanOrientedFlow d (.a i) .p) =
      -offset (1 / (d : ℝ)) • axis d := by
  have hx := simplex_sum d
  rw [Fin.sum_univ_succ] at hx
  have hx' : ∑ i : Fin d, simplex d i.succ = -simplex d 0 := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hx
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hr := (all_dimensions_scalar d hd).radius_pos
  have hcoef : offset (1 / (d : ℝ)) /
      ((d : ℝ) * axial (1 / (d : ℝ))) * radius (1 / (d : ℝ)) =
      offset (1 / (d : ℝ)) := by
    unfold axial
    field_simp [hdR, hr.ne']
    <;> ring
  rw [Fin.sum_univ_succ]
  simp only [euclideanOrientedFlow, ite_true, Fin.succ_ne_zero, if_false, zero_add,
    ← Finset.smul_sum, hx', smul_neg, apex_axis d hd, ← mul_smul, hcoef, neg_smul]

theorem flow_second_balance (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin d, euclideanOrientedFlow d (.b i) .q) =
      offset (1 / (d : ℝ)) • axis d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [euclideanOrientedFlow, ← Finset.smul_sum, Finset.sum_add_distrib,
    facet_sum d (by omega : 0 < d), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, zero_add, ← mul_smul]
  congr 1
  field_simp

theorem flow_fresh_balances (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin (d + 1), euclideanOrientedFlow d (.a i) .p) =
        euclideanOrientedFlow d .p .q ∧
    (∑ i : Fin d, euclideanOrientedFlow d (.b i) .q) +
        euclideanOrientedFlow d .p .q = 0 := by
  rw [flow_first_balance d hd, flow_second_balance d hd]
  simp only [euclideanOrientedFlow, neg_smul, add_neg_cancel, and_self]

theorem flow_first_pairing (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin (d + 1),
      ⟪euclideanOrientedFlow d (.a i) .p, simplex d i⟫_ℝ) =
      offset (1 / (d : ℝ)) * radius (1 / (d : ℝ)) ^ 2 / axial (1 / (d : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have ha := (all_dimensions_scalar d hd).axial_pos
  rw [Fin.sum_univ_succ]
  simp only [euclideanOrientedFlow, ite_true, inner_zero_left, Fin.succ_ne_zero,
    if_false, real_inner_smul_left, real_inner_self_eq_norm_sq, simplex_norm_radius d hd,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
  field_simp [hdR, ha.ne']
  <;> ring

theorem flow_first_mass (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin (d + 1), ‖euclideanOrientedFlow d (.a i) .p‖) =
      offset (1 / (d : ℝ)) * radius (1 / (d : ℝ)) / axial (1 / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc := all_dimensions_scalar d hd
  have ht : 0 < offset (1 / (d : ℝ)) := hc.axial_pos.trans hc.offset_gt_axial
  have hcoef : 0 ≤ offset (1 / (d : ℝ)) / ((d : ℝ) * axial (1 / (d : ℝ))) :=
    (div_pos ht (mul_pos hdR hc.axial_pos)).le
  rw [Fin.sum_univ_succ]
  simp only [euclideanOrientedFlow, ite_true, norm_zero, Fin.succ_ne_zero,
    if_false, norm_smul, Real.norm_of_nonneg hcoef, simplex_norm_radius d hd,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
  field_simp [hdR.ne', hc.axial_pos.ne']
  <;> ring

theorem flow_second_pairing (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin d, ⟪euclideanOrientedFlow d (.b i) .q, secondSites d i⟫_ℝ) =
      transverse (1 / (d : ℝ)) +
        offset (1 / (d : ℝ)) * secondAxis (1 / (d : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he := axis_norm_sq d hd
  have hH (i : Fin d) := facet_norm_sq d (by omega : 0 < d) i
  have ho (i : Fin d) := axis_facet_orthogonal d (by omega : 0 < d) i
  have ho' (i : Fin d) : ⟪facet d i, axis d⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact ho i
  simp only [euclideanOrientedFlow, secondSites, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, ho, ho',
    real_inner_self_eq_norm_sq, hH, he, mul_zero, mul_one, zero_add, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hdR]
  <;> ring

theorem flow_second_mass (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin d, ‖euclideanOrientedFlow d (.b i) .q‖) =
      Real.sqrt (transverse (1 / (d : ℝ)) + offset (1 / (d : ℝ)) ^ 2) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := axis_norm_sq d hd
  have hH (i : Fin d) := facet_norm_sq d (by omega : 0 < d) i
  have ho (i : Fin d) := axis_facet_orthogonal d (by omega : 0 < d) i
  have hnorm (i : Fin d) :
      ‖facet d i + offset (1 / (d : ℝ)) • axis d‖ =
        Real.sqrt (transverse (1 / (d : ℝ)) + offset (1 / (d : ℝ)) ^ 2) := by
    have hs := axial_norm_sq (axis d) (facet d i) he (ho i) (offset (1 / (d : ℝ))) 1
    rw [one_smul, add_comm] at hs
    simp only [one_pow, one_mul, hH i] at hs
    have hp := Real.sq_sqrt (by
      have hh := (all_dimensions_scalar d hd).transverse_pos
      positivity : 0 ≤ transverse (1 / (d : ℝ)) + offset (1 / (d : ℝ)) ^ 2)
    nlinarith [norm_nonneg (facet d i + offset (1 / (d : ℝ)) • axis d),
      Real.sqrt_nonneg (transverse (1 / (d : ℝ)) + offset (1 / (d : ℝ)) ^ 2)]
  simp only [euclideanOrientedFlow, norm_smul, Real.norm_of_nonneg (by positivity :
    0 ≤ 1 / (d : ℝ)), hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hdR.ne']

theorem flow_fresh_mass (d : ℕ) (hd : 3 ≤ d) :
    ‖euclideanOrientedFlow d .p .q‖ = offset (1 / (d : ℝ)) := by
  have hc := all_dimensions_scalar d hd
  have ht := hc.axial_pos.trans hc.offset_gt_axial
  have he : ‖axis d‖ = 1 := by
    nlinarith [axis_norm_sq d hd, norm_nonneg (axis d)]
  simp only [euclideanOrientedFlow, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg ht.le, he, mul_one]

/-- Exact typed pairing and mass outputs for the three active edge families. -/
theorem euclidean_flow_certificate (d : ℕ) (hd : 3 ≤ d) :
    (∑ i : Fin (d + 1), ⟪euclideanOrientedFlow d (.a i) .p, simplex d i⟫_ℝ) +
      (∑ i : Fin d, ⟪euclideanOrientedFlow d (.b i) .q, secondSites d i⟫_ℝ) =
        pairing (1 / (d : ℝ)) ∧
    (∑ i : Fin (d + 1), ‖euclideanOrientedFlow d (.a i) .p‖) +
      (∑ i : Fin d, ‖euclideanOrientedFlow d (.b i) .q‖) +
      ‖euclideanOrientedFlow d .p .q‖ = mass (1 / (d : ℝ)) ∧
    radius (1 / (d : ℝ)) * mass (1 / (d : ℝ)) < pairing (1 / (d : ℝ)) := by
  rw [flow_first_pairing d hd, flow_second_pairing d hd,
    flow_first_mass d hd, flow_second_mass d hd, flow_fresh_mass d hd]
  exact ⟨by unfold pairing; ring, rfl, (all_dimensions_scalar d hd).strict_excess⟩

theorem euclidean_flow_supported (d : ℕ) (u v : Vertex (d + 1) d)
    (h : ¬(graph (d + 1) d).Adj u v) : euclideanOrientedFlow d u v = 0 := by
  cases u <;> cases v <;>
    simp_all [euclideanOrientedFlow, graph, Vertex.compatible]

theorem euclidean_flow_nonold (d : ℕ) (u v : Vertex (d + 1) d)
    (hu : u.old) (hv : v.old) : euclideanOrientedFlow d u v = 0 := by
  cases u <;> cases v <;> simp_all [Vertex.old, euclideanOrientedFlow]

theorem euclidean_flow_fresh_divergence (d : ℕ) (hd : 3 ≤ d) :
    (∑ v, (euclideanOrientedFlow d .p v - euclideanOrientedFlow d v .p)) = 0 ∧
    (∑ v, (euclideanOrientedFlow d .q v - euclideanOrientedFlow d v .q)) = 0 := by
  have hp_in : (∑ v, euclideanOrientedFlow d v .p) =
      ∑ i : Fin (d + 1), euclideanOrientedFlow d (.a i) .p := by
    rw [sum_vertex]
    simp [euclideanOrientedFlow]
  have hp_out : (∑ v, euclideanOrientedFlow d .p v) = euclideanOrientedFlow d .p .q := by
    rw [sum_vertex]
    simp [euclideanOrientedFlow]
  have hq_in : (∑ v, euclideanOrientedFlow d v .q) =
      (∑ i : Fin d, euclideanOrientedFlow d (.b i) .q) + euclideanOrientedFlow d .p .q := by
    rw [sum_vertex]
    simp [euclideanOrientedFlow]
  have hq_out : (∑ v, euclideanOrientedFlow d .q v) = 0 := by
    rw [sum_vertex]
    simp [euclideanOrientedFlow]
  constructor
  · rw [Finset.sum_sub_distrib, hp_in, hp_out, (flow_fresh_balances d hd).1, sub_self]
  · rw [Finset.sum_sub_distrib, hq_in, hq_out, (flow_fresh_balances d hd).2, sub_self]

end EuclideanSites

end SimpleGraph.PinnedEuclidean
