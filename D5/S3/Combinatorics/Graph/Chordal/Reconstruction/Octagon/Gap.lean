/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Gap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The axial and diagonal square potentials imply a strict finite octagon gap. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.GapArithmetic
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Scalar
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Dual
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import Mathlib.Combinatorics.SimpleGraph.Dart

/-! # Strict finite octagonal reconstruction -/

open scoped BigOperators
open OctagonReconstruction.OctagonPlane (mk)
open SimpleGraph.PinnedFlow

namespace OctagonReconstruction

private def axial (j : Fin 8) : Bool := j.val % 2 == 0

private noncomputable def rayScale (j : Fin 8) : ℝ :=
  if axial j then 1 else Real.sqrt 2

private def integerRay (j : Fin 8) (k : Fin 2) : ℤ :=
  (![![1, 0], ![1, 1], ![0, 1], ![-1, 1], ![-1, 0],
      ![-1, -1], ![0, -1], ![1, -1]] : Fin 8 → Fin 2 → ℤ) j k

private def coord (v : OctagonPlane) (k : Fin 2) : ℝ :=
  ![v.x, v.y] k

private def rayEval (j : Fin 8) (v : OctagonPlane) : ℝ :=
  ∑ k, (integerRay j k : ℝ) * coord v k

private theorem rayEval_eq (j : Fin 8) (v : OctagonPlane) :
    rayEval j v = rayScale j * dot (normal j) v := by
  fin_cases j <;> norm_num [rayEval, rayScale, axial, integerRay, coord, dot, normal, q, Fin.sum_univ_two]
  all_goals ring_nf; rw [sqrt_two_sq]; ring

private theorem rayScale_pos (j : Fin 8) : 0 < rayScale j := by
  unfold rayScale
  split <;> positivity

private theorem ray_abs_sum_sq (j : Fin 8) :
    (∑ k : Fin 2, (integerRay j k : ℝ)^2) ≤ 2 := by
  fin_cases j <;> norm_num [integerRay, Fin.sum_univ_two]

private theorem rayEval_axial_bound (j : Fin 8) (v : OctagonPlane)
    (hx : |v.x| ≤ 1) (hy : |v.y| ≤ 1) :
    rayEval j v ≤ if axial j then 1 else 2 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  fin_cases j <;> norm_num [rayEval, axial, integerRay, coord, Fin.sum_univ_two] <;> linarith

private theorem rayEval_diagonal_bound (j : Fin 8) (v : OctagonPlane)
    (h₁ : |dot (normal4 1) v| ≤ 1) (h₃ : |dot (normal4 3) v| ≤ 1) :
    rayEval j v ≤ Real.sqrt 2 := by
  have hq : 0 < q := by unfold q; positivity
  have heq : 2 * q = Real.sqrt 2 := by unfold q; ring
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₃l, h₃u⟩ := abs_le.mp h₃
  have hx : v.x = q * (dot (normal4 1) v - dot (normal4 3) v) := by
    norm_num [normal4, normal, dot]
    linear_combination -2 * v.x * q_sq
  have hy : v.y = q * (dot (normal4 1) v + dot (normal4 3) v) := by
    norm_num [normal4, normal, dot]
    linear_combination -2 * v.y * q_sq
  fin_cases j
  · norm_num [rayEval, integerRay, coord, Fin.sum_univ_two]
    nlinarith only [hx, heq, mul_le_mul_of_nonneg_left h₁u hq.le,
      mul_le_mul_of_nonneg_left h₃l hq.le]
  · rw [rayEval_eq]
    change Real.sqrt 2 * dot (normal4 1) v ≤ _
    simpa using mul_le_mul_of_nonneg_left h₁u (Real.sqrt_nonneg 2)
  · norm_num [rayEval, integerRay, coord, Fin.sum_univ_two]
    nlinarith only [hy, heq, mul_le_mul_of_nonneg_left h₁u hq.le,
      mul_le_mul_of_nonneg_left h₃u hq.le]
  · rw [rayEval_eq]
    change Real.sqrt 2 * dot (normal4 3) v ≤ _
    simpa using mul_le_mul_of_nonneg_left h₃u (Real.sqrt_nonneg 2)
  · norm_num [rayEval, integerRay, coord, Fin.sum_univ_two]
    nlinarith only [hx, heq, mul_le_mul_of_nonneg_left h₁l hq.le,
      mul_le_mul_of_nonneg_left h₃u hq.le]
  · rw [rayEval_eq]
    change Real.sqrt 2 * dot (normal ((1 : Fin 8) + 4)) v ≤ _
    rw [normal_opposite, neg_dot]
    change Real.sqrt 2 * (-dot (normal4 1) v) ≤ _
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (by linarith only [h₁l])
  · norm_num [rayEval, integerRay, coord, Fin.sum_univ_two]
    nlinarith only [hy, heq, mul_le_mul_of_nonneg_left h₁l hq.le,
      mul_le_mul_of_nonneg_left h₃l hq.le]
  · rw [rayEval_eq]
    change Real.sqrt 2 * dot (normal ((3 : Fin 8) + 4)) v ≤ _
    rw [normal_opposite, neg_dot]
    change Real.sqrt 2 * (-dot (normal4 3) v) ≤ _
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (by linarith only [h₃l])

section Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]

private abbrev FreshCoord (S : Set V) := {v // v ∉ S} × Fin 2
private abbrev SignedDart (G : SimpleGraph V) := G.Dart × Fin 8

private def incidence (S : Set V) (r : FreshCoord S) (d : SignedDart G) : ℤ :=
  (if r.1.val = d.1.fst then integerRay d.2 r.2 else 0) -
    (if r.1.val = d.1.snd then integerRay d.2 r.2 else 0)

private theorem incidence_bound (d : SignedDart G) :
    (∑ r : FreshCoord S, (incidence S r d : ℝ)^2) ≤ 4 := by
  classical
  have hlocal (v : {v // v ∉ S}) :
      (∑ k : Fin 2, (incidence S (v, k) d : ℝ)^2) =
        (if v.val = d.1.fst then ∑ k : Fin 2, (integerRay d.2 k : ℝ)^2 else 0) +
        (if v.val = d.1.snd then ∑ k : Fin 2, (integerRay d.2 k : ℝ)^2 else 0) := by
    by_cases hu : v.val = d.1.fst
    · have hv : v.val ≠ d.1.snd := hu.trans_ne d.1.fst_ne_snd
      simp [incidence, hu]
    · by_cases hv : v.val = d.1.snd <;> simp [incidence, hu, hv]
  have hsum (v : V) (c : ℝ) (hc : 0 ≤ c) :
      (∑ u : {u // u ∉ S}, if u.val = v then c else 0) ≤ c := by
    by_cases hv : v ∉ S
    · rw [Fintype.sum_eq_single (⟨v, hv⟩ : {u // u ∉ S})]
      · simp
      · intro u hu
        simp [show u.val ≠ v from fun h => hu (Subtype.ext h)]
    · have hz (u : {u // u ∉ S}) : u.val ≠ v := fun h => hv (h ▸ u.property)
      simp [hz, hc]
  rw [Fintype.sum_prod_type]
  simp only [hlocal, Finset.sum_add_distrib]
  have hn := ray_abs_sum_sq d.2
  have hnn : 0 ≤ ∑ k : Fin 2, (integerRay d.2 k : ℝ)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hsum d.1.fst _ hnn, hsum d.1.snd _ hnn, hn]

private theorem incidence_reversed (S : Set V) (d : SignedDart G) (r : FreshCoord S) :
    incidence S r (d.1.symm, d.2) = -incidence S r d := by
  change ((if r.1.val = d.1.snd then integerRay d.2 r.2 else 0) -
      (if r.1.val = d.1.fst then integerRay d.2 r.2 else 0)) = _
  unfold incidence
  ring

private theorem incidence_apply (u : V → OctagonPlane) (hu : ∀ x ∈ S, u x = 0)
    (d : SignedDart G) :
    (∑ r : FreshCoord S, coord (u r.1.val) r.2 * (incidence S r d : ℝ)) =
      rayEval d.2 (u d.1.fst) - rayEval d.2 (u d.1.snd) := by
  classical
  have hp (v : V) (k : Fin 2) (a : ℤ) :
      (∑ x : {x // x ∉ S}, coord (u x.val) k * (if x.val = v then (a : ℝ) else 0)) =
        (a : ℝ) * coord (u v) k := by
    by_cases hv : v ∈ S
    · have hz (x : {x // x ∉ S}) : x.val ≠ v := fun h => x.property (h.symm ▸ hv)
      fin_cases k <;> simp [hz, hu v hv, coord]
    · rw [Fintype.sum_eq_single (⟨v, hv⟩ : {x // x ∉ S})]
      · simp [mul_comm]
      · intro x hx
        simp [show x.val ≠ v from fun h => hx (Subtype.ext h)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [incidence, Int.cast_sub, Int.cast_ite, Int.cast_zero, mul_sub,
    Finset.sum_sub_distrib, hp, rayEval]

private theorem rayEval_add (j : Fin 8) (u v : OctagonPlane) :
    rayEval j (u + v) = rayEval j u + rayEval j v := by
  rw [rayEval_eq, rayEval_eq, rayEval_eq, dot_add, mul_add]

private theorem rayEval_sub (j : Fin 8) (u v : OctagonPlane) :
    rayEval j (u - v) = rayEval j u - rayEval j v := by
  rw [rayEval_eq, rayEval_eq, rayEval_eq, dot_sub, mul_sub]

private theorem ray_pairing_potential (g : V → V → OctagonPlane) (u : V → OctagonPlane)
    (hu : ∀ x ∈ S, u x = 0) (w : SignedDart G → ℝ)
    (hk : ∀ r : FreshCoord S, (∑ d, (incidence S r d : ℝ) * w d) = 0) :
    (∑ d : SignedDart G, w d * rayEval d.2 (g d.1.fst d.1.snd + u d.1.fst - u d.1.snd)) =
      ∑ d, w d * rayEval d.2 (g d.1.fst d.1.snd) := by
  have hzero : (∑ d : SignedDart G, w d *
      ∑ r : FreshCoord S, coord (u r.1.val) r.2 * (incidence S r d : ℝ)) = 0 := by
    simp only [Finset.mul_sum, mul_comm (w _) (_ * _), mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hk]
  have hv (d : SignedDart G) :
      rayEval d.2 (g d.1.fst d.1.snd + u d.1.fst - u d.1.snd) =
        rayEval d.2 (g d.1.fst d.1.snd) +
          ∑ r : FreshCoord S, coord (u r.1.val) r.2 * (incidence S r d : ℝ) := by
    rw [incidence_apply u hu, rayEval_sub, rayEval_add]
    ring
  simp [hv, mul_add, Finset.sum_add_distrib, hzero]

private theorem pinned_ray_deficit (hG : G.IsChordal) (hS : G.IsClique S)
    (g : V → V → OctagonPlane)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1)
    (hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1)
    (w : SignedDart G → ℝ) (hw : ∀ d, 0 ≤ w d)
    (hk : ∀ r : FreshCoord S, (∑ d, (incidence S r d : ℝ) * w d) = 0) :
    (∑ d : SignedDart G, w d * rayEval d.2 (g d.1.fst d.1.snd)) ≤
      (lambda - incidenceGap (Fintype.card (FreshCoord S))) * ∑ d, w d * rayScale d.2 := by
  classical
  have hfit (j : Fin 4) :
      ∃ f : V → ℝ, (∀ u ∈ S, f u = 0) ∧
        ∀ u v, G.Adj u v → |dot (normal4 j) (g u v) + f u - f v| ≤ 1 := by
    apply exists_pinned_scalar_fit (G := G) hG hS
    · intro u v huv
      simp [hrev u v huv]
    · intro u v z huv hvz huz
      rw [← dot_add, ← dot_sub]
      exact norm_le_iff.mp (htri u v z huv hvz huz) j
    · intro u hu v hv huv
      exact norm_le_iff.mp (hold u hu v hv huv) j
  choose f hf hfac using hfit
  let u₁ (u : V) : OctagonPlane := mk (f 0 u) (f 2 u)
  let u₂ (u : V) : OctagonPlane := f 1 u • normal4 1 + f 3 u • normal4 3
  have hu₁ : ∀ u ∈ S, u₁ u = 0 := by
    intro u hu
    apply OctagonPlane.ext <;> simp [u₁, hf _ _ hu]
  have hu₂ : ∀ u ∈ S, u₂ u = 0 := by intro u hu; simp [u₂, hf _ _ hu]
  have hb₁ (d : SignedDart G) :
      rayEval d.2 (g d.1.fst d.1.snd + u₁ d.1.fst - u₁ d.1.snd) ≤
      if axial d.2 then 1 else 2 := by
    apply rayEval_axial_bound
    · simpa [normal4, normal, dot, u₁] using hfac 0 _ _ d.1.adj
    · simpa [normal4, normal, dot, u₁] using hfac 2 _ _ d.1.adj
  have h11 : dot (normal4 1) (normal4 1) = 1 := dot_normal_self 1
  have h33 : dot (normal4 3) (normal4 3) = 1 := dot_normal_self 3
  have h13 : dot (normal4 1) (normal4 3) = 0 := by norm_num [normal4, normal, dot]
  have h31 : dot (normal4 3) (normal4 1) = 0 := by norm_num [normal4, normal, dot]
  have hb₂ (d : SignedDart G) :
      rayEval d.2 (g d.1.fst d.1.snd + u₂ d.1.fst - u₂ d.1.snd) ≤ Real.sqrt 2 := by
    apply rayEval_diagonal_bound
    · simpa [u₂, h11, h13] using hfac 1 _ _ d.1.adj
    · simpa [u₂, h31, h33] using hfac 3 _ _ d.1.adj
  unfold lambda
  refine balanced_two_square_deficit (incidence S) (incidence_bound (S := S))
    (fun d => axial d.2) (fun d => rayEval d.2 (g d.1.fst d.1.snd)) ?_ ?_ w hw hk
  · intro c hc hck
    rw [← ray_pairing_potential g u₁ hu₁ c hck]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hb₁ d) (hc d)
  · intro c hc hck
    simp only [ite_self]
    rw [← ray_pairing_potential g u₂ hu₂ c hck]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hb₂ d) (hc d)

private theorem sum_dart_eq {A : Type*} [AddCommMonoid A]
    (f : V → V → A) (hzero : ∀ i j, ¬ G.Adj i j → f i j = 0) :
    (∑ d : G.Dart, f d.fst d.snd) = ∑ i, ∑ j, f i j := by
  classical
  let e : G.Dart ≃ {p : V × V // G.Adj p.1 p.2} :=
    ⟨fun d => ⟨d.toProd, d.adj⟩, fun p => ⟨p.val, p.property⟩, fun d => by cases d; rfl,
      fun p => by cases p; rfl⟩
  calc
    _ = ∑ p : {p : V × V // G.Adj p.1 p.2}, f p.val.1 p.val.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
    (fun _ => by simp) (fun p => f p.1 p.2)]
  calc
    _ = ∑ p : V × V, f p.1 p.2 := Finset.sum_subset (Finset.filter_subset _ _) (by
      intro p _ hp
      exact hzero p.1 p.2 (by simpa using hp))
    _ = _ := Fintype.sum_prod_type (fun p : V × V => f p.1 p.2)

end Incidence

/-- Every balanced positive-mass pinned flow has a strict deficit with an explicit bound
depending on the number of fresh vertices. -/
theorem pinned_flow_pairing_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsChordal) (S : Finset V) (hS : G.IsClique (S : Set V))
    (g : V → V → OctagonPlane)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1)
    (hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1)
    (φ : V → V → Dual OctagonPlane)
    (hφrev : SimpleGraph.ChordalResidualExtension.Skew φ) (hφsupp : Supported G φ)
    (hφbal : ∀ v ∉ S, divergence φ v = 0) :
    pairing φ g ≤ (lambda - incidenceGap (2 * (Fintype.card V - S.card))) * mass φ := by
  classical
  let T : Set V := S
  let R := FreshCoord T
  have hcard : Fintype.card R = 2 * (Fintype.card V - S.card) := by
    unfold R FreshCoord
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [← Finset.card_univ (α := V), ← Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    exact congrArg (2 * ·) (Fintype.card_of_subtype (p := fun v : V => v ∉ T)
      (Finset.univ \ S) (by simp [T]))
  have heach (d : G.Dart) :
      ∃ c : Fin 8 → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j • signedFacet j) = φ d.fst d.snd ∧
        (∑ j, c j) = ‖φ d.fst d.snd‖ := exists_signedFacet_decomposition _
  choose c hc hφ hmass using heach
  let w (d : SignedDart G) := c d.1 d.2 / rayScale d.2
  have hprod (d : G.Dart) (j : Fin 8) : w (d, j) * rayScale j = c d j :=
    div_mul_cancel₀ _ (rayScale_pos j).ne'
  have hpoint (d : G.Dart) (v : OctagonPlane) :
      (∑ j, w (d, j) * rayEval j v) = φ d.fst d.snd v := by
    have he := congrArg (fun ψ : Dual OctagonPlane => ψ v) (hφ d)
    simpa only [rayEval_eq, ← mul_assoc, hprod, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, signedFacet_apply] using he
  have hw (d : SignedDart G) : 0 ≤ w d :=
    div_nonneg (hc _ _) (rayScale_pos d.2).le
  have hk (r : R) : (∑ d : SignedDart G, (incidence T r d : ℝ) * w d) = 0 := by
    let v := r.1.val
    let b : OctagonPlane := if r.2 = 0 then mk 1 0 else mk 0 1
    have hcoord (j : Fin 8) : rayEval j b = (integerRay j r.2 : ℝ) := by
      have h (k : Fin 2) : rayEval j (if k = 0 then mk 1 0 else mk 0 1) =
          (integerRay j k : ℝ) := by
        fin_cases k <;> norm_num [rayEval, coord, Fin.sum_univ_two]
      exact h r.2
    have hloc (d : G.Dart) :
        (∑ j, (incidence T r (d, j) : ℝ) * w (d, j)) =
          (if v = d.fst then φ d.fst d.snd b else 0) -
            (if v = d.snd then φ d.fst d.snd b else 0) := by
      simp only [incidence, Int.cast_sub, Int.cast_ite, Int.cast_zero, sub_mul,
        Finset.sum_sub_distrib]
      change (∑ j, (if v = d.fst then (integerRay j r.2 : ℝ) else 0) * w (d, j)) -
          (∑ j, (if v = d.snd then (integerRay j r.2 : ℝ) else 0) * w (d, j)) = _
      simp only [ite_mul, zero_mul, ← hcoord, mul_comm (rayEval _ _), Finset.sum_ite_irrel,
        Finset.sum_const_zero, hpoint]
    have hsum₁ : (∑ d : G.Dart, if v = d.fst then φ d.fst d.snd b else 0) = 0 := by
      rw [sum_dart_eq (G := G) (fun i j => if v = i then φ i j b else 0)
        (fun i j hij => by simp [hφsupp i j hij])]
      have he := congrArg (fun f : Dual OctagonPlane => f b) (hφbal v r.1.property)
      simpa [Finset.sum_ite_irrel, divergence, _root_.sum_apply] using he
    have hsum₂ : (∑ d : G.Dart, if v = d.snd then φ d.fst d.snd b else 0) = 0 := by
      let e : G.Dart ≃ G.Dart := Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_involutive
      rw [Fintype.sum_equiv e _ (fun d => if v = d.fst then -φ d.fst d.snd b else 0) (by
        intro d
        simp [e, hφrev d.fst d.snd])]
      have he : (∑ d : G.Dart, if v = d.fst then -φ d.fst d.snd b else 0) =
          -(∑ d : G.Dart, if v = d.fst then φ d.fst d.snd b else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d _ => by split <;> simp_all
      rw [he, hsum₁, neg_zero]
    rw [Fintype.sum_prod_type]
    simp only [hloc, Finset.sum_sub_distrib, hsum₁, hsum₂, sub_zero]
  have hb := pinned_ray_deficit (S := T) hG hS g hrev htri hold w hw hk
  simp only [Fintype.sum_prod_type, hpoint, hprod, hmass] at hb
  rw [show Fintype.card (FreshCoord T) = _ from hcard] at hb
  rw [sum_dart_eq (G := G) (fun i j => φ i j (g i j))
    (fun i j hij => by simp [hφsupp i j hij])] at hb
  rw [sum_dart_eq (G := G) (fun i j => ‖φ i j‖)
    (fun i j hij => by simp [hφsupp i j hij])] at hb
  simpa only [pairing, mass, mul_div_assoc'] using
    div_le_div_of_nonneg_right hb (by norm_num : 0 ≤ (2 : ℝ))

/-- Every finite chordal graph has an explicit uniform residual cap strictly below the
octagonal constant. -/
theorem exists_pinned_octagon_strict_fit {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsChordal) (S : Finset V) (hS : G.IsClique (S : Set V))
    (g : V → V → OctagonPlane)
    (hrev : ∀ u v, G.Adj u v → g v u = -g u v)
    (htri : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1)
    (hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1) :
    ∃ f : V → OctagonPlane, (∀ v ∈ S, f v = 0) ∧
      ∀ u v, G.Adj u v → ‖g u v + f u - f v‖ ≤
        lambda - incidenceGap (2 * (Fintype.card V - S.card)) / 2 := by
  classical
  let T : Set V := S
  let R := FreshCoord T
  have hcard : Fintype.card R = 2 * (Fintype.card V - S.card) := by
    unfold R FreshCoord
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [← Finset.card_univ (α := V), ← Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    exact congrArg (2 * ·) (Fintype.card_of_subtype (p := fun v : V => v ∉ T)
      (Finset.univ \ S) (by simp [T]))
  let η := lambda - incidenceGap (2 * (Fintype.card V - S.card)) / 2
  have hgap := incidenceGap_pos (2 * (Fintype.card V - S.card))
  let b (d : SignedDart G) := rayEval d.2 (g d.1.fst d.1.snd) - η * rayScale d.2
  have hb (w : SignedDart G → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
      (hk : ∀ r : R, ∑ i, (incidence T r i : ℝ) * w i = 0) :
      (∑ i, w i * b i) < 0 := by
    have h := pinned_ray_deficit (G := G) (S := T) hG hS g hrev htri hold w hw hk
    rw [hcard] at h
    have hm : 0 < ∑ i, w i * rayScale i.2 := by
      have hscale (j : Fin 8) : 1 ≤ rayScale j := by
        have hsqrt : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        unfold rayScale
        split <;> first | exact le_rfl | exact hsqrt
      have he : (∑ i, w i) ≤ ∑ i, w i * rayScale i.2 :=
        Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hw i) (hscale _)
      linarith
    simp only [b, mul_sub, mul_left_comm (w _) η, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [η]
    nlinarith only [h, mul_pos (half_pos hgap) hm]
  obtain ⟨u, hu⟩ := exists_strict_fit_of_balanced (incidence T) b
    (fun d => ⟨(d.1.symm, d.2), fun r => incidence_reversed T d r⟩) hb
  let f (v : V) : OctagonPlane := if hv : v ∈ T then 0 else mk (u (⟨v, hv⟩, 0)) (u (⟨v, hv⟩, 1))
  have hf : ∀ v ∈ T, f v = 0 := by intro v hv; simp [f, hv]
  refine ⟨f, hf, fun v z hvz => norm_le_iff_signed.mpr fun j => ?_⟩
  let d : SignedDart G := (⟨(v,z), hvz⟩, j)
  have hd := hu d
  have he : (∑ r : R, u r * (incidence T r d : ℝ)) = rayEval j (f v) - rayEval j (f z) := by
    convert incidence_apply (S := T) f hf d using 1
    apply Finset.sum_congr rfl
    rintro ⟨r, k⟩ _
    fin_cases k <;> simp [coord, f, r.property]
  change rayEval j (g v z) - η * rayScale j + _ < 0 at hd
  rw [he] at hd
  have hh : rayEval j (g v z + f v - f z) < η * rayScale j := by
    rw [rayEval_sub, rayEval_add]
    linarith
  rw [rayEval_eq, mul_comm η] at hh
  exact (lt_of_mul_lt_mul_left hh (rayScale_pos j).le).le


end OctagonReconstruction
