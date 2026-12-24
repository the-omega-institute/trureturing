/- GID: D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.printedTripleClaim; result=D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim; claim=D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.printedTripleClaim
   digest: Exact cubic criterion and integral families for four-run threshold graphs. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Eccentricity integrality for four-run threshold graphs

The graph is represented by its run and position in that run. Edges are
created when the later endpoint belongs to a dominating run. We use the
maximum-endpoint convention of Manna–Mandal–Tura, arXiv:2610.22838v1,
Conjecture 13.6.
-/

set_option autoImplicit false

namespace MannaMandalTuraThresholdIntegrality

open Matrix Polynomial
open scoped ENat BigOperators
open D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity

/-- Sizes in chronological creation order. -/
abbrev sizes (a b c t : ℕ) : Fin 4 → ℕ := ![a,b,c,t]

/-- Vertices retain their run index and their position within the run. -/
abbrev Vertex (a b c t : ℕ) := Σ i : Fin 4, Fin (sizes a b c t i)

/-- The connected four-run creation pattern, when all sizes are positive. -/
def graph (a b c t : ℕ) : SimpleGraph (Vertex a b c t) where
  Adj u v := u ≠ v ∧ (max u.1 v.1 = 1 ∨ max u.1 v.1 = 3)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by simpa only [max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Graph

variable {a b c t : ℕ}
variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)

include ha hb hc ht

private theorem sizes_pos (i : Fin 4) : 0 < sizes a b c t i := by
  fin_cases i <;> simp_all [sizes]

private def representative (i : Fin 4) : Vertex a b c t :=
  ⟨i, ⟨0, sizes_pos ha hb hc ht i⟩⟩

omit ha hb hc ht in
private theorem final_adj (u v : Vertex a b c t) (hu : u.1 = 3) (h : u ≠ v) :
    (graph a b c t).Adj u v := by
  refine ⟨h, Or.inr ?_⟩
  rw [hu, max_eq_left]
  exact Fin.le_last _

private theorem connected : (graph a b c t).Connected := by
  let w := representative ha hb hc ht 3
  refine ((graph a b c t).connected_iff_exists_forall_reachable).mpr ⟨w, fun v => ?_⟩
  by_cases h : w = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (final_adj w v rfl h).reachable

private theorem edist_formula (u v : Vertex a b c t) :
    (graph a b c t).edist u v =
      (by classical exact if u = v then 0 else if (graph a b c t).Adj u v then 1 else 2) := by
  classical
  split_ifs with he hadj
  · subst v
    simp
  · exact SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  · let w := representative ha hb hc ht 3
    have hu : u ≠ w := by
      intro h
      exact hadj (final_adj u v (by rw [h]; rfl) he)
    have hv : v ≠ w := by
      intro h
      exact hadj ((final_adj v u (by rw [h]; rfl) (Ne.symm he)).symm)
    exact SimpleGraph.edist_eq_two_iff.mpr ⟨he, hadj, w,
      (graph a b c t).mem_commonNeighbors.mpr
        ⟨(final_adj w u rfl hu.symm).symm, (final_adj w v rfl hv.symm).symm⟩⟩

private theorem dist_formula (u v : Vertex a b c t) :
    (graph a b c t).dist u v =
      (by classical exact if u = v then 0 else if (graph a b c t).Adj u v then 1 else 2) := by
  classical
  rw [SimpleGraph.dist, edist_formula ha hb hc ht]
  split_ifs <;> rfl

private theorem eccent_final (u : Vertex a b c t) (hu : u.1 = 3) :
    (graph a b c t).eccent u = 1 := by
  apply le_antisymm
  · exact ((graph a b c t).eccent_le_one_iff u).mpr
      (fun v hv => final_adj u v hu hv)
  · let v := representative ha hb hc ht 0
    have hne : u ≠ v := by
      intro h
      have := congrArg Sigma.fst h
      simp [hu, v, representative] at this
    have h := (graph a b c t).edist_le_eccent (u := u) (v := v)
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (final_adj u v hu hne)] at h
    exact h

private theorem eccent_earlier (u : Vertex a b c t) (hu : u.1 ≠ 3) :
    (graph a b c t).eccent u = 2 := by
  classical
  apply le_antisymm
  · apply ((graph a b c t).eccent_le_iff u 2).mpr
    intro v
    rw [edist_formula ha hb hc ht]
    split_ifs <;> decide
  · let v := representative ha hb hc ht (if u.1 = 2 then 0 else 2)
    have hne : u ≠ v := by
      intro h
      have h' := congrArg Sigma.fst h
      change u.1 = (if u.1 = 2 then 0 else 2) at h'
      split_ifs at h' with hh
      · simp [hh] at h'
      · exact hh h'
    have hno : ¬ (graph a b c t).Adj u v := by
      intro h
      have h' := h.2
      change max u.1 (if u.1 = 2 then 0 else 2) = 1 ∨
        max u.1 (if u.1 = 2 then 0 else 2) = 3 at h'
      revert h' hu
      generalize u.1 = i
      fin_cases i <;> decide
    have h := (graph a b c t).edist_le_eccent (u := u) (v := v)
    rwa [edist_formula ha hb hc ht, ite_eq_right hne, ite_eq_right hno] at h

private def weight : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2,0,2,0; 0,0,2,0; 2,2,2,0; 0,0,0,1]

private theorem matrix_entry (u v : Vertex a b c t) :
    eccentricityMatrix false (graph a b c t) u v =
      weight u.1 v.1 - (if u = v then weight u.1 u.1 else 0) := by
  classical
  by_cases he : u = v
  · subst v
    simp [eccentricityMatrix,
      D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraCographDistanceGapRefutation.distanceMatrix]
  · have ecc (w : Vertex a b c t) : (graph a b c t).eccent w =
        if w.1 = 3 then 1 else 2 := by
      split_ifs with h
      · exact eccent_final ha hb hc ht w h
      · exact eccent_earlier ha hb hc ht w h
    simp only [eccentricityMatrix,
      D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraCographDistanceGapRefutation.distanceMatrix,
      dist_formula ha hb hc ht, ecc, he, ite_false, Bool.false_eq_true]
    have hadj : (graph a b c t).Adj u v ↔
        max u.1 v.1 = 1 ∨ max u.1 v.1 = 3 := by simp [graph, he]
    rw [hadj]
    generalize u.1 = i
    generalize v.1 = j
    fin_cases i <;> fin_cases j <;> norm_num [weight, he, max_def]

end Graph

section Quotient

variable (n : Fin 4 → ℕ)

private abbrev Tail := Σ i : Fin 4, Fin (n i - 1)

private def splitEquiv (hn : ∀ i, 0 < n i) :
    (Fin 4 ⊕ Tail n) ≃ Σ i : Fin 4, Fin (n i) :=
  ((Equiv.sigmaUnique (Fin 4) (fun _ => Fin 1)).symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib (fun _ : Fin 4 => Fin 1) (fun i => Fin (n i - 1))).symm.trans
      (Equiv.sigmaCongrRight fun i =>
        (finSumFinEquiv (m := 1) (n := n i - 1)).trans (finCongr (by have := hn i; omega))))

private def owner : Fin 4 ⊕ Tail n → Fin 4
  | .inl i => i
  | .inr i => i.1

private theorem splitEquiv_owner (hn : ∀ i, 0 < n i) (u : Fin 4 ⊕ Tail n) :
    (splitEquiv n hn u).1 = owner n u := by
  cases u <;> rfl

private noncomputable def quotient : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (n j : ℝ) * weight i j - if i = j then weight i i else 0

private noncomputable def splitMatrix : Matrix (Fin 4 ⊕ Tail n) (Fin 4 ⊕ Tail n) ℝ :=
  fun u v => weight (owner n u) (owner n v) -
    if u = v then weight (owner n u) (owner n u) else 0

private def incidence : Matrix (Tail n) (Fin 4) ℝ :=
  fun u i => if u.1 = i then 1 else 0

private noncomputable def localDiagonal : Matrix (Tail n) (Tail n) ℝ :=
  Matrix.diagonal fun u => -weight u.1 u.1

private def cross : Matrix (Fin 4) (Tail n) ℝ := fun i u => weight i u.1

private noncomputable def repBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => weight i j - if i = j then weight i i else 0

private def tailRep : Matrix (Tail n) (Fin 4) ℝ := fun u i => weight u.1 i

private noncomputable def tailBlock : Matrix (Tail n) (Tail n) ℝ :=
  fun u v => weight u.1 v.1 - if u = v then weight u.1 u.1 else 0

private theorem split_blocks :
    splitMatrix n = Matrix.fromBlocks repBlock (cross n) (tailRep n) (tailBlock n) := by
  ext (i | i) (j | j) <;>
    simp [splitMatrix, owner, repBlock, cross, tailRep, tailBlock]

private theorem cross_incidence (i j : Fin 4) :
    (cross n * incidence n) i j = ((n j - 1 : ℕ) : ℝ) * weight i j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp [cross, incidence, Finset.sum_ite_eq', mul_comm]

private theorem tail_incidence (u : Tail n) (j : Fin 4) :
    (tailBlock n * incidence n) u j =
      ((n j - 1 : ℕ) : ℝ) * weight u.1 j - if u.1 = j then weight u.1 u.1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [tailBlock, incidence, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_sigma]
    simp [Finset.sum_ite_eq', mul_comm]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

private theorem incidence_mul (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Tail n) (j : Fin 4) :
    (incidence n * M) u j = M u.1 j := by
  simp [Matrix.mul_apply, incidence, ite_mul, Finset.sum_ite_eq]

private theorem incidence_cross (u v : Tail n) :
    (incidence n * cross n) u v = weight u.1 v.1 := by
  simp [Matrix.mul_apply, incidence, cross, ite_mul, Finset.sum_ite_eq]

private theorem split_charpoly (hn : ∀ i, 0 < n i) :
    (splitMatrix n).charpoly =
      (quotient n).charpoly * ∏ i : Fin 4, (X + C (weight i i)) ^ (n i - 1) := by
  classical
  let P : Matrix (Fin 4 ⊕ Tail n) (Fin 4 ⊕ Tail n) ℝ :=
    Matrix.fromBlocks 1 0 (incidence n) 1
  let B : Matrix (Fin 4 ⊕ Tail n) (Fin 4 ⊕ Tail n) ℝ :=
    Matrix.fromBlocks (quotient n) (cross n) 0 (localDiagonal n)
  have hp : P.det ≠ 0 := by simp [P]
  have hDP : splitMatrix n * P = P * B := by
    rw [split_blocks]
    dsimp [P, B]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    refine ⟨?_, trivial, ?_, ?_⟩
    · ext i j : 1
      rw [Matrix.add_apply, cross_incidence]
      simp only [repBlock, quotient]
      rw [Nat.cast_sub (Nat.one_le_of_lt (hn j))]
      push_cast
      ring
    · ext u j : 1
      rw [Matrix.add_apply, tail_incidence, incidence_mul]
      simp only [tailRep, quotient]
      rw [Nat.cast_sub (Nat.one_le_of_lt (hn j))]
      push_cast
      ring
    · ext u v : 1
      rw [Matrix.add_apply, incidence_cross]
      simp only [tailBlock, localDiagonal, Matrix.diagonal_apply]
      split_ifs <;> ring
  rw [Matrix.charpoly_eq_of_mul_eq_mul hp hDP]
  dsimp [B]
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  rw [localDiagonal, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  simp [sub_eq_add_neg]

end Quotient

/-- The monic cubic in the half-eigenvalue, with integer coefficients. -/
noncomputable def cubic (a b c : ℕ) : ℤ[X] :=
  X^3 + (C (-(a : ℤ) - c + 2) * X^2 +
    C (((a : ℤ)-1)*((c : ℤ)-1)-c*a-c*b) * X +
    C ((b : ℤ)*c*((a : ℤ)-1)))

private theorem cubic_degree (a b c : ℕ) : (cubic a b c).natDegree = 3 := by
  unfold cubic
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · compute_degree
    norm_num

private theorem cubic_monic (a b c : ℕ) : (cubic a b c).Monic := by
  unfold cubic
  apply Polynomial.monic_X_pow_add
  compute_degree
  norm_num

/-- The characteristic cubic for the three earlier runs. -/
noncomputable def scaledCubic (a b c : ℕ) : ℝ[X] :=
  X * (X - C (2*((a : ℝ)-1))) * (X - C (2*((c : ℝ)-1))) -
    C (4*(c : ℝ)*a) * X - C (4*(c : ℝ)*b) * (X - C (2*((a : ℝ)-1)))

private theorem quotient_entries (a b c t : ℕ) :
    quotient (sizes a b c t) =
      !![2*((a : ℝ)-1),0,2*(c : ℝ),0;
         0,0,2*(c : ℝ),0;
         2*(a : ℝ),2*(b : ℝ),2*((c : ℝ)-1),0;
         0,0,0,(t : ℝ)-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quotient, sizes, weight] <;> ring

private theorem half_quotient_charpoly (a b c : ℕ) :
    (!![((a : ℤ)-1),0,c; 0,0,c; a,b,((c : ℤ)-1)] :
        Matrix (Fin 3) (Fin 3) ℤ).charpoly = cubic a b c := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, cubic, Polynomial.C_sub, Polynomial.C_mul]
  ring

private theorem quotient_charpoly (a b c t : ℕ) :
    (quotient (sizes a b c t)).charpoly =
      scaledCubic a b c * (X - C ((t : ℝ)-1)) := by
  rw [quotient_entries, Matrix.charpoly, Matrix.det_succ_row _ (3 : Fin 4)]
  simp only [Fin.sum_univ_succ, Matrix.charmatrix_apply, Matrix.of_apply]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Matrix.cons_val_zero, Matrix.cons_val_succ, scaledCubic,
    Polynomial.C_ofNat, Polynomial.C_sub, Polynomial.C_mul]
  ring

private theorem graph_charpoly {a b c t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    (eccentricityMatrix false (graph a b c t)).charpoly =
      scaledCubic a b c * (X - C ((t : ℝ)-1)) *
        ((X + C 2)^(a-1) * X^(b-1) * (X + C 2)^(c-1) * (X + C 1)^(t-1)) := by
  classical
  let n := sizes a b c t
  have hn := sizes_pos ha hb hc ht
  have hE : Matrix.reindex (splitEquiv n hn).symm (splitEquiv n hn).symm
      (eccentricityMatrix false (graph a b c t)) = splitMatrix n := by
    ext u v : 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      matrix_entry ha hb hc ht, splitEquiv_owner, (splitEquiv n hn).injective.eq_iff,
      splitMatrix]
  rw [← Matrix.charpoly_reindex (splitEquiv n hn).symm, hE, split_charpoly n hn,
    quotient_charpoly]
  simp [n, sizes, weight, Fin.prod_univ_succ, mul_assoc]

/-- Connectedness and the full characteristic polynomial, including local multiplicities. -/
theorem spectrum_factor {a b c t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    (graph a b c t).Connected ∧
      (!![((a : ℤ)-1),0,c; 0,0,c; a,b,((c : ℤ)-1)] :
        Matrix (Fin 3) (Fin 3) ℤ).charpoly = cubic a b c ∧
      (eccentricityMatrix false (graph a b c t)).charpoly =
        scaledCubic a b c *
          (X - C ((t : ℝ)-1)) *
          ((X + C 2)^(a-1) * X^(b-1) * (X + C 2)^(c-1) * (X + C 1)^(t-1)) :=
  ⟨connected ha hb hc ht, half_quotient_charpoly a b c, graph_charpoly ha hb hc ht⟩

/-- Every complex root of the real characteristic polynomial is an integer.
This is spectral integrality of a finite real symmetric eccentricity matrix. -/
def integral (a b c t : ℕ) : Prop :=
  ∀ lambda : ℂ, aeval lambda (eccentricityMatrix false (graph a b c t)).charpoly = 0 →
    ∃ z : ℤ, lambda = (z : ℂ)

private theorem scaled_eval (a b c : ℕ) (lambda : ℂ) :
    aeval lambda (scaledCubic a b c) = 8 * aeval (lambda/2) (cubic a b c) := by
  norm_num [scaledCubic, cubic, map_ofNat]
  ring

private theorem half_integer_root {a b c : ℕ} {z : ℂ}
    (hz : aeval z (cubic a b c) = 0) (h : ∃ m : ℤ, 2*z = (m : ℂ)) :
    ∃ m : ℤ, z = (m : ℂ) := by
  suffices hmem : z ∈ Set.range Int.cast by
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, hm.symm⟩
  apply (IsIntegral.mem_range_ratCast_iff
    (show IsIntegral ℤ z from ⟨cubic a b c, cubic_monic a b c, hz⟩)).mp
  obtain ⟨m, hm⟩ := h
  refine ⟨(m : ℚ)/2, ?_⟩
  push_cast
  linear_combination -hm / 2

private theorem integer_roots_iff {a b c t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    integral a b c t ↔ ∀ y : ℂ, aeval y (cubic a b c) = 0 →
      ∃ z : ℤ, y = (z : ℂ) := by
  unfold integral
  rw [(spectrum_factor ha hb hc ht).2.2]
  constructor
  · intro h y hy
    apply half_integer_root hy
    apply h
    simp only [map_mul, scaled_eval]
    rw [show 2*y/2 = y by ring, hy]
    simp
  · intro h lambda hlambda
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, scaled_eval,
      mul_eq_zero] at hlambda
    rcases hlambda with ((hq | ht') | (((h₁ | h₂) | h₃) | h₄))
    · rcases hq with hzero | hroot
      · norm_num at hzero
      · obtain ⟨z, hz⟩ := h _ hroot
        refine ⟨2*z, ?_⟩
        push_cast
        linear_combination 2*hz
    · refine ⟨(t : ℤ)-1, ?_⟩
      push_cast
      simpa using sub_eq_zero.mp ht'
    · refine ⟨-2, ?_⟩
      have h0 := eq_zero_of_pow_eq_zero h₁
      norm_num at h0 ⊢
      linear_combination h0
    · exact ⟨0, by simpa using eq_zero_of_pow_eq_zero h₂⟩
    · refine ⟨-2, ?_⟩
      have h0 := eq_zero_of_pow_eq_zero h₃
      norm_num at h0 ⊢
      linear_combination h0
    · refine ⟨-1, ?_⟩
      have h0 := eq_zero_of_pow_eq_zero h₄
      norm_num at h0 ⊢
      linear_combination h0

private theorem integer_roots_split (a b c : ℕ) :
    (∀ y : ℂ, aeval y (cubic a b c) = 0 → ∃ z : ℤ, y = (z : ℂ)) ↔
      ∃ r s u : ℤ, cubic a b c = (X-C r)*(X-C s)*(X-C u) := by
  let p := (cubic a b c).map (Int.castRingHom ℂ)
  have hm : p.Monic := (cubic_monic a b c).map _
  have hd : p.natDegree = 3 := by
    exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective _).trans (cubic_degree a b c)
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = 3 := hsplit.natDegree_eq_card_roots.symm.trans hd
  constructor
  · intro h
    obtain ⟨r,s,u,hr⟩ := Multiset.card_eq_three.mp hcard
    have root (x : ℂ) (hx : x ∈ p.roots) : ∃ z : ℤ, x = (z : ℂ) := by
      apply h
      have he := (Polynomial.mem_roots hm.ne_zero).mp hx
      simpa [p, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using he
    obtain ⟨r',hr'⟩ := root r (by rw [hr]; simp)
    obtain ⟨s',hs'⟩ := root s (by rw [hr]; simp)
    obtain ⟨u',hu'⟩ := root u (by rw [hr]; simp)
    refine ⟨r',s',u', ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have hp := hsplit.eq_prod_roots_of_monic hm
    rw [hr] at hp
    simpa [p, hr', hs', hu', mul_assoc] using hp
  · rintro ⟨r,s,u,h⟩ y hy
    rw [h] at hy
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at hy
    rcases hy with (hr | hs) | hu
    · exact ⟨r, sub_eq_zero.mp hr⟩
    · exact ⟨s, sub_eq_zero.mp hs⟩
    · exact ⟨u, sub_eq_zero.mp hu⟩

/-- Integrality is equivalent to complete integer splitting of the monic cubic. -/
theorem integral_iff_cubic {a b c t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    integral a b c t ↔ ∃ r s u : ℤ,
      cubic a b c = (X-C r)*(X-C s)*(X-C u) :=
  (integer_roots_iff ha hb hc ht).trans (integer_roots_split a b c)

private theorem factor_expand (r s u : ℤ) :
    (X-C r)*(X-C s)*(X-C u) =
      X^3 + (C (-(r+s+u))*X^2 + C (r*s+r*u+s*u)*X + C (-(r*s*u))) := by
  simp
  ring

private theorem vieta (a b c : ℕ) (r s u : ℤ) :
    cubic a b c = (X-C r)*(X-C s)*(X-C u) ↔
      r+s+u = (a : ℤ)+c-2 ∧
      r*s+r*u+s*u = ((a : ℤ)-1)*((c : ℤ)-1)-c*a-c*b ∧
      r*s*u = -(b : ℤ)*c*((a : ℤ)-1) := by
  rw [factor_expand]
  constructor
  · intro h
    have h₂ := congrArg (fun q : ℤ[X] => q.coeff 2) h
    have h₁ := congrArg (fun q : ℤ[X] => q.coeff 1) h
    have h₀ := congrArg (fun q : ℤ[X] => q.coeff 0) h
    simp only [cubic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h₂ h₁ h₀
    norm_num at h₂ h₁ h₀
    exact ⟨by linarith, h₁.symm, by linarith⟩
  · rintro ⟨h₂,h₁,h₀⟩
    unfold cubic
    rw [h₂, h₁, show -(r*s*u) = (b : ℤ)*c*((a : ℤ)-1) by linarith]
    congr 3
    ring

/-- The complete Diophantine criterion. When a > 1, the three roots
are nonzero signed divisors of bc(a-1), so the search is finite. -/
theorem integral_iff_diophantine {a b c t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    integral a b c t ↔ ∃ r s u : ℤ,
      r+s+u = (a : ℤ)+c-2 ∧
      r*s+r*u+s*u = ((a : ℤ)-1)*((c : ℤ)-1)-c*a-c*b ∧
      r*s*u = -(b : ℤ)*c*((a : ℤ)-1) := by
  rw [integral_iff_cubic ha hb hc ht]
  simp only [vieta]

private theorem quadratic_square (h P : ℤ) :
    (∃ r s : ℤ, r+s = h ∧ r*s = P) ↔
      ∃ q : ℤ, q^2 = h^2-4*P := by
  constructor
  · rintro ⟨r,s,hs,hp⟩
    refine ⟨r-s, ?_⟩
    rw [← hs, ← hp]
    ring
  · rintro ⟨q,hq⟩
    have hmod : q % 2 = h % 2 := by
      have hmod' := congrArg (fun z : ℤ => z % 4) hq
      rw [Int.sub_emod, Int.mul_emod, Int.sq_emod_four, Int.sq_emod_four,
        Int.emod_self, zero_mul, Int.zero_emod, sub_zero] at hmod'
      omega
    let r := (h+q)/2
    let s := (h-q)/2
    have hr : 2*r = h+q := by dsimp [r]; omega
    have hs : 2*s = h-q := by dsimp [s]; omega
    refine ⟨r,s,by linarith,?_⟩
    have hprod : 4*(r*s) = (h+q)*(h-q) := by rw [← hr, ← hs]; ring
    nlinarith only [hprod, hq]

/-- The first independent run may be a singleton. Its criterion is a square
discriminant, with no additional parity assumption. -/
theorem integral_iff_singleton {b c t : ℕ}
    (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    integral 1 b c t ↔ ∃ q : ℤ,
      q^2 = ((c : ℤ)-1)^2+4*c*(1+(b : ℤ)) := by
  rw [integral_iff_diophantine (by decide : 0 < (1:ℕ)) hb hc ht]
  have hquad := quadratic_square ((c : ℤ)-1) (-(c : ℤ)*(1+b))
  have hd : ((c : ℤ)-1)^2 - 4*(-(c : ℤ)*(1+b)) =
      ((c : ℤ)-1)^2+4*c*(1+(b : ℤ)) := by ring
  rw [hd] at hquad
  constructor
  · rintro ⟨r,s,u,hs,hp,hz⟩
    norm_num at hs hp hz
    apply hquad.mp
    rcases hz with h | h
    · rcases h with h | h
      · subst r
        exact ⟨s,u,by linarith,by linarith⟩
      · subst s
        exact ⟨r,u,by linarith,by linarith⟩
    · subst u
      exact ⟨r,s,by linarith,by linarith⟩
  · intro h
    obtain ⟨r,s,hs,hp⟩ := hquad.mpr h
    exact ⟨r,s,0,by norm_num; linarith,by norm_num; linarith,by simp⟩

/-- The printed triple would be a solution for at least one positive final clique. -/
def printedTripleClaim : Prop := ∃ t : ℕ, 0 < t ∧ integral 7 5 6 t

private theorem no_printed_root (z : ℤ) :
    z^3-11*z^2-42*z+180 ≠ 0 := by
  intro hz
  have hmod := congrArg (fun x : ℤ => (x : ZMod 11)) hz
  push_cast at hmod
  have hres : ∀ x : ZMod 11, x^3+2*x+4 ≠ 0 := by decide
  apply hres (z : ZMod 11)
  have h11 : (11 : ZMod 11) = 0 := by decide
  have h42 : (42 : ZMod 11) = -2 := by decide
  have h180 : (180 : ZMod 11) = 4 := by decide
  rw [h11, h42, h180] at hmod
  linear_combination hmod

/-- No positive final-clique size makes the printed triple integral. -/
theorem not_printedTripleClaim : ¬ printedTripleClaim := by
  rintro ⟨t,ht,hi⟩
  obtain ⟨r,s,u,hr⟩ := (integral_iff_cubic (by decide) (by decide) (by decide) ht).mp hi
  have he := congrArg (Polynomial.eval r) hr
  norm_num [cubic] at he
  exact no_printed_root r (by linarith)

private theorem family_vieta (k : ℕ) (hk : 1 ≤ k) :
    let a := 2*k^2-1
    let b := k^2*(4*k^2-1)
    cubic a b 1 =
      (X-C (-(a : ℤ)-1))*(X-C ((a : ℤ)-k))*(X-C ((a : ℤ)+k)) := by
  dsimp
  have hk' : 1 ≤ k^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul hk hk
  have hk'' : 1 ≤ 4*k^2 := by omega
  apply (vieta _ _ _ _ _ _).mpr
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*k^2), Nat.cast_sub hk'']
  constructor
  · ring
  constructor <;> ring

/-- An explicit unbounded family indexed by positive naturals, with its exact cubic
factorization. Every positive final clique works, and the first run is at least k. -/
theorem infinite_family (k : ℕ) (hk : 1 ≤ k) :
    let a := 2*k^2-1
    let b := k^2*(4*k^2-1)
    0 < a ∧ 0 < b ∧ k ≤ a ∧
      cubic a b 1 = (X-C (-(a : ℤ)-1))*(X-C ((a : ℤ)-k))*(X-C ((a : ℤ)+k)) ∧
      (∀ t : ℕ, 0 < t → integral a b 1 t) := by
  dsimp
  have hk2 : k ≤ k^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hk
  have ha : 0 < 2*k^2-1 := by omega
  have hb : 0 < k^2*(4*k^2-1) := by
    exact Nat.mul_pos (by omega) (by omega)
  have hfactor := family_vieta k hk
  refine ⟨ha,hb,by omega,hfactor,fun t ht => ?_⟩
  exact (integral_iff_cubic ha hb (by decide) ht).mpr
    ⟨_,_,_,hfactor⟩

end MannaMandalTuraThresholdIntegrality
