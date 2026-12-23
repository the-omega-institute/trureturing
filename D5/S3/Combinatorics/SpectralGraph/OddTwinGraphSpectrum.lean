/- GID: D5/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/OddTwinGraphSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simple Laplacian spectrum for the doubled antiregular graph with a root attachment. -/

module

public import D5.S3.Combinatorics.SpectralGraph.TwinGraphQuotient
public import D5.S3.Combinatorics.SpectralGraph.AntiregularLaplacian
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Odd-order Laplacian spectrum for Aguilar's twin-graph construction

The graph Laplacian is conjugate to the product of its pair-constant quotient
and the diagonal action on pair differences. The antiregular degrees determine
the diagonal labels, which are separated from the quotient spectrum by the
rank-one update and the integral determinant obstruction.
-/

@[expose] public section

noncomputable section

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

open Matrix SimpleGraph Module.End
open scoped BigOperators

/-- Enable the internal edge at degrees at least the ceiling of half the base order.
The graph's internal-edge rule exempts the root. -/
def oddExtra {k : ℕ} (i : Fin k) : Prop :=
  (k + 1) / 2 ≤ (antiregular k).degree i

instance {k : ℕ} : DecidablePred (@oddExtra k) :=
  fun i => inferInstanceAs (Decidable ((k + 1) / 2 ≤ (antiregular k).degree i))

abbrev oddAntiregularGraph (n : ℕ) : SimpleGraph (OddVertex (Fin (n + 2))) :=
  oddGraph (antiregular (n + 2)) 0 oddExtra

private abbrev oddPairLabel {n : ℕ} (i : Fin (n + 2)) : ℕ :=
  pairEigenvalue (antiregular (n + 2)) 0 oddExtra i

private theorem oddPairLabel_root (n : ℕ) :
    oddPairLabel (0 : Fin (n + 2)) = 2 * ((n + 2) / 2) + 1 := by
  simp [pairEigenvalue, internalEdge, root_degree]

private theorem oddPairLabel_nonroot {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    oddPairLabel i = 2 * ((antiregular (n + 2)).degree i +
      if (n + 3) / 2 ≤ (antiregular (n + 2)).degree i then 1 else 0) := by
  by_cases h : (n + 3) / 2 ≤ (antiregular (n + 2)).degree i
  · simp [pairEigenvalue, internalEdge, oddExtra, hi, h]
    omega
  · simp [pairEigenvalue, internalEdge, oddExtra, hi, h]

private theorem nonroot_degree_bounds {n : ℕ} (i : Fin (n + 2)) :
    1 ≤ (antiregular (n + 2)).degree i ∧ (antiregular (n + 2)).degree i < n + 2 := by
  constructor
  · exact degree_pos n i
  · simpa only [Fintype.card_fin] using (antiregular (n + 2)).degree_lt_card_verts i

private theorem oddPairLabel_nonroot_range (n : ℕ) (t : ℕ) :
    (∃ i : Fin (n + 2), i ≠ 0 ∧ oddPairLabel i = t) ↔
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ n + 2 ∧ d ≠ (n + 3) / 2 ∧ t = 2 * d := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hb := nonroot_degree_bounds i
    rw [oddPairLabel_nonroot hi]
    split
    · exact ⟨_, by omega, by omega, by omega, rfl⟩
    · exact ⟨_, by omega, by omega, by omega, rfl⟩
  · rintro ⟨d, hd, hdk, hdm, rfl⟩
    by_cases h : d < (n + 3) / 2
    · obtain ⟨i, ⟨hi, hdi⟩, _⟩ := (nonroot_degree_unique n d).mp ⟨hd, by omega⟩
      refine ⟨i, hi, ?_⟩
      rw [oddPairLabel_nonroot hi, hdi, ite_eq_right (by omega)]
      simp
    · obtain ⟨i, ⟨hi, hdi⟩, _⟩ := (nonroot_degree_unique n (d - 1)).mp ⟨by omega, by omega⟩
      refine ⟨i, hi, ?_⟩
      rw [oddPairLabel_nonroot hi, hdi, ite_eq_left (by omega)]
      omega


private theorem oddPairLabel_injective (n : ℕ) : Function.Injective (@oddPairLabel n) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    by_contra hj
    rw [oddPairLabel_root, oddPairLabel_nonroot (Ne.symm hj)] at hij
    omega
  by_cases hj : j = 0
  · subst j
    rw [oddPairLabel_nonroot hi, oddPairLabel_root] at hij
    omega
  have heq : (antiregular (n + 2)).degree i = (antiregular (n + 2)).degree j := by
    rw [oddPairLabel_nonroot hi, oddPairLabel_nonroot hj] at hij
    split at hij <;> split at hij <;> omega
  obtain ⟨v, _, hv⟩ := (nonroot_degree_unique n _).mp (nonroot_degree_bounds i)
  exact (hv i ⟨hi, rfl⟩).trans (hv j ⟨hj, heq.symm⟩).symm

section Blocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pair averages and half-differences supply coordinates on the doubled graph. -/
private def oddPairCoords :
    ((Option V → ℝ) × (V → ℝ)) ≃ₗ[ℝ] (OddVertex V → ℝ) where
  toFun x
    | none => x.1 none
    | some (i, v) => if i = 0 then x.1 (some v) + x.2 v else x.1 (some v) - x.2 v
  invFun x :=
    (fun o => o.elim (x none) (fun v => (x (copy 0 v) + x (copy 1 v)) / 2),
      fun v => (x (copy 0 v) - x (copy 1 v)) / 2)
  left_inv x := by
    apply Prod.ext
    · funext o
      cases o <;> simp [copy]
    · funext v
      simp [copy]
  right_inv x := by
    funext o
    rcases o with _ | ⟨i, v⟩
    · rfl
    · fin_cases i <;> simp [copy] <;> ring
  map_add' x y := by
    funext o
    rcases o with _ | ⟨i, v⟩
    · rfl
    · by_cases hi : i = 0 <;> simp [hi] <;> ring
  map_smul' a x := by
    funext o
    rcases o with _ | ⟨i, v⟩
    · rfl
    · by_cases hi : i = 0 <;> simp [hi] <;> ring

private theorem oddPairCoords_eq (x : (Option V → ℝ) × (V → ℝ)) :
    oddPairCoords x = pairConstantLift x.1 + ∑ v, x.2 v • pairDifference v := by
  funext o
  rcases o with _ | ⟨i, v⟩
  · simp [oddPairCoords, pairConstantLift, pairDifference, copy]
  · fin_cases i <;>
      simp [oddPairCoords, pairConstantLift, pairDifference, copy, Pi.single_apply, sub_eq_add_neg]

variable (H : SimpleGraph V) [DecidableRel H.Adj] (r : V)
  (extra : V → Prop) [DecidablePred extra]

/-- The two invariant blocks give the exact factorization of the odd graph characteristic polynomial. -/
private theorem oddGraph_charpoly_factor :
    ((oddGraph H r extra).lapMatrix ℝ).charpoly =
      (pairQuotient (H.lapMatrix ℝ) r).charpoly *
        (diagonal fun v => (pairEigenvalue H r extra v : ℝ)).charpoly := by
  let A := ((oddGraph H r extra).lapMatrix ℝ).mulVecLin
  let Q := (pairQuotient (H.lapMatrix ℝ) r).mulVecLin
  let D := (diagonal fun v => (pairEigenvalue H r extra v : ℝ)).mulVecLin
  have h : oddPairCoords.conj (Q.prodMap D) = A := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply]
    let y := oddPairCoords.symm x
    change oddPairCoords (Q y.1, D y.2) = A x
    rw [← oddPairCoords.apply_symm_apply x]
    change oddPairCoords (Q y.1, D y.2) = A (oddPairCoords y)
    rw [oddPairCoords_eq, oddPairCoords_eq, map_add, map_sum]
    congr 1
    · exact (lapMatrix_mulVec_pairConstantLift H r extra y.1).symm
    · apply Finset.sum_congr rfl
      intro v _
      rw [map_smul]
      have he := lapMatrix_mulVec_pairDifference (R := ℝ) H r extra v
      change A (pairDifference v) = _ at he
      rw [he, smul_smul]
      change ((diagonal fun v => (pairEigenvalue H r extra v : ℝ)) *ᵥ y.2) v • _ = _
      rw [mulVec_diagonal, mul_comm]
  have hc := LinearEquiv.charpoly_conj oddPairCoords (Q.prodMap D)
  rw [h, LinearMap.charpoly_prodMap] at hc
  simpa [A, Q, D] using hc

end Blocks

/-- Each nonroot label is a positive eigenvalue of twice the base Laplacian. -/
private theorem oddPairLabel_nonroot_mem_scaled_spectrum {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ 0) :
    0 < (oddPairLabel i : ℝ) ∧
      HasEigenvalue ((2 • (antiregular (n + 2)).lapMatrix ℝ).mulVecLin) (oddPairLabel i : ℝ) := by
  obtain ⟨d, hd, hdk, hdm, ht⟩ := (oddPairLabel_nonroot_range n _).mp ⟨i, hi, rfl⟩
  have hbase : (d : ℝ) ∈ spectrum ℝ ((antiregular (n + 2)).lapMatrix ℝ) := by
    rw [spectrum_exact _ (by omega)]
    exact ⟨d, hdk, hdm, rfl⟩
  rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum] at hbase
  obtain ⟨x, hx, hx0⟩ := hbase.exists_hasEigenvector
  have he : (antiregular (n + 2)).lapMatrix ℝ *ᵥ x = (d : ℝ) • x := mem_eigenspace_iff.mp hx
  rw [ht, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by positivity, hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_, hx0⟩⟩
  change (2 • (antiregular (n + 2)).lapMatrix ℝ) *ᵥ x = (2 * (d : ℝ)) • x
  rw [smul_mulVec, he, two_nsmul, two_mul, add_smul]

private theorem roots_pairDiagonal {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) :
    (diagonal f).charpoly.roots = Finset.univ.val.map f := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i)

/-- The rank-one theorem supplies the two quotient inputs for the odd graph.
The root label is separately excluded by the mod-four determinant. -/
private theorem oddAntiregularGraph_simple_spectrum_of_quotient (n : ℕ)
    (hs : let M := apexRankOne (2 • (antiregular (n + 2)).lapMatrix ℝ) 0 (-Real.sqrt 2)
      M.charpoly.roots.Nodup)
    (hsep : let L := 2 • (antiregular (n + 2)).lapMatrix ℝ
      ∀ t : ℝ, 0 < t → HasEigenvalue L.mulVecLin t →
        ¬ HasEigenvalue (apexRankOne L 0 (-Real.sqrt 2)).mulVecLin t) :
    ((oddAntiregularGraph n).lapMatrix ℝ).charpoly.Splits ∧
      ((oddAntiregularGraph n).lapMatrix ℝ).charpoly.roots.Nodup := by
  let H := antiregular (n + 2)
  let Q := pairQuotient (H.lapMatrix ℝ) 0
  let M := apexRankOne (2 • H.lapMatrix ℝ) 0 (-Real.sqrt 2)
  let D := diagonal fun i : Fin (n + 2) => (oddPairLabel i : ℝ)
  let P := ((oddAntiregularGraph n).lapMatrix ℝ).charpoly
  have hfac : P = Q.charpoly * D.charpoly := oddGraph_charpoly_factor H 0 oddExtra
  have hQ : Q.charpoly = M.charpoly := pairQuotient_charpoly_apexRankOne (H.lapMatrix ℝ) 0
  refine ⟨?_, ?_⟩
  · exact ((oddAntiregularGraph n).posSemidef_lapMatrix ℝ).isHermitian.splits_charpoly
  · rw [show ((oddAntiregularGraph n).lapMatrix ℝ).charpoly = P from rfl, hfac,
      Polynomial.roots_mul (mul_ne_zero Q.charpoly_monic.ne_zero D.charpoly_monic.ne_zero),
      Multiset.nodup_add, hQ, roots_pairDiagonal]
    refine ⟨hs, Fintype.nodup_map_univ_iff_injective.mpr ?_, Multiset.disjoint_left.mpr ?_⟩
    · intro i j hij
      change (oddPairLabel i : ℝ) = (oddPairLabel j : ℝ) at hij
      exact oddPairLabel_injective n (by exact_mod_cast hij)
    · intro t ht htd
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp htd
      have htM : (oddPairLabel i : ℝ) ∈ spectrum ℝ M := Matrix.mem_spectrum_of_isRoot_charpoly
        (Polynomial.isRoot_of_mem_roots ht)
      by_cases hi : i = 0
      · subst i
        apply rootPair_not_mem_quotient_spectrum H 0 oddExtra
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, show pairQuotient (H.lapMatrix ℝ) 0 = Q from rfl, hQ]
        exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp htM
      · have he := oddPairLabel_nonroot_mem_scaled_spectrum hi
        apply hsep _ he.1 he.2
        exact hasEigenvalue_iff_mem_spectrum.mpr (Matrix.spectrum_toLin' M ▸ htM)

/-- The quotient assumptions follow from the antiregular root condition and the
rank-one theorem. -/
private theorem oddAntiregularGraph_simple_spectrum (n : ℕ) :
    ((oddAntiregularGraph n).lapMatrix ℝ).charpoly.Splits ∧
      ((oddAntiregularGraph n).lapMatrix ℝ).charpoly.roots.Nodup := by
  let H := antiregular (n + 2)
  let L := 2 • H.lapMatrix ℝ
  have hL : L.PosSemidef := by
    simpa only [L, two_nsmul] using (H.posSemidef_lapMatrix ℝ).add (H.posSemidef_lapMatrix ℝ)
  have hConnected : H.Connected := connected (n + 1)
  have hScale (x : Fin (n + 2) → ℝ) :
      L *ᵥ x = (2 : ℝ) • (H.lapMatrix ℝ *ᵥ x) := by
    rw [show L = 2 • H.lapMatrix ℝ from rfl, smul_mulVec, two_nsmul, two_smul]
  have hKer : LinearMap.ker L.mulVecLin = ℝ ∙ (fun _ : Fin (n + 2) => (1 : ℝ)) := by
    ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, hScale, smul_eq_zero_iff_right (by norm_num),
      H.lapMatrix_mulVec_eq_zero_iff_forall_reachable, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, ?_⟩
      funext i
      simpa using hx 0 i (hConnected 0 i)
    · rintro ⟨a, rfl⟩
      simp
  have hRoot (t : ℝ) (_ : 0 < t) (x : Fin (n + 2) → ℝ)
      (he : L *ᵥ x = t • x) (hx : x ≠ 0) : x 0 ≠ 0 := by
    apply eigenvector_root_ne_zero hx
    rw [hScale] at he
    have he' := congrArg (fun z : Fin (n + 2) → ℝ => (2⁻¹ : ℝ) • z) he
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul,
      div_eq_inv_mul] using he'
  have h := apexRankOne_simple_spectrum L (0 : Fin (n + 2))
    (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))) hL hKer hRoot
  exact oddAntiregularGraph_simple_spectrum_of_quotient n h.2.2.1 h.2.2.2.2.2

/-- The odd graph's eigenspaces have dimension at most one, as needed for coning. -/
theorem oddAntiregularGraph_eigenspaces_le_one (n : ℕ) (t : ℝ) :
    Module.finrank ℝ (eigenspace ((oddAntiregularGraph n).lapMatrix ℝ).mulVecLin t) ≤ 1 := by
  have h := LinearMap.finrank_eigenspace_le ((oddAntiregularGraph n).lapMatrix ℝ).mulVecLin t
  rw [Matrix.charpoly_mulVecLin, ← Polynomial.count_roots] at h
  exact h.trans (Multiset.nodup_iff_count_le_one.mp
    (oddAntiregularGraph_simple_spectrum n).2 t)

end D5.S3.Combinatorics.SpectralGraph.Aguilar
