/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Almost every unlabeled cograph has a Laplacian-cospectral cograph mate. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.CographHierarchyRadius
import D5.S3.Combinatorics.SpectralGraph.CographDistanceCotree

/-! # Laplacian cospectral mates of unlabeled cographs -/

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

open Filter Matrix Polynomial SimpleGraph
open scoped Topology

noncomputable section
attribute [local instance] Classical.propDecidable

/-- For a connected graph this is the diagonal of transmissions minus the
matrix of native shortest-path distances, with entries in the integers. -/
def distanceLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  diagonal (fun i => ∑ j, (G.dist i j : ℤ)) - Matrix.of (fun i j => (G.dist i j : ℤ))

private theorem distanceLaplacian_entry {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (hp : G.IsP4Free) (i j : Fin n) :
    distanceLaplacian G i j = (if i = j then (2 * n : ℤ) else 0) - 2 - G.lapMatrix ℤ i j := by
  have hdist (v : Fin n) : (G.dist i v : ℤ) =
      2 - (if v = i then 2 else 0) - G.adjMatrix ℤ i v := by
    rw [CographDistanceCotree.dist_eq hc hp.not_pathGraph_four_isIndContained]
    by_cases hv : v = i
    · subst v
      simp
    by_cases ha : G.Adj i v <;> norm_num [hv, Ne.symm hv, ha, adjMatrix_apply]
  have hsum : ∑ v, (G.dist i v : ℤ) = 2 * n - 2 - G.degree i := by
    simp only [hdist, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simpa [mulVec, dotProduct, mul_comm] using
      congrArg (fun s : ℤ => (2 * n : ℤ) - 2 - s)
        (show (G.adjMatrix ℤ *ᵥ 1) i = G.degree i by
          simp [adjMatrix_mulVec_apply])
  by_cases hij : i = j
  · subst j
    simp [distanceLaplacian, lapMatrix, degMatrix, hsum]
  · simp [distanceLaplacian, lapMatrix, degMatrix, hdist, hij, Ne.symm hij]
    ring

private theorem distanceLaplacian_charpoly_identity {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (hp : G.IsP4Free) :
    (X - C (2 * n : ℤ)) * (distanceLaplacian G).charpoly =
      X * ((-1) ^ n * (lapCharpoly G).comp (C (2 * n : ℤ) - X)) := by
  obtain ⟨a⟩ := hc.nonempty
  have h := reflected_charpoly_identity (G.lapMatrix ℤ) (distanceLaplacian G) a (2 * n) 2
    (fun i => by simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℤ) i)
    (fun i => by simp [distanceLaplacian, diagonal_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq]) (distanceLaplacian_entry hc hp)
  simpa [lapCharpoly_eq] using h

/-- Corollary 9.2(c), in characteristic-polynomial form at the same order. -/
theorem distanceLaplacian_charpoly_eq_iff {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hcG : G.Connected) (hcH : H.Connected) (hpG : G.IsP4Free) (hpH : H.IsP4Free) :
    (distanceLaplacian G).charpoly = (distanceLaplacian H).charpoly ↔
      lapCharpoly G = lapCharpoly H := by
  have hG := distanceLaplacian_charpoly_identity hcG hpG
  have hH := distanceLaplacian_charpoly_identity hcH hpH
  constructor
  · intro h
    rw [h] at hG
    have he := mul_left_cancel₀ X_ne_zero (hG.symm.trans hH)
    have hcomp := mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) he
    let f : ℤ[X] := C (2 * (n : ℤ)) - X
    change (lapCharpoly G).comp f = (lapCharpoly H).comp f at hcomp
    have hf : f.comp f = X := by
      dsimp only [f]
      rw [sub_comp, C_comp, X_comp, sub_sub_cancel]
    have hback : ((lapCharpoly G).comp f).comp f = ((lapCharpoly H).comp f).comp f :=
      congrArg (fun p : ℤ[X] => p.comp f) hcomp
    simp only [comp_assoc, hf, comp_X] at hback
    exact hback
  · intro h
    rw [h] at hG
    exact mul_left_cancel₀ (X_sub_C_ne_zero _) (hG.trans hH.symm)

/-- The distance Laplacian polynomial of a connected class, extended by zero
on disconnected classes. Only the connected restriction enters the count. -/
def classDistanceLaplacianCharpoly {n : ℕ} : CographClass n → ℤ[X] :=
  Quotient.lift (fun G => if G.val.Connected then (distanceLaplacian G.val).charpoly else 0)
    (by
      rintro G H ⟨e⟩
      by_cases hc : G.val.Connected
      · have hc' := e.connected_iff.mp hc
        simp only [ite_eq_left hc, ite_eq_left hc']
        exact (distanceLaplacian_charpoly_eq_iff hc hc' G.property H.property).mpr
          (lap_charpoly_iso e)
      · simp [hc, show ¬ H.val.Connected from fun h => hc (e.connected_iff.mpr h)])

private theorem class_distance_eq_iff {n : ℕ} {c d : CographClass n}
    (hc : classConnected c) (hd : classConnected d) :
    classDistanceLaplacianCharpoly c = classDistanceLaplacianCharpoly d ↔
      classLapCharpoly c = classLapCharpoly d := by
  induction c using Quotient.inductionOn with
  | h G =>
    induction d using Quotient.inductionOn with
    | h H =>
      simpa [classDistanceLaplacianCharpoly, classLapCharpoly,
        ite_eq_left (show G.val.Connected from hc),
        ite_eq_left (show H.val.Connected from hd)] using
        distanceLaplacian_charpoly_eq_iff (G := G.val) (H := H.val) hc hd G.property H.property

/-- Singleton fibers within the connected unlabeled population. -/
abbrev SingletonDistanceLaplacianFiber (n : ℕ) :=
  {c : CographClass n // classConnected c ∧
    ∀ d, classConnected d → classDistanceLaplacianCharpoly d = classDistanceLaplacianCharpoly c →
      d = c}

private theorem singleton_distance_count (n : ℕ) :
    Nat.card (SingletonDistanceLaplacianFiber n) =
      Nat.card (SingletonLapFiber (@classConnected n)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun ⟨hc, hs⟩ => ⟨hc, fun d hd h => hs d hd ((class_distance_eq_iff hd hc).mpr h)⟩,
     fun ⟨hc, hs⟩ => ⟨hc, fun d hd h => hs d hd ((class_distance_eq_iff hd hc).mp h)⟩⟩)

/-- The first sentence of Manna, Mandal and Tura, Open Problem 14.7, under
the uniform measure on isomorphism classes at each order. -/
theorem result : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    (Nat.card (SingletonLapFiber (n := n) (fun _ => True)) : ℝ) <
        ε * Nat.card (CographClass n) ∧
    (Nat.card (SingletonLapFiber (@classConnected n)) : ℝ) <
        ε * Nat.card (ConnectedCographClass n) ∧
    (Nat.card (SingletonDistanceLaplacianFiber n) : ℝ) <
        ε * Nat.card (ConnectedCographClass n) := by
  intro ε hε
  obtain ⟨_, _, hconn, hfull⟩ := seven_leaf_singleton_proportions_tendsto_zero
  have h := ((tendsto_order.1 hfull).2 ε hε).and
    (((tendsto_order.1 hconn).2 ε hε).and (eventually_ge_atTop (2 : ℕ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, (hN N le_rfl).2.2, fun n hn => ?_⟩
  obtain ⟨hf, hc, hn₂⟩ := hN n hn
  have hH := hierarchy_count_pos (show 0 < n by omega)
  have hcPos : 0 < (Nat.card (ConnectedCographClass n) : ℝ) := by
    rw [(cograph_population_counts hn₂).1]
    exact_mod_cast hH
  have hfPos : 0 < (Nat.card (CographClass n) : ℝ) := by
    rw [(cograph_population_counts hn₂).2, Nat.cast_mul]
    positivity
  have hc' := (div_lt_iff₀ hcPos).mp hc
  exact ⟨(div_lt_iff₀ hfPos).mp hf, hc', by rwa [singleton_distance_count]⟩

#print axioms distanceLaplacian_charpoly_eq_iff
#print axioms result

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
