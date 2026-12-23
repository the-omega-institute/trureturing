/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.Partition.Basic, mathlib/module/Mathlib.Data.List.GetD]
   utility: none
   digest: Every nonhook partition has a stable negative chromatic Schur coefficient. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Nonhook
import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Stability
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.GetD

/-!
# Kravitz's nonhook Schur coefficient question

The nonhook condition is read from the second part of the decreasing
list of parts of Mathlib's `Nat.Partition`. The conclusion computes the
coefficient for the same complete multipartite graph at every finite
color cutoff from the length of the partition onward.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

private theorem antitone_padZeros {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a) (extra : ℕ) :
    Antitone (padZeros a extra) := by
  induction extra with
  | zero => exact ha
  | succ extra ih =>
    change Antitone (Fin.snoc (padZeros a extra) 0)
    intro i j hij
    cases j using Fin.lastCases with
    | last => simp
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
      | cast i =>
        simpa only [Fin.snoc_castSucc] using ih (Fin.castSucc_le_castSucc_iff.mp hij)

private theorem partition_tuple {size : ℕ} (part : Nat.Partition size)
    (h : 2 ≤ (part.parts.sort (· ≥ ·)).getD 1 0) :
    ∃ (k : ℕ) (lam : Fin (k + 2) → ℕ),
      List.ofFn lam = part.parts.sort (· ≥ ·) ∧ Antitone lam ∧
      (∀ i, 0 < lam i) ∧ 2 ≤ lam 1 ∧ (∑ i, lam i) = size := by
  let s := part.parts.sort (· ≥ ·)
  have hlen : 2 ≤ s.length := by
    by_contra hn
    have hz := List.getD_eq_default (l := s) (d := 0) (n := 1) (by omega)
    change 2 ≤ s.getD 1 0 at h
    omega
  let k := s.length - 2
  have hk : k + 2 = s.length := by dsimp [k]; omega
  let lam (i : Fin (k + 2)) := s.get (Fin.cast hk i)
  have hlist : List.ofFn lam = s := by
    apply List.ext_getElem
    · simpa using hk
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl
  have hanti : Antitone lam := by
    intro i j hij
    have hs : s.SortedGE := (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE
    exact hs.antitone_get (show Fin.cast hk i ≤ Fin.cast hk j from hij)
  refine ⟨k, lam, hlist, hanti, ?_, ?_, ?_⟩
  · intro i
    exact part.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.get_mem s (Fin.cast hk i)))
  · have hval : (1 : Fin (k + 2)).val = 1 := by simp
    change 2 ≤ s.getD 1 0 at h
    rw [List.getD_eq_getElem s 0 (show 1 < s.length by omega)] at h
    simpa [lam, hval] using h
  · rw [← List.sum_ofFn, hlist]
    have hs : (s : Multiset ℕ) = part.parts := Multiset.sort_eq _ _
    simpa using congrArg Multiset.sum hs |>.trans part.parts_sum

/-- Kravitz's nonhook partition has a connected complete multipartite graph with the
specified number of vertices and a strictly negative Schur coefficient. The coefficient
is stable at every cutoff with at least as many colors as partition parts. -/
theorem result {size : ℕ} (part : Nat.Partition size)
    (nonhook : 2 ≤ (part.parts.sort (· ≥ ·)).getD 1 0) :
    ∃ (k : ℕ) (lam : Fin (k + 2) → ℕ) (l r : Fin (k + 2)) (shore : Fin (k + 2) → ℕ),
      List.ofFn lam = part.parts.sort (· ≥ ·) ∧
      l < r ∧ Antitone shore ∧ (∀ i, 0 < shore i) ∧
      (∀ i, (shore i : ℤ) = transfer (fun j => (lam j : ℤ)) l r i) ∧
      Fintype.card ((Σ i, Fin (shore i))) = size ∧ (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))).Connected ∧
      TransferInterval lam l r ∧
      ∀ extra : ℕ,
        let colors := k + 2 + extra
        let a := padZeros lam extra
        let p := chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) colors
        ∃ s : Finset (Fin colors → ℕ),
          (∀ b ∈ s, Antitone b) ∧ a ∈ s ∧
          algebraMap _ (FractionRing (MvPolynomial (Fin colors) ℤ)) p =
            (∑ b ∈ s, algebraMap ℤ _ (schurCoefficient p b) * schur b) ∧
          schurCoefficient p a = -((r.val - l.val : ℕ) : ℤ) * (multiplicityFactor shore : ℤ) ∧
          schurCoefficient p a < 0 := by
  classical
  obtain ⟨k, lam, hlist, hlam, hpos, hsecond, hsize⟩ := partition_tuple part nonhook
  obtain ⟨l, r, shore, hlr, hs, hp, ht, hv, hc, hb, hcoeff, hnegative⟩ :=
    nonhook_negative_coefficient lam hlam hpos hsecond
  refine ⟨k, lam, l, r, shore, hlist, hlr, hs, hp, ht, hv.trans hsize, hc, hb, ?_⟩
  intro extra
  dsimp only
  obtain ⟨s, hsanti, hex⟩ := chromatic_schur_expansion (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) (k + 2 + extra)
  have hstable := schurCoefficient_chromatic_padZeros (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) lam extra
  have hneg : schurCoefficient (chromatic (SimpleGraph.completeMultipartiteGraph (fun i => Fin (shore i))) (k + 2 + extra))
      (padZeros lam extra) < 0 := hstable.trans_lt hnegative
  refine ⟨s, hsanti, ?_, hex, hstable.trans hcoeff, hneg⟩
  by_contra hmem
  have hzero := schurCoefficient_eq_of_expansion hsanti hex (antitone_padZeros hlam extra)
  rw [ite_eq_right hmem] at hzero
  omega

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
