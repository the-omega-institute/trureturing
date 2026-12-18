/- GID: D5/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/CoordinateProjectionOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact coordinate-projection composites and a rank-loss witness in two address conventions. -/

import Mathlib.LinearAlgebra.Matrix.Rank
import D5.S0.Conventions.PairedRadixAddresses

open Matrix
open PairedRadixAddresses
/-!
A product of coordinate projectors has the intersection of their supports as
its retained set. At three axes, the diagonal projection kills coordinate 42
under either of two six-bit address conventions.
-/

namespace CoordinateProjection

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- The coordinate projector with the given set of retained coordinates. -/
def project (s : Finset ι) : Matrix ι ι K := diagonal fun i => if i ∈ s then 1 else 0

private theorem rank_project (s : Finset ι) : (project (K := K) s).rank = s.card := by
  classical
  rw [project, rank_diagonal]
  let e : {i // (if i ∈ s then (1 : K) else 0) ≠ 0} ≃ ↥s :=
    Equiv.subtypeEquivRight (fun i => by by_cases h : i ∈ s <;> simp [h])
  exact (Fintype.card_congr e).trans (Fintype.card_coe s)

private theorem mul_project (s t : Finset ι) :
    project (K := K) s * project t = project (s ∩ t) := by
  rw [project, project, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

/-- Both orders of coordinate projection retain exactly the common coordinates. -/
theorem overlap (s t : Finset ι) :
    let A := project (K := K) s
    let B := project (K := K) t
    A.rank = s.card ∧ B.rank = t.card ∧
      A * B = project (s ∩ t) ∧ B * A = project (s ∩ t) ∧
      (A * B).rank = (s ∩ t).card := by
  dsimp only
  rw [mul_project s t, mul_project t s, Finset.inter_comm t s]
  exact ⟨rank_project s, rank_project t, rfl, rfl, rank_project _⟩

/-- Read each digit's low and high bit into separate three-bit coordinates. -/
def blockAddress (w : Word 4) : Fin 64 :=
  let low := w.1.val % 2 + 2 * (w.2.1.val % 2) + 4 * (w.2.2.val % 2)
  let high := w.1.val / 2 + 2 * (w.2.1.val / 2) + 4 * (w.2.2.val / 2)
  ⟨low + 8 * high, by dsimp [low, high]; omega⟩

/-- Read the same digits as a base-four word, least significant axis first. -/
def mortonAddress (w : Word 4) : Fin 64 :=
  ⟨w.1.val + 4 * w.2.1.val + 16 * w.2.2.val, by omega⟩

def diagonalWords : Finset (Word 4) := Finset.univ.filter PairedRadixAddresses.diagonal

private theorem diagonalAddresses :
    diagonalWords.image blockAddress = {0,9,18,27,36,45,54,63} ∧
    diagonalWords.image mortonAddress = {0,3,12,15,48,51,60,63} := by
  decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private theorem addressInjective (f : Word 4 → Fin 64)
    (hf : f = blockAddress ∨ f = mortonAddress) : Function.Injective f := by
  have hb : ∀ x y : Word 4, blockAddress x = blockAddress y → x = y := by decide
  have hm : ∀ x y : Word 4, mortonAddress x = mortonAddress y → x = y := by decide
  rcases hf with rfl | rfl
  · exact fun {_ _} => hb _ _
  · exact fun {_ _} => hm _ _

private theorem reindex_dephase (f : Word 4 → Fin 64) (hf : Function.Injective f)
    (v : Fin 64 → K) (w : Word 4) :
    (project (diagonalWords.image f) *ᵥ v) (f w) = dephase (v ∘ f) w := by
  have hw : f w ∈ diagonalWords.image f ↔ diagonal w := by
    simp [diagonalWords, Finset.mem_image, hf.eq_iff]
  rw [project, Matrix.mulVec_diagonal, dephase]
  by_cases h : diagonal w
  · simp [h, hw.mpr h]
  · simp [h, mt hw.mp h]

private theorem singleton_cases (s : Finset ι) (p : ι) :
    (project (K := K) ({p} : Finset ι)).rank = 1 ∧
    (p ∉ s → project (K := K) {p} * project s = 0 ∧ project (K := K) s * project {p} = 0) ∧
    (p ∈ s → project (K := K) {p} * project s = project {p} ∧
      project (K := K) s * project {p} = project {p}) := by
  have h := overlap (K := K) ({p} : Finset ι) s
  dsimp only at h
  refine ⟨h.1.trans (Finset.card_singleton p), ?_, ?_⟩
  · intro hp
    have hs : ({p} : Finset ι) ∩ s = ∅ := by ext i; simp; aesop
    rw [hs] at h
    simpa [project] using And.intro h.2.2.1 h.2.2.2.1
  · intro hp
    have hs : ({p} : Finset ι) ∩ s = {p} := by ext i; simp; aesop
    rw [hs] at h
    exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- The rank-one projector at 42 is killed in either order by the diagonal
projector. Every retained singleton survives in both orders. -/
theorem addressedProjection (f : Word 4 → Fin 64)
    (hf : f = blockAddress ∨ f = mortonAddress) (K : Type) [Field K] :
    let D := project (K := K) (diagonalWords.image f)
    let P := fun i : Fin 64 => project (K := K) {i}
    D.rank = 8 ∧ (P 42).rank = 1 ∧ P 42 * D = 0 ∧ D * P 42 = 0 ∧
      (0 : Fin 64) ∈ diagonalWords.image f ∧
      (∀ i ∈ diagonalWords.image f, (P i).rank = 1 ∧ P i * D = P i ∧ D * P i = P i) ∧
      (∀ (v : Fin 64 → K) (w : Word 4), (D *ᵥ v) (f w) = dephase (v ∘ f) w) := by
  dsimp only
  have hsz : (diagonalWords.image f).card = 8 := by
    rcases hf with rfl | rfl
    · rw [diagonalAddresses.1]; decide
    · rw [diagonalAddresses.2]; decide
  have h42 : (42 : Fin 64) ∉ diagonalWords.image f := by
    rcases hf with rfl | rfl
    · rw [diagonalAddresses.1]; decide
    · rw [diagonalAddresses.2]; decide
  have h0 : (0 : Fin 64) ∈ diagonalWords.image f := by
    rcases hf with rfl | rfl
    · rw [diagonalAddresses.1]; decide
    · rw [diagonalAddresses.2]; decide
  have h := singleton_cases (K := K) (diagonalWords.image f) 42
  refine ⟨(rank_project _).trans hsz, h.1, (h.2.1 h42).1, (h.2.1 h42).2, h0, ?_,
    reindex_dephase f (addressInjective f hf)⟩
  intro i hi
  have hs := singleton_cases (K := K) (diagonalWords.image f) i
  exact ⟨hs.1, hs.2.2 hi⟩

end CoordinateProjection
