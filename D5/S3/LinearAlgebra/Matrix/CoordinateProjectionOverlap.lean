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

private theorem radix_split {base x y x' y' : ℕ} (hx : x < base) (hx' : x' < base)
    (h : x + base * y = x' + base * y') : x = x' ∧ y = y' := by
  have hlow := congrArg (fun n => n % base) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at hlow
  subst x'
  exact ⟨rfl, (Nat.mul_left_cancel_iff (by omega)).mp (Nat.add_left_cancel h)⟩

private theorem three_digits {base x y z x' y' z' : ℕ}
    (hx : x < base) (hy : y < base) (hx' : x' < base) (hy' : y' < base)
    (h : x + base * (y + base * z) = x' + base * (y' + base * z')) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨he, hr⟩ := radix_split hx hx' h
  exact ⟨he, radix_split hy hy' hr⟩

private theorem addressInjective (f : Word 4 → Fin 64)
    (hf : f = blockAddress ∨ f = mortonAddress) : Function.Injective f := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  have hb (i : Fin 4) : i.val / 2 < 2 := by have := i.isLt; omega
  have hbit (i : Fin 4) : i.val % 2 < 2 := Nat.mod_lt _ (by omega)
  have heq {i j : Fin 4} (lo : i.val % 2 = j.val % 2) (hi : i.val / 2 = j.val / 2) :
      i = j := by
    apply Fin.ext
    omega
  rcases hf with rfl | rfl
  · have har := congrArg Fin.val h
    change x.val % 2 + 2 * (y.val % 2) + 4 * (z.val % 2) +
        8 * (x.val / 2 + 2 * (y.val / 2) + 4 * (z.val / 2)) =
      x'.val % 2 + 2 * (y'.val % 2) + 4 * (z'.val % 2) +
        8 * (x'.val / 2 + 2 * (y'.val / 2) + 4 * (z'.val / 2)) at har
    obtain ⟨hlo, hhi⟩ := radix_split
      (by have := hbit x; have := hbit y; have := hbit z; omega)
      (by have := hbit x'; have := hbit y'; have := hbit z'; omega) har
    obtain ⟨lx, ly, lz⟩ :=
      three_digits (z := z.val % 2) (z' := z'.val % 2)
        (hbit x) (hbit y) (hbit x') (hbit y') (by omega : _)
    obtain ⟨hx, hy, hz⟩ :=
      three_digits (z := z.val / 2) (z' := z'.val / 2)
        (hb x) (hb y) (hb x') (hb y') (by omega : _)
    exact Prod.ext (heq lx hx) (Prod.ext (heq ly hy) (heq lz hz))
  · have har := congrArg Fin.val h
    change x.val + 4 * y.val + 16 * z.val = x'.val + 4 * y'.val + 16 * z'.val at har
    obtain ⟨hx, hy, hz⟩ :=
      three_digits (z := z.val) (z' := z'.val) x.isLt y.isLt x'.isLt y'.isLt (by omega : _)
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz))

private theorem absent42 (f : Word 4 → Fin 64) (hf : f = blockAddress ∨ f = mortonAddress) :
    (42 : Fin 64) ∉ diagonalWords.image f := by
  rintro h
  obtain ⟨⟨x,y,z⟩, hw, he⟩ := Finset.mem_image.mp h
  have hd : diagonal (x,y,z) := (Finset.mem_filter.mp hw).2
  obtain ⟨hx, hy, hz⟩ := hd
  change x = 0 ∨ x = 3 at hx
  change y = 0 ∨ y = 3 at hy
  change z = 0 ∨ z = 3 at hz
  rcases hf with rfl | rfl
  · have digit {i : Fin 4} (hi : i = 0 ∨ i = 3) : i.val % 2 = i.val / 2 := by
      rcases hi with rfl | rfl <;> rfl
    have dx := digit hx
    have dy := digit hy
    have dz := digit hz
    have ha := congrArg Fin.val he
    change x.val % 2 + 2 * (y.val % 2) + 4 * (z.val % 2) +
        8 * (x.val / 2 + 2 * (y.val / 2) + 4 * (z.val / 2)) = 42 at ha
    omega
  · have ha := congrArg Fin.val he
    change x.val + 4 * y.val + 16 * z.val = 42 at ha
    rcases hx with rfl | rfl
    · change 0 + 4 * y.val + 16 * z.val = 42 at ha
      omega
    · change 3 + 4 * y.val + 16 * z.val = 42 at ha
      omega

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
  have hinj := addressInjective f hf
  have hsz : (diagonalWords.image f).card = 8 := by
    rw [Finset.card_image_of_injective _ hinj]
    simpa only [support, Finset.card_map, diagonalWords] using dephase_support.1
  have h42 := absent42 f hf
  have h0 : (0 : Fin 64) ∈ diagonalWords.image f := by
    refine Finset.mem_image.mpr ⟨(0,0,0), ?_, ?_⟩
    · simp [diagonalWords, PairedRadixAddresses.diagonal]
    · rcases hf with rfl | rfl <;> rfl
  have h := singleton_cases (K := K) (diagonalWords.image f) 42
  refine ⟨(rank_project _).trans hsz, h.1, (h.2.1 h42).1, (h.2.1 h42).2, h0, ?_,
    reindex_dephase f hinj⟩
  intro i hi
  have hs := singleton_cases (K := K) (diagonalWords.image f) i
  exact ⟨hs.1, hs.2.2 hi⟩

end CoordinateProjection
