/- GID: D5/S3/Combinatorics/Compositions/PrellbergThreePart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergThreePart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum]
   utility: none
   digest: A direct statistic realizes the noncoprime three-part Gaussian quotient. -/

import D5.S3.Combinatorics.CylindricPartition.LiUncuRectangle
import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergThreePart

open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)

/-- Ordered triples of positive integers with sum `n`. -/
def Composition (n : ℕ) :=
  {p : ℕ × ℕ × ℕ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = n}

noncomputable instance (n : ℕ) : Fintype (Composition n) :=
  Fintype.ofInjective
    (fun p : Composition n => (⟨p.val.1, by have := p.property; omega⟩,
      ⟨p.val.2.1, by have := p.property; omega⟩,
      ⟨p.val.2.2, by have := p.property; omega⟩) :
      Composition n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg
        (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
          (p.1.val, p.2.1.val, p.2.2.val)) h))

private def Point (L : ℕ) := {p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 ≤ L}

private noncomputable instance (L : ℕ) : Fintype (Point L) :=
  Fintype.ofInjective
    (fun p : Point L =>
      (⟨p.val.1, by have := p.property; omega⟩, ⟨p.val.2, by have := p.property; omega⟩) :
      Point L → Fin (L + 1) × Fin (L + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg (fun p : Fin (L + 1) × Fin (L + 1) =>
        (p.1.val, p.2.val)) h))

private def compositionEquiv {n : ℕ} (hn : 3 ≤ n) : Composition n ≃ Point (n - 3) where
  toFun p := ⟨(p.val.1 - 1, p.val.1 + p.val.2.1 - 2), by have := p.property; dsimp; omega⟩
  invFun p := ⟨(p.val.1 + 1, p.val.2 - p.val.1 + 1, n - 2 - p.val.2), by
    have := p.property
    dsimp
    omega⟩
  left_inv p := by
    have := p.property
    apply Subtype.ext
    apply Prod.ext
    · dsimp; omega
    · apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    have := p.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

private def inChain (L x y : ℕ) : Prop := x = 0 ∨ (y = L ∧ x ≤ 3)

private instance (L x y : ℕ) : Decidable (inChain L x y) := by
  unfold inChain
  infer_instance

private def blockStart (x : ℕ) : ℕ := 3 * ((x - 1) / 3) + 1

private def locate (L x y : ℕ) : ℕ ⊕ ((ℕ × ℕ) × ℕ) :=
  if inChain L x y then .inl (x + y)
  else
    let u := blockStart x
    if u + 2 ≤ y then .inr ((u, y), x - u)
    else .inr ((u, u), x + y - 2 * u)

/-- Direct exponent on a positive ordered triple, using the positions of its two cuts. -/
def statistic {n : ℕ} (p : Composition n) : ℕ :=
  match locate (n - 3) (p.val.1 - 1) (p.val.1 + p.val.2.1 - 2) with
  | .inl s => 3 * s
  | .inr ((u, v), j) => u + v + j * (n + 1)

-- An anchor indexes the lower diagonal triple or a horizontal triple.
private def IsAnchor (L : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 % 3 = 1 ∧ (p.1 = p.2 ∨ p.1 + 2 ≤ p.2) ∧ p.2 ≤ L ∧ ¬ (p.1 = 1 ∧ p.2 = L)

private def Anchor (L : ℕ) := {p : ℕ × ℕ // IsAnchor L p}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) :=
  Fintype.ofInjective
    (fun p : Anchor L => (⟨p.val.1, by have := p.property; unfold IsAnchor at this; omega⟩,
      ⟨p.val.2, by have := p.property; unfold IsAnchor at this; omega⟩) :
      Anchor L → Fin (L + 1) × Fin (L + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg (fun p : Fin (L + 1) × Fin (L + 1) =>
        (p.1.val, p.2.val)) h))

private def chainPoint (L s : ℕ) : ℕ × ℕ :=
  if s ≤ L then (0, s) else (s - L, L)

private def blockPoint (u v j : ℕ) : ℕ × ℕ :=
  if u = v then (u + j / 2, v + (j + 1) / 2) else (u + j, v)

private theorem chainPoint_locate {L s : ℕ} (hs : s < L + 4) :
    locate L (chainPoint L s).1 (chainPoint L s).2 = .inl s := by
  by_cases h : s ≤ L
  · simp [chainPoint, h, locate, inChain]
  · have hchain : inChain L (s - L) L := Or.inr ⟨rfl, by omega⟩
    simp [chainPoint, h, locate, hchain, show s - L + L = s by omega]

private theorem blockPoint_locate {L u v j : ℕ}
    (hL : L % 3 = 0) (ha : IsAnchor L (u, v)) (hj : j < 3) :
    locate L (blockPoint u v j).1 (blockPoint u v j).2 = .inr ((u, v), j) := by
  obtain ⟨hmod, huv, hv, htop⟩ := ha
  dsimp at hmod huv hv htop
  by_cases h : u = v
  · subst v
    have hchain : ¬inChain L (u + j / 2) (u + (j + 1) / 2) := by
      unfold inChain
      omega
    have hstart : blockStart (u + j / 2) = u := by unfold blockStart; omega
    have hshort : ¬u + 2 ≤ u + (j + 1) / 2 := by omega
    have hrank : u + j / 2 + (u + (j + 1) / 2) - 2 * u = j := by omega
    simp [blockPoint, locate, hchain, hstart, hshort, hrank]
  · have hchain : ¬inChain L (u + j) v := by unfold inChain; omega
    have hstart : blockStart (u + j) = u := by unfold blockStart; omega
    have hlong : u + 2 ≤ v := by omega
    simp [blockPoint, h, locate, hchain, hstart, hlong]

private def partitionMap {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Fin (L + 4) ⊕ (Anchor L × Fin 3) → Point L
  | .inl s => ⟨chainPoint L s, by
      unfold chainPoint
      split <;> dsimp
      · omega
      · have := s.isLt; omega⟩
  | .inr (a, j) => ⟨blockPoint a.val.1 a.val.2 j, by
      obtain ⟨hmod, huv, hv, _⟩ := a.property
      have hj := j.isLt
      unfold blockPoint
      split <;> dsimp <;> omega⟩

private theorem partitionMap_injective {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Function.Injective (partitionMap hmin hL) := by
  have located (i : Fin (L + 4) ⊕ (Anchor L × Fin 3)) :
      locate L (partitionMap hmin hL i).val.1 (partitionMap hmin hL i).val.2 =
        Sum.map Fin.val (fun p : Anchor L × Fin 3 => (p.1.val, p.2.val)) i := by
    rcases i with s | ⟨a, j⟩
    · exact chainPoint_locate s.isLt
    · exact blockPoint_locate hL a.property j.isLt
  intro a b h
  have he := congrArg (fun p : Point L => locate L p.val.1 p.val.2) h
  rw [located, located] at he
  exact Sum.map_injective Fin.val_injective
    (Prod.map_injective Subtype.val_injective Fin.val_injective) he

private theorem partitionMap_surjective {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Function.Surjective (partitionMap hmin hL) := by
  rintro ⟨⟨x, y⟩, hxy, hy⟩
  dsimp at hxy hy
  by_cases hc : inChain L x y
  · have hs : x + y < L + 4 := by unfold inChain at hc; omega
    refine ⟨.inl ⟨x + y, hs⟩, Subtype.ext ?_⟩
    change chainPoint L (x + y) = (x, y)
    unfold chainPoint
    unfold inChain at hc
    split <;> apply Prod.ext <;> dsimp <;> omega
  · let u := blockStart x
    have hu : u ≤ x ∧ x ≤ u + 2 ∧ u % 3 = 1 := by
      unfold inChain at hc
      dsimp [u, blockStart]
      omega
    by_cases h : u + 2 ≤ y
    · have ha : IsAnchor L (u, y) := by
        unfold IsAnchor inChain at *
        dsimp
        omega
      refine ⟨.inr (⟨(u, y), ha⟩, ⟨x - u, by omega⟩), Subtype.ext ?_⟩
      change blockPoint u y (x - u) = (x, y)
      simp [blockPoint, show u ≠ y by omega, show u + (x - u) = x by omega]
    · have ha : IsAnchor L (u, u) := by
        unfold IsAnchor
        dsimp
        omega
      refine ⟨.inr (⟨(u, u), ha⟩, ⟨x + y - 2 * u, by omega⟩), Subtype.ext ?_⟩
      change blockPoint u u (x + y - 2 * u) = (x, y)
      simp only [blockPoint, if_pos rfl]
      apply Prod.ext <;> dsimp <;> omega

private noncomputable def partitionEquiv {L : ℕ} (hmin : 3 ≤ L) (hL : L % 3 = 0) :
    Fin (L + 4) ⊕ (Anchor L × Fin 3) ≃ Point L :=
  Equiv.ofBijective (partitionMap hmin hL) ⟨partitionMap_injective hmin hL, partitionMap_surjective hmin hL⟩

end D5.S3.Combinatorics.Compositions.PrellbergThreePart
