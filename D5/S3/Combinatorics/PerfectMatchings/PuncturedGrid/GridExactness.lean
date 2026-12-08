/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Binary face potentials characterize and parameterize divergence-free rectangular flows. -/

import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GridEncoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Rectangle exactness over `ZMod 2`

A bounded-face potential is extended by zero at the exterior. Its boundary
is an even primal edge assignment, and summing the horizontal edge values
over successive rows recovers the potential.
-/

namespace ByunGridEncoding

open Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2

variable {p q : ℕ}

/-- Extend a bounded-face potential by zero at the exterior. -/
def faceValue (φ : FaceCell p q → 𝔽₂) : Dual p q → 𝔽₂
  | none => 0
  | some f => φ f

private theorem faceValue_add (φ ψ : FaceCell p q → 𝔽₂) (d : Dual p q) :
    faceValue (φ + ψ) d = faceValue φ d + faceValue ψ d := by
  cases d <;> simp [faceValue]

private theorem faceValue_smul (a : 𝔽₂) (φ : FaceCell p q → 𝔽₂) (d : Dual p q) :
    faceValue (a • φ) d = a • faceValue φ d := by
  cases d <;> simp [faceValue]

/-- Take the sum of the two dual endpoint values at each physical edge label. -/
def faceBoundary : (FaceCell p q → 𝔽₂) →ₗ[𝔽₂] (Black p q → 𝔽₂) where
  toFun φ e := faceValue φ (dualEnds e).1 + faceValue φ (dualEnds e).2
  map_add' φ ψ := by
    funext e
    simp only [Pi.add_apply, faceValue_add]
    abel
  map_smul' a φ := by
    funext e
    simp only [RingHom.id_apply, Pi.smul_apply, faceValue_smul, smul_add]

theorem faceBoundary_apply (φ : FaceCell p q → 𝔽₂) (e : Black p q) :
    faceBoundary φ e = faceValue φ (dualEnds e).1 + faceValue φ (dualEnds e).2 :=
  rfl

/-- Sum the coefficients of incident labelled edges at every primal vertex. -/
def primalDivergence : (Black p q → 𝔽₂) →ₗ[𝔽₂] (Primal p q → 𝔽₂) where
  toFun z v := ∑ e : Black p q,
    ((if (primalEnds e).1 = v then z e else 0) + (if (primalEnds e).2 = v then z e else 0))
  map_add' z w := by
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> abel
  map_smul' a z := by
    funext v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp [mul_add]

theorem primalDivergence_apply (z : Black p q → 𝔽₂) (v : Primal p q) :
    primalDivergence z v = ∑ e : Black p q,
      ((if (primalEnds e).1 = v then z e else 0) + (if (primalEnds e).2 = v then z e else 0)) :=
  rfl

/-- An even edge assignment has zero primal divergence. -/
private abbrev EvenEdges (p q : ℕ) := LinearMap.ker (primalDivergence (p := p) (q := q))

private def atCoord {m n : ℕ} (f : Fin m × Fin n → 𝔽₂) (i j : ℕ) : 𝔽₂ :=
  if h : i < m ∧ j < n then f (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

private theorem atCoord_fin {m n : ℕ} (f : Fin m × Fin n → 𝔽₂) (e : Fin m × Fin n) :
    atCoord f e.1.val e.2.val = f e := by
  rcases e with ⟨i, j⟩
  rw [atCoord, dite_eq_left ⟨i.isLt, j.isLt⟩]

private theorem atCoord_out {m n : ℕ} (f : Fin m × Fin n → 𝔽₂) (i j : ℕ)
    (h : ¬ (i < m ∧ j < n)) : atCoord f i j = 0 :=
  dite_eq_right h

private def previous (f : ℕ → 𝔽₂) : ℕ → 𝔽₂
  | 0 => 0
  | i + 1 => f i

private def difference (f : ℕ → 𝔽₂) (i : ℕ) : 𝔽₂ :=
  f i - previous f i

private theorem difference_zero (f : ℕ → 𝔽₂) (i : ℕ) (h : f i = 0)
    (hprev : ∀ k, k + 1 = i → f k = 0) : difference f i = 0 := by
  cases i with
  | zero => simpa [difference, previous] using h
  | succ i => simp [difference, previous, h, hprev i rfl]

private def horizontal (z : Black p q → 𝔽₂) : ℕ → ℕ → 𝔽₂ :=
  atCoord (fun e : Fin (p + 1) × Fin q => z (.inl e))

private def vertical (z : Black p q → 𝔽₂) : ℕ → ℕ → 𝔽₂ :=
  atCoord (fun e : Fin p × Fin (q + 1) => z (.inr e))

private theorem horizontal_fin (z : Black p q → 𝔽₂) (e : Fin (p + 1) × Fin q) :
    horizontal z e.1.val e.2.val = z (.inl e) :=
  atCoord_fin (fun b => z (.inl b)) e

private theorem vertical_fin (z : Black p q → 𝔽₂) (e : Fin p × Fin (q + 1)) :
    vertical z e.1.val e.2.val = z (.inr e) :=
  atCoord_fin (fun b => z (.inr b)) e

private theorem horizontal_out (z : Black p q → 𝔽₂) {i j : ℕ}
    (h : p + 1 ≤ i ∨ q ≤ j) : horizontal z i j = 0 :=
  atCoord_out (fun e : Fin (p + 1) × Fin q => z (.inl e)) i j (by omega)

private theorem vertical_out (z : Black p q → 𝔽₂) {i j : ℕ}
    (h : p ≤ i ∨ q + 1 ≤ j) : vertical z i j = 0 :=
  atCoord_out (fun e : Fin p × Fin (q + 1) => z (.inr e)) i j (by omega)

private theorem faceValue_faceAt (φ : FaceCell p q → 𝔽₂) (i j : ℕ) :
    faceValue φ (faceAt p q i j) = atCoord φ i j := by
  by_cases h : i < p ∧ j < q <;> simp [faceAt, atCoord, h, faceValue]

private theorem horizontal_boundary (φ : FaceCell p q → 𝔽₂) (i j : ℕ) :
    horizontal (faceBoundary φ) i j = difference (fun k => atCoord φ k j) i := by
  by_cases h : i < p + 1 ∧ j < q
  · let e : Fin (p + 1) × Fin q := (⟨i, h.1⟩, ⟨j, h.2⟩)
    have he : horizontal (faceBoundary φ) i j = faceBoundary φ (.inl e) :=
      horizontal_fin (faceBoundary φ) e
    rw [he, faceBoundary_apply]
    change faceValue φ (if i = 0 then none else faceAt p q (i - 1) j) +
      faceValue φ (faceAt p q i j) = difference (fun k => atCoord φ k j) i
    cases i with
    | zero =>
      change 0 + faceValue φ (faceAt p q 0 j) = atCoord φ 0 j - 0
      rw [faceValue_faceAt, zero_add, sub_zero]
    | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.succ_sub_one]
      simp only [faceValue_faceAt, difference, previous, ZModModule.sub_eq_add, add_comm]
  · rw [horizontal_out (faceBoundary φ) (i := i) (j := j) (by omega)]
    symm
    apply difference_zero
    · exact atCoord_out φ i j (by omega)
    · intro k hk
      exact atCoord_out φ k j (by omega)

private theorem vertical_boundary (φ : FaceCell p q → 𝔽₂) (i j : ℕ) :
    vertical (faceBoundary φ) i j = difference (atCoord φ i) j := by
  by_cases h : i < p ∧ j < q + 1
  · let e : Fin p × Fin (q + 1) := (⟨i, h.1⟩, ⟨j, h.2⟩)
    have he : vertical (faceBoundary φ) i j = faceBoundary φ (.inr e) :=
      vertical_fin (faceBoundary φ) e
    rw [he, faceBoundary_apply]
    change faceValue φ (if j = 0 then none else faceAt p q i (j - 1)) +
      faceValue φ (faceAt p q i j) = difference (atCoord φ i) j
    cases j with
    | zero =>
      change 0 + faceValue φ (faceAt p q i 0) = atCoord φ i 0 - 0
      rw [faceValue_faceAt, zero_add, sub_zero]
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j), Nat.succ_sub_one]
      simp only [faceValue_faceAt, difference, previous, ZModModule.sub_eq_add, add_comm]
  · rw [vertical_out (faceBoundary φ) (i := i) (j := j) (by omega)]
    symm
    apply difference_zero
    · exact atCoord_out φ i j (by omega)
    · intro k hk
      exact atCoord_out φ i k (by omega)

-- Evaluating the endpoint incidence sum picks out at most one edge of each
-- kind at each of the two positions next to the vertex.
private theorem sum_atCoord {m n : ℕ} (f : Fin m × Fin n → 𝔽₂) (i j : ℕ) :
    (∑ e : Fin m × Fin n, if e.1.val = i ∧ e.2.val = j then f e else 0) =
      atCoord f i j := by
  by_cases h : i < m ∧ j < n
  · let e : Fin m × Fin n := (⟨i, h.1⟩, ⟨j, h.2⟩)
    rw [atCoord, dite_eq_left h]
    calc
      _ = (if e.1.val = i ∧ e.2.val = j then f e else 0) := by
        apply Fintype.sum_eq_single e
        intro b hb
        exact ite_eq_right (fun h => hb (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
      _ = _ := ite_eq_left ⟨rfl, rfl⟩
  · rw [atCoord_out f i j h]
    apply Finset.sum_eq_zero
    intro e _
    apply ite_eq_right
    rintro ⟨hi, hj⟩
    exact h ⟨hi ▸ e.1.isLt, hj ▸ e.2.isLt⟩

private theorem sum_atCoord_previous_row {m n : ℕ}
    (f : Fin m × Fin n → 𝔽₂) (i j : ℕ) :
    (∑ e : Fin m × Fin n, if e.1.val + 1 = i ∧ e.2.val = j then f e else 0) =
      previous (fun k => atCoord f k j) i := by
  cases i with
  | zero => simp [previous]
  | succ i =>
    change (∑ e : Fin m × Fin n, if e.1.val.succ = i.succ ∧ e.2.val = j then f e else 0) =
      atCoord f i j
    simpa only [Nat.succ.injEq] using sum_atCoord f i j

private theorem sum_atCoord_previous_column {m n : ℕ}
    (f : Fin m × Fin n → 𝔽₂) (i j : ℕ) :
    (∑ e : Fin m × Fin n, if e.1.val = i ∧ e.2.val + 1 = j then f e else 0) =
      previous (atCoord f i) j := by
  cases j with
  | zero => simp [previous]
  | succ j =>
    change (∑ e : Fin m × Fin n, if e.1.val = i ∧ e.2.val.succ = j.succ then f e else 0) =
      atCoord f i j
    simpa only [Nat.succ.injEq] using sum_atCoord f i j

-- Over ZMod 2 the difference of these two terms is their sum.
private def coordinateDivergence (z : Black p q → 𝔽₂) (i j : ℕ) : 𝔽₂ :=
  difference (horizontal z i) j - difference (fun k => vertical z k j) i

private theorem primalEnds_inl (e : Fin (p + 1) × Fin q) :
    primalEnds (Sum.inl e) = ((e.1, e.2.castSucc), (e.1, e.2.succ)) := by
  cases e
  rfl

private theorem primalEnds_inr (e : Fin p × Fin (q + 1)) :
    primalEnds (Sum.inr e) = ((e.1.castSucc, e.2), (e.1.succ, e.2)) := by
  cases e
  rfl

private theorem primalDivergence_eq (z : Black p q → 𝔽₂) (v : Primal p q) :
    primalDivergence z v = coordinateDivergence z v.1.val v.2.val := by
  rw [primalDivergence_apply, Fintype.sum_sum_type]
  simp only [Finset.sum_add_distrib,
    primalEnds_inl, primalEnds_inr, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    sum_atCoord, sum_atCoord_previous_row, sum_atCoord_previous_column,
    coordinateDivergence, horizontal, vertical, difference, ZModModule.sub_eq_add]

private theorem coordinateDivergence_zero {z : Black p q → 𝔽₂}
    (hz : ∀ v, primalDivergence z v = 0) (i j : ℕ) :
    coordinateDivergence z i j = 0 := by
  by_cases hi : i < p + 1
  · by_cases hj : j < q + 1
    · exact (primalDivergence_eq z (⟨i, hi⟩, ⟨j, hj⟩)).symm.trans
        (hz (⟨i, hi⟩, ⟨j, hj⟩))
    · have hh : difference (horizontal z i) j = 0 :=
        difference_zero (horizontal z i) j (horizontal_out z (i := i) (j := j) (by omega))
          (fun k hk => horizontal_out z (i := i) (j := k) (by omega))
      have hv : difference (fun k => vertical z k j) i = 0 :=
        difference_zero (fun k => vertical z k j) i (vertical_out z (i := i) (j := j) (by omega))
          (fun k _ => vertical_out z (i := k) (j := j) (by omega))
      simp [coordinateDivergence, hh, hv]
  · have hh : difference (horizontal z i) j = 0 :=
      difference_zero (horizontal z i) j (horizontal_out z (i := i) (j := j) (by omega))
        (fun k _ => horizontal_out z (i := i) (j := k) (by omega))
    have hv : difference (fun k => vertical z k j) i = 0 :=
      difference_zero (fun k => vertical z k j) i (vertical_out z (i := i) (j := j) (by omega))
        (fun k hk => vertical_out z (i := k) (j := j) (by omega))
    simp [coordinateDivergence, hh, hv]

private theorem difference_commute (f : ℕ → ℕ → 𝔽₂) (i j : ℕ) :
    difference (fun k => difference (f k) j) i =
      difference (fun k => difference (fun r => f r k) i) j := by
  cases i <;> cases j <;> simp only [difference, previous, sub_zero]
  abel

/-- The two coordinate differences commute, so every face boundary is even. -/
private theorem primalDivergence_faceBoundary (φ : FaceCell p q → 𝔽₂) :
    primalDivergence (faceBoundary φ) = 0 := by
  funext v
  have hrow : horizontal (faceBoundary φ) v.1.val =
      (fun j => difference (fun i => atCoord φ i j) v.1.val) :=
    funext (horizontal_boundary φ v.1.val)
  have hcolumn : (fun i => vertical (faceBoundary φ) i v.2.val) =
      (fun i => difference (atCoord φ i) v.2.val) :=
    funext (fun i => vertical_boundary φ i v.2.val)
  rw [primalDivergence_eq, coordinateDivergence, hrow, hcolumn]
  exact sub_eq_zero.mpr (difference_commute (atCoord φ) v.1.val v.2.val).symm

private def prefixSum (f : ℕ → 𝔽₂) (i : ℕ) : 𝔽₂ :=
  ∑ k ∈ range (i + 1), f k

private theorem prefix_succ (f : ℕ → 𝔽₂) (i : ℕ) :
    prefixSum f (i + 1) = prefixSum f i + f (i + 1) :=
  Finset.sum_range_succ f (i + 1)

private theorem difference_prefix (f : ℕ → 𝔽₂) (i : ℕ) :
    difference (prefixSum f) i = f i := by
  cases i with
  | zero => simp [difference, previous, prefixSum]
  | succ i =>
    change prefixSum f (i + 1) - prefixSum f i = f (i + 1)
    rw [prefix_succ]
    abel

private theorem prefix_difference (f : ℕ → 𝔽₂) (i : ℕ) :
    prefixSum (difference f) i = f i := by
  induction i with
  | zero => simp [difference, previous, prefixSum]
  | succ i ih =>
    rw [prefix_succ, ih]
    change f i + (f (i + 1) - f i) = f (i + 1)
    abel

private theorem difference_prefix_column (f : ℕ → ℕ → 𝔽₂) (i j : ℕ) :
    difference (fun k => prefixSum (fun r => f r k) i) j =
      prefixSum (fun r => difference (f r) j) i := by
  cases j <;> simp only [difference, previous, prefixSum,
    ZModModule.sub_eq_add, add_zero, Finset.sum_add_distrib]

/-- At a face in row `i`, sum the horizontal labels in its column from row zero to row `i`. -/
private def prefixPotential (z : Black p q → 𝔽₂) (f : FaceCell p q) : 𝔽₂ :=
  prefixSum (fun r => horizontal z r f.2.val) f.1.val

private theorem difference_prefix_horizontal {z : Black p q → 𝔽₂}
    (hz : ∀ v, primalDivergence z v = 0) (i j : ℕ) :
    difference (fun k => prefixSum (fun r => horizontal z r k) i) j = vertical z i j := by
  rw [difference_prefix_column]
  have h (r : ℕ) : difference (horizontal z r) j = difference (fun k => vertical z k j) r :=
    sub_eq_zero.mp (coordinateDivergence_zero hz r j)
  calc
    _ = prefixSum (difference (fun k => vertical z k j)) i :=
      congrArg (fun g => prefixSum g i) (funext h)
    _ = _ := prefix_difference _ _

-- At and past the last horizontal edge row, the prefix has zero column
-- difference. Telescoping from the zero exterior column forces it to be zero.
private theorem prefix_horizontal_out {z : Black p q → 𝔽₂}
    (hz : ∀ v, primalDivergence z v = 0) (i j : ℕ) (h : ¬ (i < p ∧ j < q)) :
    prefixSum (fun r => horizontal z r j) i = 0 := by
  by_cases hj : j < q
  · have hdiff (k : ℕ) : difference (fun c => prefixSum (fun r => horizontal z r c) i) k = 0 :=
      (difference_prefix_horizontal hz i k).trans
        (vertical_out z (i := i) (j := k) (Or.inl (by omega)))
    calc
      _ = prefixSum (difference (fun c => prefixSum (fun r => horizontal z r c) i)) j :=
        (prefix_difference _ _).symm
      _ = 0 := Finset.sum_eq_zero (fun k _ => hdiff k)
  · have hh (r : ℕ) : horizontal z r j = 0 :=
      horizontal_out z (i := r) (j := j) (Or.inr (by omega))
    simp [prefixSum, hh]

private theorem atCoord_prefixPotential {z : Black p q → 𝔽₂}
    (hz : ∀ v, primalDivergence z v = 0) (i j : ℕ) :
    atCoord (prefixPotential z) i j = prefixSum (fun r => horizontal z r j) i := by
  by_cases h : i < p ∧ j < q
  · exact dite_eq_left h
  · rw [atCoord_out (prefixPotential z) i j h, prefix_horizontal_out hz i j h]

/-- Row prefixes telescope on the boundary of any potential. -/
private theorem prefixPotential_faceBoundary (φ : FaceCell p q → 𝔽₂) :
    prefixPotential (faceBoundary φ) = φ := by
  funext f
  change prefixSum (fun r => horizontal (faceBoundary φ) r f.2.val) f.1.val = φ f
  simp only [horizontal_boundary]
  exact (prefix_difference (fun k => atCoord φ k f.2.val) f.1.val).trans (atCoord_fin φ f)

/-- The row prefix reconstructs every labelled edge of an even assignment. -/
private theorem faceBoundary_prefixPotential (z : Black p q → 𝔽₂) (hz : z ∈ EvenEdges p q) :
    faceBoundary (prefixPotential z) = z := by
  have heven (v : Primal p q) : primalDivergence z v = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) v
  funext e
  cases e with
  | inl e =>
    calc
      faceBoundary (prefixPotential z) (.inl e) =
          horizontal (faceBoundary (prefixPotential z)) e.1.val e.2.val :=
        (horizontal_fin _ e).symm
      _ = difference (fun k => atCoord (prefixPotential z) k e.2.val) e.1.val :=
        horizontal_boundary _ _ _
      _ = horizontal z e.1.val e.2.val := by
        simp only [atCoord_prefixPotential heven]
        exact difference_prefix (fun k => horizontal z k e.2.val) e.1.val
      _ = z (.inl e) := horizontal_fin _ e
  | inr e =>
    calc
      faceBoundary (prefixPotential z) (.inr e) =
          vertical (faceBoundary (prefixPotential z)) e.1.val e.2.val :=
        (vertical_fin _ e).symm
      _ = difference (atCoord (prefixPotential z) e.1.val) e.2.val :=
        vertical_boundary _ _ _
      _ = vertical z e.1.val e.2.val := by
        rw [show atCoord (prefixPotential z) e.1.val =
            (fun k => prefixSum (fun r => horizontal z r k) e.1.val) from
          funext (atCoord_prefixPotential heven e.1.val)]
        exact difference_prefix_horizontal heven _ _
      _ = z (.inr e) := vertical_fin _ e

end ByunGridEncoding

/-!
# Restricted rectangle exactness over `ZMod 2`

The selected dual edges and complementary primal edges are indexed by
subtypes of the original black labels. In particular, parallel dual edges
retain distinct coordinates.
-/

namespace ByunGridEncoding

noncomputable section

local notation "𝔽₂" => ZMod 2

variable {p q : ℕ}

/-- Restrict an edge assignment to the labels in `T`. -/
private def restrictBlack (T : Finset (Black p q)) :
    (Black p q → 𝔽₂) →ₗ[𝔽₂] (↥T →₀ 𝔽₂) :=
  (Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ ↥T).symm.toLinearMap.comp
    (LinearMap.pi fun e : ↥T => LinearMap.proj e.val)

@[simp]
private theorem restrictBlack_apply (T : Finset (Black p q)) (x : Black p q → 𝔽₂) (e : ↥T) :
    restrictBlack T x e = x e.val :=
  rfl

/-- Extend an assignment on `T` by zero on all other black labels. -/
def extendBlack (T : Finset (Black p q)) :
    (↥T →₀ 𝔽₂) →ₗ[𝔽₂] (Black p q → 𝔽₂) :=
  LinearMap.pi fun e => if he : e ∈ T then Finsupp.lapply ⟨e, he⟩ else 0

@[simp]
theorem extendBlack_apply_mem (T : Finset (Black p q)) (x : ↥T →₀ 𝔽₂)
    (e : Black p q) (he : e ∈ T) :
    extendBlack T x e = x ⟨e, he⟩ := by
  rw [extendBlack, LinearMap.pi_apply, dite_eq_left he, Finsupp.lapply_apply]

@[simp]
theorem extendBlack_apply_notMem (T : Finset (Black p q)) (x : ↥T →₀ 𝔽₂)
    (e : Black p q) (he : e ∉ T) :
    extendBlack T x e = 0 := by
  rw [extendBlack, LinearMap.pi_apply, dite_eq_right he, LinearMap.zero_apply]

private theorem restrictBlack_extendBlack (T : Finset (Black p q)) (x : ↥T →₀ 𝔽₂) :
    restrictBlack T (extendBlack T x) = x := by
  apply Finsupp.ext
  rintro ⟨e, he⟩
  rw [restrictBlack_apply, extendBlack_apply_mem T x e he]

private theorem extendBlack_restrictBlack (T : Finset (Black p q)) (x : Black p q → 𝔽₂)
    (hx : ∀ e ∉ T, x e = 0) :
    extendBlack T (restrictBlack T x) = x := by
  funext e
  by_cases he : e ∈ T
  · rw [extendBlack_apply_mem T _ e he, restrictBlack_apply]
  · rw [extendBlack_apply_notMem T _ e he, hx e he]

/-- The face boundary read on the selected dual labels. -/
private def restrictedFaceBoundary (S : Finset (Black p q)) :
    (FaceCell p q → 𝔽₂) →ₗ[𝔽₂] (↥S →₀ 𝔽₂) :=
  (restrictBlack S).comp faceBoundary

/-- Primal divergence of an assignment on the retained labels. -/
def restrictedPrimalDivergence (T : Finset (Black p q)) :
    (↥T →₀ 𝔽₂) →ₗ[𝔽₂] (Primal p q → 𝔽₂) :=
  primalDivergence.comp (extendBlack T)

abbrev FacePotentialKernel (S : Finset (Black p q)) :=
  LinearMap.ker (restrictedFaceBoundary S)

abbrev EvenEdgesOn (T : Finset (Black p q)) :=
  LinearMap.ker (restrictedPrimalDivergence T)

theorem mem_facePotentialKernel_iff (S : Finset (Black p q)) (φ : FaceCell p q → 𝔽₂) :
    φ ∈ FacePotentialKernel S ↔ ∀ e ∈ S, faceBoundary φ e = 0 := by
  change restrictBlack S (faceBoundary φ) = 0 ↔ _
  constructor
  · intro h e he
    exact DFunLike.congr_fun h (⟨e, he⟩ : ↥S)
  · intro h
    exact Finsupp.ext fun e => h e.val e.property

private theorem extendBlack_restrictedBoundary (S : Finset (Black p q))
    (φ : FacePotentialKernel S) :
    extendBlack Sᶜ (restrictBlack Sᶜ (faceBoundary φ.val)) = faceBoundary φ.val :=
  extendBlack_restrictBlack Sᶜ _ fun e he =>
    (mem_facePotentialKernel_iff S φ.val).mp φ.property e (Finset.notMem_compl.mp he)

private theorem faceBoundary_extendedPotential (T : Finset (Black p q)) (x : EvenEdgesOn T) :
    faceBoundary (prefixPotential (extendBlack T x.val)) = extendBlack T x.val := by
  apply faceBoundary_prefixPotential
  apply LinearMap.mem_ker.mpr
  have hx : restrictedPrimalDivergence T x.val = 0 := LinearMap.mem_ker.mp x.property
  exact hx

private def restrictedExactnessInverse (S : Finset (Black p q)) (x : EvenEdgesOn Sᶜ) :
    FacePotentialKernel S :=
  ⟨prefixPotential (extendBlack Sᶜ x.val), by
    apply (mem_facePotentialKernel_iff S _).mpr
    intro e he
    rw [faceBoundary_extendedPotential Sᶜ x]
    exact extendBlack_apply_notMem Sᶜ x.val e (Finset.notMem_compl.mpr he)⟩

/-- Restrict the face boundary to the complementary labels. The inverse extends
the edge assignment by zero and takes the rectangle's prefix potential. -/
private def restrictedRectangleExactness (S : Finset (Black p q)) :
    FacePotentialKernel S ≃ₗ[𝔽₂] EvenEdgesOn Sᶜ where
  toLinearMap :=
    ((restrictBlack Sᶜ).comp (faceBoundary.comp (FacePotentialKernel S).subtype)).codRestrict
      (EvenEdgesOn Sᶜ) fun φ => by
        apply LinearMap.mem_ker.mpr
        change primalDivergence
          (extendBlack Sᶜ (restrictBlack Sᶜ (faceBoundary φ.val))) = 0
        rw [extendBlack_restrictedBoundary S φ]
        exact primalDivergence_faceBoundary _
  invFun := restrictedExactnessInverse S
  left_inv φ := by
    apply Subtype.ext
    change prefixPotential (extendBlack Sᶜ (restrictBlack Sᶜ (faceBoundary φ.val))) = φ.val
    rw [extendBlack_restrictedBoundary S φ, prefixPotential_faceBoundary]
  right_inv x := by
    apply Subtype.ext
    change restrictBlack Sᶜ (faceBoundary (prefixPotential (extendBlack Sᶜ x.val))) = x.val
    rw [faceBoundary_extendedPotential Sᶜ x]
    exact restrictBlack_extendBlack Sᶜ x.val

@[simp]
private theorem restrictedRectangleExactness_apply (S : Finset (Black p q)) (φ : FacePotentialKernel S)
    (e : ↥(Sᶜ)) :
    (restrictedRectangleExactness S φ).val e = faceBoundary φ.val e.val :=
  rfl

@[simp]
private theorem restrictedRectangleExactness_symm_apply (S : Finset (Black p q)) (x : EvenEdgesOn Sᶜ) :
    ((restrictedRectangleExactness S).symm x).val = prefixPotential (extendBlack Sᶜ x.val) :=
  rfl

theorem finrank_facePotentialKernel (S : Finset (Black p q)) :
    Module.finrank 𝔽₂ (FacePotentialKernel S) = Module.finrank 𝔽₂ (EvenEdgesOn Sᶜ) :=
  (restrictedRectangleExactness S).finrank_eq

/-- Evaluate a potential in the full restricted boundary kernel at the hole. -/
private def holeEvaluation (S : Finset (Black p q)) (z : FaceCell p q) :
    FacePotentialKernel S →ₗ[𝔽₂] 𝔽₂ :=
  (LinearMap.proj z).comp (FacePotentialKernel S).subtype

/-- The subspace of the restricted boundary kernel whose potentials vanish at the hole. -/
abbrev HoleFacePotentialKernel (S : Finset (Black p q)) (z : FaceCell p q) :=
  LinearMap.ker (holeEvaluation S z)

theorem mem_holeFacePotentialKernel_iff (S : Finset (Black p q)) (z : FaceCell p q)
    (φ : FacePotentialKernel S) :
    φ ∈ HoleFacePotentialKernel S z ↔ φ.val z = 0 :=
  LinearMap.mem_ker

private theorem finrank_holeFacePotentialKernel_add_range (S : Finset (Black p q)) (z : FaceCell p q) :
    Module.finrank 𝔽₂ (HoleFacePotentialKernel S z) +
      Module.finrank 𝔽₂ (LinearMap.range (holeEvaluation S z)) =
        Module.finrank 𝔽₂ (FacePotentialKernel S) := by
  rw [Nat.add_comm]
  exact (holeEvaluation S z).finrank_range_add_finrank_ker

theorem finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero
    (S : Finset (Black p q)) (z : FaceCell p q)
    (h : ∃ φ : FacePotentialKernel S, φ.val z ≠ 0) :
    Module.finrank 𝔽₂ (HoleFacePotentialKernel S z) + 1 =
      Module.finrank 𝔽₂ (FacePotentialKernel S) := by
  obtain ⟨φ, hφ⟩ := h
  have hsurj : Function.Surjective (holeEvaluation S z) := by
    intro a
    refine ⟨(a * (φ.val z)⁻¹) • φ, ?_⟩
    change (a * (φ.val z)⁻¹) * φ.val z = a
    rw [mul_assoc, inv_mul_cancel₀ hφ, mul_one]
  have hrange : LinearMap.range (holeEvaluation S z) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdim : Module.finrank 𝔽₂ (LinearMap.range (holeEvaluation S z)) = 1 :=
    (congrArg (fun U : Submodule 𝔽₂ 𝔽₂ => Module.finrank 𝔽₂ U) hrange).trans
      ((finrank_top 𝔽₂ 𝔽₂).trans (Module.finrank_self 𝔽₂))
  simpa only [hdim] using
    finrank_holeFacePotentialKernel_add_range S z

end

end ByunGridEncoding

namespace ByunGridEncoding

variable {p q : ℕ}

/-- The indicator of reaching the deleted face has zero boundary on the
selected dual edges and takes value one at the deleted face. -/
theorem exists_facePotentialKernel_ne_zero_of_dual_tail_bijection
    (S : Finset (Black p q)) (z : FaceCell p q)
    (f : ↥S ≃ {v : FaceCell p q // v ≠ z})
    (hsupport : ∀ e : ↥S, (dualEnds e.val).1 = some (f e).val ∨
      (dualEnds e.val).2 = some (f e).val) :
    ∃ φ : FacePotentialKernel S, φ.val z ≠ 0 := by
  classical
  let next : Dual p q → Dual p q := fun
    | none => none
    | some v =>
      if hv : v = z then some z
      else
        let ends := dualEnds (f.symm ⟨v, hv⟩).val
        if ends.1 = some v then ends.2 else ends.1
  have hnext_none : next none = none := rfl
  have hnext_root : next (some z) = some z := by
    simp [next]
  have hnext_tail (e : ↥S) :
      next (some (f e).val) =
        (if (dualEnds e.val).1 = some (f e).val then
          (dualEnds e.val).2 else (dualEnds e.val).1) := by
    have htail : (f e).val ≠ z := (f e).property
    have hinv : f.symm ⟨(f e).val, htail⟩ = e := f.symm_apply_apply e
    simp only [next, dite_eq_right htail, hinv]

  let reaches (d : Dual p q) : Prop := ∃ n : ℕ, (next^[n]) d = some z
  have hreach_next (d : Dual p q) : reaches (next d) ↔ reaches d := by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.succ, (Function.iterate_succ_apply next n d).trans hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        have hd : d = some z := hn
        exact ⟨0, by
          change next d = some z
          rw [hd, hnext_root]⟩
      | succ n =>
        exact ⟨n, (Function.iterate_succ_apply next n d).symm.trans hn⟩
  have hreach_root : reaches (some z) := ⟨0, rfl⟩
  have hreach_none : ¬ reaches none := by
    rintro ⟨n, hn⟩
    have hnone : (next^[n]) (none : Dual p q) = none :=
      Function.iterate_fixed (f := next) (x := (none : Dual p q)) hnext_none n
    exact Option.some_ne_none z (hn.symm.trans hnone)

  let bit (d : Dual p q) : ZMod 2 := if reaches d then 1 else 0
  have hbit_next (d : Dual p q) : bit (next d) = bit d := by
    simp only [bit, hreach_next d]
  have hbit_none : bit none = 0 := ite_eq_right hreach_none
  have hbit_root : bit (some z) = 1 := ite_eq_left hreach_root
  let potential : FaceCell p q → ZMod 2 := fun v => bit (some v)
  have hfaceValue (d : Dual p q) : faceValue potential d = bit d := by
    cases d with
    | none => exact hbit_none.symm
    | some v => rfl

  refine ⟨⟨potential, (mem_facePotentialKernel_iff S potential).2 ?_⟩, ?_⟩
  · intro e he
    let edge : ↥S := ⟨e, he⟩
    have hend : bit (dualEnds e).1 = bit (dualEnds e).2 := by
      change bit (dualEnds edge.val).1 = bit (dualEnds edge.val).2
      have hstep := hnext_tail edge
      rcases hsupport edge with hleft | hright
      · rw [ite_eq_left hleft, ← hleft] at hstep
        rw [← hstep, hbit_next]
      · have hne : (dualEnds edge.val).1 ≠ some (f edge).val := fun h =>
          dualEnds_ne z edge.val (h.trans hright.symm)
        rw [ite_eq_right hne, ← hright] at hstep
        rw [← hstep, hbit_next]
    simp only [faceBoundary_apply, hfaceValue, hend, CharTwo.add_self_eq_zero]
  · change bit (some z) ≠ 0
    rw [hbit_root]
    exact one_ne_zero

end ByunGridEncoding
