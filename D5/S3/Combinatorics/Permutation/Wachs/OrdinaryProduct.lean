/- GID: D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary Wachs window hull maps to the product of a permutation orbit hull and a cube. -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# The ordinary even Wachs polytope

Brenti–Sentinelli, *Wachs permutations, Bruhat order and weak order*,
arXiv:2212.04932v1, §2 and Proposition 3.2. The source definition tests
adjacency of the positions of the value pairs {1,2}, {3,4}, and so on.
The one-line coordinates are one-based; the Lean indices are zero-based.
-/

open Set
open scoped BigOperators

namespace WachsOrdinaryProduct

abbrev Window (m : ℕ) := Fin (m * 2) → ℝ
abbrev Coordinates (m : ℕ) := Fin m → ℝ

def pairIndex (m : ℕ) : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv

@[simp] theorem pairIndex_val {m : ℕ} (i : Fin m) (j : Fin 2) :
    (pairIndex m (i, j)).val = j.val + 2 * i.val := rfl

/-- The original inverse-position test, with zero-based indices. -/
def IsWachs {m : ℕ} (p : Equiv.Perm (Fin (m * 2))) : Prop :=
  ∀ i : Fin m, Nat.dist (p.symm (pairIndex m (i, 0))).val
    (p.symm (pairIndex m (i, 1))).val ≤ 1

private def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] private theorem flip_zero : flip 0 = 1 := by decide
@[simp] private theorem flip_one : flip 1 = 0 := by decide
@[simp] private theorem flip_flip (j : Fin 2) : flip (flip j) = j := by
  fin_cases j <;> decide

private def partner (m : ℕ) (k : Fin (m * 2)) : Fin (m * 2) :=
  pairIndex m ((pairIndex m).symm k |>.1, flip ((pairIndex m).symm k |>.2))

@[simp] private theorem partner_index {m : ℕ} (i : Fin m) (j : Fin 2) :
    partner m (pairIndex m (i, j)) = pairIndex m (i, flip j) := by simp [partner]

@[simp] private theorem partner_partner {m : ℕ} (k : Fin (m * 2)) :
    partner m (partner m k) = k := by
  obtain ⟨⟨i,j⟩, rfl⟩ := (pairIndex m).surjective k
  simp

/-- An involution pairing adjacent, distinct positions on a path is forced
to join positions 1 and 2, then 3 and 4, and so on. -/
private theorem forced_pairs {m : ℕ} (q : Fin (m * 2) → Fin (m * 2))
    (hinv : Function.Involutive q)
    (hadj : ∀ k, Nat.dist (q k).val k.val = 1) (k : Fin (m * 2)) :
    q k = partner m k := by
  have forward : ∀ i : Fin m, q (pairIndex m (i, 0)) = pairIndex m (i, 1) := by
    intro i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      have ha := hadj (pairIndex m (i, 0))
      simp only [pairIndex_val, Fin.val_zero, Nat.zero_add, Nat.dist] at ha
      apply Fin.ext
      simp only [pairIndex_val, Fin.val_one]
      by_contra h
      have hi : 0 < i.val := by omega
      let j : Fin m := ⟨i.val - 1, by omega⟩
      have hj := ih j (show j < i from by change i.val - 1 < i.val; omega)
      have hprev : q (pairIndex m (i, 0)) = pairIndex m (j, 1) := by
        apply Fin.ext
        simp only [pairIndex_val, Fin.val_one]
        change _ = 1 + 2 * (i.val - 1)
        omega
      have he := hinv (pairIndex m (j, 0))
      rw [hj, ← hprev, hinv] at he
      have hv := congrArg Fin.val he
      simp only [pairIndex_val, Fin.val_zero, Nat.zero_add] at hv
      change 2 * i.val = 2 * (i.val - 1) at hv
      omega
  obtain ⟨⟨i,j⟩, rfl⟩ := (pairIndex m).surjective k
  fin_cases j
  · simpa using forward i
  · have hh := hinv (pairIndex m (i, 0))
    rw [forward] at hh
    simpa using hh

private theorem isWachs_iff_commutes {m : ℕ} (p : Equiv.Perm (Fin (m * 2))) :
    IsWachs p ↔ ∀ k, p (partner m k) = partner m (p k) := by
  constructor
  · intro h
    let q : Fin (m * 2) → Fin (m * 2) := fun k => p.symm (partner m (p k))
    have hq : Function.Involutive q := by intro k; simp [q]
    have ha : ∀ k, Nat.dist (q k).val k.val = 1 := by
      intro k
      obtain ⟨⟨i,j⟩, hp⟩ := (pairIndex m).surjective (p k)
      have hk : k = p.symm (pairIndex m (i,j)) := by rw [hp, p.symm_apply_apply]
      have hne : (p.symm (pairIndex m (i, 0))).val ≠
          (p.symm (pairIndex m (i, 1))).val := by
        intro he
        have hj := congrArg Prod.snd ((pairIndex m).injective (p.symm.injective (Fin.ext he)))
        exact (by decide : (0 : Fin 2) ≠ 1) hj
      have hd : Nat.dist (p.symm (pairIndex m (i, 0))).val
          (p.symm (pairIndex m (i, 1))).val = 1 := by
        have hh := h i
        simp only [Nat.dist] at hh ⊢
        omega
      rw [hk]
      fin_cases j
      · simpa [q, Nat.dist_comm] using hd
      · simpa [q] using hd
    intro k
    have hh := congrArg p (forced_pairs q hq ha k)
    simpa [q] using hh.symm
  · intro h i
    have hh := h (p.symm (pairIndex m (i, 0)))
    rw [p.apply_symm_apply, partner_index, flip_zero] at hh
    have he := p.injective (hh.trans (p.apply_symm_apply _).symm)
    rw [← he]
    obtain ⟨⟨j,l⟩, hl⟩ := (pairIndex m).surjective (p.symm (pairIndex m (i, 0)))
    rw [← hl, partner_index]
    fin_cases l <;> simp [Nat.dist]

private def onPairs {m : ℕ} (p : Equiv.Perm (Fin (m * 2))) :
    Equiv.Perm (Fin m × Fin 2) :=
  (pairIndex m).trans (p.trans (pairIndex m).symm)

private theorem onPairs_second {m : ℕ} {p : Equiv.Perm (Fin (m * 2))}
    (h : IsWachs p) (i : Fin m) (j : Fin 2) :
    onPairs p (i, flip j) = ((onPairs p (i,j)).1, flip (onPairs p (i,j)).2) := by
  apply (pairIndex m).injective
  change pairIndex m ((pairIndex m).symm (p (pairIndex m (i, flip j)))) =
    pairIndex m (((pairIndex m).symm (p (pairIndex m (i,j)))).1,
      flip ((pairIndex m).symm (p (pairIndex m (i,j)))).2)
  rw [Equiv.apply_symm_apply, ← partner_index, (isWachs_iff_commutes p).mp h]
  rfl

private def orient (b : Fin 2) : Equiv.Perm (Fin 2) :=
  if b = 0 then Equiv.refl _ else flip

@[simp] private theorem orient_involutive (b j : Fin 2) :
    orient b (orient b j) = j := by fin_cases b <;> fin_cases j <;> decide

private theorem orient_flip (b j : Fin 2) : orient b (flip j) = flip (orient b j) := by
  fin_cases b <;> fin_cases j <;> decide

@[simp] private theorem orient_zero (b : Fin 2) : orient b 0 = b := by
  fin_cases b <;> decide

def blockPerm {m : ℕ} (u : Equiv.Perm (Fin m)) (b : Fin m → Fin 2) :
    Equiv.Perm (Fin (m * 2)) :=
  (pairIndex m).symm.trans <|
    (show Fin m × Fin 2 ≃ Fin m × Fin 2 from
      { toFun := fun (i,j) => (u i, orient (b i) j)
        invFun := fun (i,j) => (u.symm i, orient (b (u.symm i)) j)
        left_inv := by rintro ⟨i,j⟩; simp
        right_inv := by rintro ⟨i,j⟩; simp }).trans (pairIndex m)

@[simp] theorem blockPerm_index {m : ℕ} (u : Equiv.Perm (Fin m)) (b : Fin m → Fin 2)
    (i : Fin m) (j : Fin 2) :
    blockPerm u b (pairIndex m (i,j)) = pairIndex m (u i, orient (b i) j) := by
  simp [blockPerm]

theorem blockPerm_isWachs {m : ℕ} (u : Equiv.Perm (Fin m)) (b : Fin m → Fin 2) :
    IsWachs (blockPerm u b) := by
  apply (isWachs_iff_commutes _).2
  intro k
  obtain ⟨⟨i,j⟩, rfl⟩ := (pairIndex m).surjective k
  simp [orient_flip]

theorem exists_blockPerm {m : ℕ} {p : Equiv.Perm (Fin (m * 2))} (h : IsWachs p) :
    ∃ (u : Equiv.Perm (Fin m)) (b : Fin m → Fin 2), p = blockPerm u b := by
  let f := onPairs p
  let g : Fin m → Fin m := fun i => (f (i,0)).1
  let b : Fin m → Fin 2 := fun i => (f (i,0)).2
  have hf : ∀ (i : Fin m) (j : Fin 2), f (i,j) = (g i, orient (b i) j) := by
    intro i j
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, orient_zero]
      exact (Prod.eta _).symm
    · have he := onPairs_second h i 0
      change f (i, flip 0) = (g i, flip (b i)) at he
      rw [flip_zero] at he
      change f (i, 1) = (g i, orient (b i) 1)
      rw [he, ← flip_zero, orient_flip, orient_zero]
  have hs : Function.Surjective g := by
    intro i
    obtain ⟨⟨j,k⟩, hj⟩ := f.surjective (i, 0)
    rw [hf] at hj
    exact ⟨j, congrArg Prod.fst hj⟩
  let u := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨u, b, ?_⟩
  apply Equiv.ext
  intro k
  obtain ⟨⟨i,j⟩, rfl⟩ := (pairIndex m).surjective k
  rw [blockPerm_index]
  exact (Equiv.apply_symm_apply (pairIndex m) _).symm.trans
    (congrArg (pairIndex m) (hf i j))

/-- Coordinates of a permutation window use the original values 1 through 2m. -/
def window {m : ℕ} (p : Equiv.Perm (Fin (m * 2))) : Window m :=
  fun k => ((p k).val : ℝ) + 1

def generators (m : ℕ) : Set (Window m) :=
  {x | ∃ p : Equiv.Perm (Fin (m * 2)), IsWachs p ∧ window p = x}

noncomputable def weight {m : ℕ} (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 3 / 2

noncomputable def meanGenerators (m : ℕ) : Set (Coordinates m) :=
  Set.range fun u : Equiv.Perm (Fin m) => weight ∘ u

def orientationSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

def signGenerators (m : ℕ) : Set (Coordinates m) :=
  Set.range fun b : Fin m → Fin 2 => orientationSign ∘ b

noncomputable def pairMeanDifferenceLinear (m : ℕ) :
    Window m ≃ₗ[ℝ] Coordinates m × Coordinates m where
  toFun x := (fun i => (x (pairIndex m (i,0)) + x (pairIndex m (i,1))) / 2,
    fun i => x (pairIndex m (i,1)) - x (pairIndex m (i,0)))
  invFun z := fun k =>
    let (i,j) := (pairIndex m).symm k
    if j = 0 then z.1 i - z.2 i / 2 else z.1 i + z.2 i / 2
  left_inv x := by
    funext k
    obtain ⟨⟨i,j⟩, rfl⟩ := (pairIndex m).surjective k
    fin_cases j <;> simp <;> ring
  right_inv z := by
    apply Prod.ext <;> funext i <;> simp
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp <;> ring
  map_smul' a x := by
    apply Prod.ext <;> funext i <;> simp <;> ring

noncomputable def pairMeanDifference (m : ℕ) :
    Window m ≃ᵃ[ℝ] Coordinates m × Coordinates m :=
  (pairMeanDifferenceLinear m).toAffineEquiv

@[simp] theorem pairMeanDifference_apply {m : ℕ} (x : Window m) :
    pairMeanDifference m x =
      (fun i => (x (pairIndex m (i,0)) + x (pairIndex m (i,1))) / 2,
       fun i => x (pairIndex m (i,1)) - x (pairIndex m (i,0))) := rfl

theorem pairMeanDifference_blockPerm {m : ℕ} (u : Equiv.Perm (Fin m)) (b : Fin m → Fin 2) :
    pairMeanDifference m (window (blockPerm u b)) = (weight ∘ u, orientationSign ∘ b) := by
  apply Prod.ext <;> funext i
  all_goals
    simp only [pairMeanDifference_apply, window, Function.comp_apply, blockPerm_index, weight,
      orientationSign, pairIndex_val]
    generalize b i = v
    fin_cases v <;> norm_num [orient, Fin.val_one] <;> ring

theorem generator_image (m : ℕ) :
    pairMeanDifference m '' generators m = meanGenerators m ×ˢ signGenerators m := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨u,b,rfl⟩ := exists_blockPerm hp
    rw [pairMeanDifference_blockPerm]
    exact ⟨⟨u,rfl⟩,⟨b,rfl⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨b,hb⟩⟩
    exact ⟨window (blockPerm u b), ⟨_, blockPerm_isWachs u b, rfl⟩,
      (pairMeanDifference_blockPerm u b).trans (Prod.ext hu hb)⟩

def polytope (m : ℕ) : Set (Window m) := convexHull ℝ (generators m)

theorem polytope_image (m : ℕ) :
    pairMeanDifference m '' polytope m =
      convexHull ℝ (meanGenerators m) ×ˢ convexHull ℝ (signGenerators m) := by
  rw [polytope, ← AffineEquiv.coe_toAffineMap, (pairMeanDifference m).toAffineMap.image_convexHull,
    AffineEquiv.coe_toAffineMap, generator_image, convexHull_prod]

end WachsOrdinaryProduct
