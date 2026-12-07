/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The induced left weak order on odd Wachs permutations is a lattice. -/

import D5.S3.Combinatorics.Permutation.WachsWeakOrder.Join
import D5.S3.Combinatorics.Permutation.WachsWeakOrder.WeakLength
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder

private theorem perm_eq_of_leftWeakLE {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (huv : LeftWeakLE u v) (hvu : LeftWeakLE v u) : u = v := by
  have agree : ∀ ⦃i j⦄, u i < u j → v i < v j := by
    intro i j hij
    have hne : i ≠ j := fun H => hij.ne (congrArg u H)
    refine lt_of_le_of_ne (le_of_not_gt fun H => ?_) (fun H => hne (v.injective H))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hij.not_gt (hvu ⟨h, H⟩).2
    · exact H.not_gt (huv ⟨h, hij⟩).2
  have mono : StrictMono (u.symm.trans v) := by
    intro a b h
    change v (u.symm a) < v (u.symm b)
    apply agree
    simpa only [u.apply_symm_apply] using h
  apply Equiv.ext
  intro i
  have h := congrFun mono.eq_id (u i)
  change v (u.symm (u i)) = u i at h
  simpa only [u.symm_apply_apply] using h.symm

variable {m : ℕ}

private theorem isWachs_refl (m : ℕ) : IsWachs (Equiv.refl (Pos m)) :=
  fun _ hx => mate_adjacent hx

private theorem leftWeakLE_refl_perm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    LeftWeakLE (Equiv.refl (Fin n)) w :=
  fun _ _ h => (h.1.not_gt h.2).elim

/-- Greatest lower bound of two Wachs permutations under the induced order. -/
theorem exists_leftWeak_meet (u v : Perm m) (hu : IsWachs u) (hv : IsWachs v) :
    ∃ g : Perm m, IsWachs g ∧ LeftWeakLE g u ∧ LeftWeakLE g v ∧
      ∀ w : Perm m, IsWachs w → LeftWeakLE w u → LeftWeakLE w v → LeftWeakLE w g := by
  classical
  let lower := Finset.univ.filter (fun w : Perm m => IsWachs w ∧ LeftWeakLE w u ∧ LeftWeakLE w v)
  have mem_lower (w : Perm m) :
      w ∈ lower ↔ IsWachs w ∧ LeftWeakLE w u ∧ LeftWeakLE w v := by simp [lower]
  have nonempty : lower.Nonempty :=
    ⟨Equiv.refl _, (mem_lower _).mpr ⟨isWachs_refl m, leftWeakLE_refl_perm u, leftWeakLE_refl_perm v⟩⟩
  obtain ⟨g, hg, hmax⟩ := lower.exists_max_image inversionLength nonempty
  obtain ⟨hWachs, hgu, hgv⟩ := (mem_lower g).mp hg
  refine ⟨g, hWachs, hgu, hgv, fun w hw hwu hwv => ?_⟩
  obtain ⟨j, hj, hgj, hwj, hleast⟩ := exists_leftWeak_join g w hWachs hw
  have hjmem := (mem_lower j).mpr ⟨hj, hleast u hu hgu hwu, hleast v hv hgv hwv⟩
  have eq := Finset.eq_of_subset_of_card_le (leftWeakLE_iff_subset.mp hgj) (hmax _ hjmem)
  exact leftWeakLE_iff_subset.mpr (eq.symm ▸ leftWeakLE_iff_subset.mp hwj)

/-- The Wachs permutations in degree `2m+1`. -/
def OddWachs (m : ℕ) := {w : Perm m // IsWachs w}

instance : PartialOrder (OddWachs m) where
  le u v := LeftWeakLE u.val v.val
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ huv hvw := fun _ _ h => hvw (huv h)
  le_antisymm _ _ huv hvu := Subtype.ext (perm_eq_of_leftWeakLE huv hvu)

private theorem exists_isLUB_pair (u v : OddWachs m) : ∃ h : OddWachs m, IsLUB {u, v} h := by
  obtain ⟨h, hh, h₁, h₂, hleast⟩ := exists_leftWeak_join u.val v.val u.property v.property
  refine ⟨⟨h, hh⟩, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact h₁
    · rw [Set.mem_singleton_iff.mp hx]
      exact h₂
  · intro w hw
    exact hleast w.val w.property (hw (Set.mem_insert _ _)) (hw (Set.mem_insert_of_mem _ rfl))

private theorem exists_isGLB_pair (u v : OddWachs m) : ∃ g : OddWachs m, IsGLB {u, v} g := by
  obtain ⟨g, hg, h₁, h₂, hgreatest⟩ := exists_leftWeak_meet u.val v.val u.property v.property
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact h₁
    · rw [Set.mem_singleton_iff.mp hx]
      exact h₂
  · intro w hw
    exact hgreatest w.val w.property (hw (Set.mem_insert _ _)) (hw (Set.mem_insert_of_mem _ rfl))

/-- Brenti–Sentinelli §6, Problem 1, in odd degree with the induced left weak order. -/
noncomputable instance oddWachsLattice (m : ℕ) : Lattice (OddWachs m) :=
  Lattice.ofIsLUBofIsGLB
    (fun u v => (exists_isLUB_pair u v).choose)
    (fun u v => (exists_isGLB_pair u v).choose)
    (fun u v => (exists_isLUB_pair u v).choose_spec)
    (fun u v => (exists_isGLB_pair u v).choose_spec)

end D5.S3.Combinatorics.Permutation.WachsWeakOrder
