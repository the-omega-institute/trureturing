/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePortChainMinor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePortChainMinor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered minors of a forward unit chain have at most one supported permutation. Deleting one exit row and one entrance column gives weight one exactly when the interval contains the forced port. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.ExactOnePortChainMinor
open Finset
set_option autoImplicit false
variable {n k : ℕ} {R : Type*} [CommSemiring R]

/-- The forced port loses its diagonal, and every forward edge has unit weight. -/
def chain (p : Fin n) : Matrix (Fin n) (Fin n) R := fun i j =>
  if (i=j ∧ i≠p) ∨ j.val=i.val+1 then 1 else 0

theorem unique_order (r c : Fin k → Fin n) (hr : StrictMono r) (hc : StrictMono c)
    (σ : Equiv.Perm (Fin k))
    (band : ∀ j, (r (σ j)).val ≤ (c j).val ∧ (c j).val ≤ (r (σ j)).val+1) :
    σ=Equiv.refl _ := by
  have mono : StrictMono σ := by
    intro i j ij
    by_contra! rev
    have ne := σ.injective.ne ij.ne.symm
    have down := hr (lt_of_le_of_ne rev ne)
    have up := hc ij
    have l := (band i).1
    have h := (band j).2
    change (r (σ j)).val < (r (σ i)).val at down
    change (c i).val < (c j).val at up
    omega
  have inv : StrictMono σ.symm := by
    intro i j h
    exact mono.lt_iff_lt.mp (by simpa using h)
  exact Equiv.ext (fun i => le_antisymm (by simpa using (inv.le_apply (x:=σ i))) mono.le_apply)

theorem minor (p : Fin n) (r c : Fin k → Fin n) (hr : StrictMono r) (hc : StrictMono c) :
    ((chain (R:=R) p).submatrix r c).permanent = ∏ j, chain p (r j) (c j) := by
  rw [Matrix.permanent]
  apply (sum_eq_single (Equiv.refl _) ?_ ?_).trans rfl
  · intro σ _ ne
    by_contra nz
    have each (j) : ((chain (R:=R) p).submatrix r c) (σ j) j≠0 := by
      intro z
      exact nz (prod_eq_zero (mem_univ j) z)
    apply ne
    apply unique_order r c hr hc σ
    intro j
    have ok := each j
    change (if _ then (1:R) else 0)≠0 at ok
    split at ok
    · rename_i yes
      rcases yes with ⟨eq,_⟩|h
      · simp [eq]
      · omega
    · exact False.elim (ok rfl)
  · simp

private theorem skip (h : Fin (n+1)) (i : Fin n) :
    (h.succAbove i).val=if i.val<h.val then i.val else i.val+1 := by
  by_cases lt : i.val < h.val
  · rw [Fin.succAbove_of_castSucc_lt h i lt,ite_eq_left_iff.mpr (by simp [lt])]
    rfl
  · rw [Fin.succAbove_of_le_castSucc h i (le_of_not_gt lt),ite_eq_right_iff.mpr (by simp [lt])]
    rfl

theorem one_hole (p a b : Fin (n+1)) :
    ((chain (R:=R) p).submatrix b.succAbove a.succAbove).permanent =
      if a≤p ∧ p≤b then 1 else 0 := by
  rw [minor _ _ _ (Fin.strictMono_succAbove b) (Fin.strictMono_succAbove a)]
  by_cases ok : a≤p ∧ p≤b
  · rw [ite_eq_left_iff.mpr (by simp [ok])]
    apply prod_eq_one
    intro i _
    unfold chain
    apply ite_eq_left_iff.mpr
    intro bad
    simp only [Fin.ext_iff,ne_eq,skip] at bad
    change a.val≤p.val ∧ p.val≤b.val at ok
    split_ifs at bad <;> omega
  · rw [ite_eq_right_iff.mpr (by simp [ok])]
    have killed : ∃ i : Fin n, ¬((b.succAbove i=a.succAbove i ∧ b.succAbove i≠p) ∨
        (a.succAbove i).val=(b.succAbove i).val+1) := by
      by_cases back : b<a
      · let i : Fin n := ⟨b.val,by omega⟩
        refine ⟨i,?_⟩
        simp [i,Fin.ext_iff,skip,show b.val<a.val from back]
        omega
      · by_cases before : p<a
        · let i : Fin n := ⟨p.val,by omega⟩
          refine ⟨i,?_⟩
          simp [i,Fin.ext_iff,skip,show p.val<a.val from before,show p.val<b.val by omega]
        · have past : b<p := by omega
          let i : Fin n := ⟨p.val-1,by omega⟩
          refine ⟨i,?_⟩
          simp only [Fin.ext_iff,ne_eq,skip,i]
          split_ifs <;> omega
    obtain ⟨i,hi⟩ := killed
    apply prod_eq_zero (mem_univ i)
    simp [chain,hi]

/-- With exits in the suffix and entrances in the strict prefix, at least two deleted
    columns leave too few available columns for the rows before the forced port. -/
theorem multiple_holes (p : Fin n) (r c : Fin k → Fin n) (hr : StrictMono r) (hc : StrictMono c)
    (rows : ∀ x < p, ∃ i, r i=x) (cols : ∀ x ≥ p, ∃ i, c i=x) (holes : k+1 < n) :
    ((chain (R:=R) p).submatrix r c).permanent=0 := by
  rw [minor p r c hr hc]
  by_contra nz
  have bound (i) : (c i).val≤(r i).val+1 := by
    have ok : chain (R:=R) p (r i) (c i)≠0 := fun h => nz (prod_eq_zero (mem_univ i) h)
    unfold chain at ok
    split at ok
    · rename_i live
      rcases live with ⟨eq,_⟩|step
      · simp [eq]
      · omega
    · exact False.elim (ok rfl)
  let C := univ.image c
  have before (x : ↥(Iio p)) := rows x.val (mem_Iio.mp x.property)
  choose slot parent using before
  let f (x : ↥(Iio p)) : ↥(C.filter (fun j => j≤p)) := ⟨c (slot x),mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ _),by
      have step := bound (slot x)
      rw [parent] at step
      have lt := mem_Iio.mp x.property
      exact show (c (slot x)).val≤p.val by omega⟩⟩
  have inject : Function.Injective f := by
    intro x y eq
    have h := hc.injective (congrArg Subtype.val eq)
    exact Subtype.ext ((parent x).symm.trans ((congrArg r h).trans (parent y)))
  have prefixCount := Fintype.card_le_of_injective f inject
  simp only [Fintype.card_coe,Fin.card_Iio] at prefixCount
  have suffixSet : C.filter (fun j => ¬j≤p)=Ioi p := by
    ext j
    simp only [mem_filter,mem_Ioi,not_le]
    constructor
    · exact And.right
    · intro high
      obtain ⟨i,rfl⟩ := cols j high.le
      exact ⟨mem_image_of_mem _ (mem_univ _),high⟩
  have split : (C.filter (fun j => j≤p)).card + (C.filter (fun j => ¬j≤p)).card = C.card := card_filter_add_card_filter_not (fun j => j≤p)
  rw [suffixSet,Fin.card_Ioi,show C.card=k by simp [C,card_image_of_injective _ hc.injective]] at split
  omega

theorem no_holes (p : Fin n) : (chain (R:=R) p).permanent=0 := by
  have h := minor (R:=R) p id id strictMono_id strictMono_id
  change (chain p).permanent=_ at h
  rw [h]
  apply prod_eq_zero (mem_univ p)
  simp [chain]

end D5.S3.Geometry.AngularReadouts.ExactOnePortChainMinor
