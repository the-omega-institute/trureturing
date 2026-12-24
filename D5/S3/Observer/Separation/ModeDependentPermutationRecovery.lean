/- GID: D5/S3/Observer/Separation/ModeDependentPermutationRecovery
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/ModeDependentPermutationRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact recovery of a permutation composite from mode-dependent coefficient rows. -/

import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype

/-! Recovery from two independently permuted rows whose values depend on the first output. -/

set_option autoImplicit false

namespace D5.S3.Observer.Separation.ModeDependentPermutationRecovery

open Function
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {I L R : Type*}

/-- Each pair of positions has the same comparison in every mode. -/
def SameWeakOrder [LE L] (a : I → I → L) : Prop :=
  ∀ m n i j, a m i ≤ a m j ↔ a n i ≤ a n j

private theorem SameWeakOrder.eq_iff [PartialOrder L] {a : I → I → L}
    (h : SameWeakOrder a) (m n i j : I) :
    a m i = a m j ↔ a n i = a n j := by
  rw [le_antisymm_iff, le_antisymm_iff, h m n i j, h m n j i]

private theorem eq_of_same_order_of_perm [Finite I] [LinearOrder L]
    {f g : I → L} (order : ∀ i j, f i ≤ f j ↔ g i ≤ g j)
    (p : Equiv.Perm I) (perm : ∀ i, g i = f (p i)) : f = g := by
  classical
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let row : Fin (Fintype.card I) → L := f ∘ e
  let s := Tuple.sort row
  let t := ((s.trans e).trans p).trans e.symm
  have sorted : Monotone (row ∘ s) := Tuple.monotone_sort row
  have sorted' : Monotone (row ∘ t) := by
    intro i j hij
    simpa only [row, t, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      ← perm] using (order (e (s i)) (e (s j))).mp (sorted hij)
  have same := Tuple.unique_monotone sorted sorted'
  apply funext
  intro i
  obtain ⟨k, rfl⟩ := (s.trans e).surjective i
  simpa only [row, t, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    ← perm] using congrFun same k

/-- Both rows use the mode selected by the first permutation at the fixed input. -/
def readout (a : I → I → L) (b : I → I → R) (x : I)
    (state : Equiv.Perm I × Equiv.Perm I) : (I → L) × (I → R) :=
  (a (state.1 x) ∘ state.1.symm, b (state.1 x) ∘ state.2.symm)

private theorem row_eq_of_readout_eq [Finite I] [LinearOrder L] [LinearOrder R]
    {a : I → I → L} {b : I → I → R} (ha : SameWeakOrder a) (hb : SameWeakOrder b)
    {x : I} {s t : Equiv.Perm I × Equiv.Perm I}
    (h : readout a b x s = readout a b x t) :
    (a (s.1 x), b (s.1 x)) = (a (t.1 x), b (t.1 x)) := by
  apply Prod.ext
  · refine eq_of_same_order_of_perm (ha (s.1 x) (t.1 x)) (t.1.trans s.1.symm) ?_
    intro i
    simpa [readout] using (congrFun (congrArg Prod.fst h) (t.1 i)).symm
  · refine eq_of_same_order_of_perm (hb (s.1 x) (t.1 x)) (t.2.trans s.2.symm) ?_
    intro i
    simpa [readout] using (congrFun (congrArg Prod.snd h) (t.2 i)).symm

/-- A whole-readout decoder exists exactly when the second rows are injective and
either the first row distinguishes the distinguished position or the paired rows
distinguish every mode. The tied positions of the first row are read in mode `x`. -/
theorem recovery_iff [Finite I] [LinearOrder L] [LinearOrder R]
    (x : I) (a : I → I → L) (b : I → I → R)
    (ha : SameWeakOrder a) (hb : SameWeakOrder b) :
    (∃ decode : ((I → L) × (I → R)) → I, ∀ s : Equiv.Perm I × Equiv.Perm I,
      decode (readout a b x s) = s.2 (s.1 x)) ↔
    (∀ m, Injective (b m)) ∧
      ((∀ i, a x i = a x x → i = x) ∨ Injective (fun m => (a m, b m))) := by
  classical
  let target : Equiv.Perm I × Equiv.Perm I → I := fun s => s.2 (s.1 x)
  have criteria := (target_recovery_criterion (readout a b x) target).1
  constructor
  · rintro ⟨decode, hdecode⟩
    have fiber := criteria.mp ⟨decode, funext fun s => (hdecode s).symm⟩
    constructor
    · intro m i j he
      have tie := (hb.eq_iff m i i j).mp he
      let A := Equiv.swap x i
      let s : Equiv.Perm I × Equiv.Perm I := (A, Equiv.refl I)
      let t : Equiv.Perm I × Equiv.Perm I := (A, Equiv.swap i j)
      have same : readout a b x s = readout a b x t := by
        apply Prod.ext
        · rfl
        · funext k
          simpa [readout, s, t, A] using (Equiv.apply_swap_eq_self tie k).symm
      simpa [target, s, t, A] using fiber same
    · by_contra! fail
      obtain ⟨⟨y, hxy, hyx⟩, failure⟩ := fail
      obtain ⟨m, n, sameRows, hmn⟩ := not_injective_iff.mp failure
      let source : Bool → I := fun bit => if bit then y else x
      let values : Bool → I := fun bit => if bit then n else m
      have hsource : Injective source := Bool.injective_iff.mpr hyx.symm
      have hvalues : Injective values := Bool.injective_iff.mpr hmn
      obtain ⟨A, hA⟩ := Equiv.Perm.exists_extending_pair source values hsource hvalues
      have hm : A x = m := hA false
      have hAy : A y = n := hA true
      let A' := (Equiv.swap x y).trans A
      have hn' : A' x = n := by simpa [A'] using hAy
      let s : Equiv.Perm I × Equiv.Perm I := (A, Equiv.refl I)
      let t : Equiv.Perm I × Equiv.Perm I := (A', Equiv.refl I)
      have tie := (ha.eq_iff x m y x).mp hxy
      have same : readout a b x s = readout a b x t := by
        apply Prod.ext
        · funext k
          change a (A x) (A.symm k) = a (A' x) (A'.symm k)
          have ha' : a m = a n := congrArg Prod.fst sameRows
          rw [hm, hn', ← ha']
          simpa [A'] using (Equiv.apply_swap_eq_self tie.symm (A.symm k)).symm
        · simpa [readout, s, t, hm, hn'] using congrArg Prod.snd sameRows
      exact hmn (by simpa [target, s, t, hm, hn'] using fiber same)
  · rintro ⟨binj, hfirst⟩
    suffices fibers : ∀ ⦃s t⦄, readout a b x s = readout a b x t → target s = target t by
      obtain ⟨decode, hd⟩ := criteria.mpr fibers
      exact ⟨decode, fun s => (congrFun hd s).symm⟩
    intro s t he
    have rows := row_eq_of_readout_eq ha hb he
    have bs : s.2 = t.2 := by
      apply Equiv.symm_bijective.injective
      ext i
      apply binj (s.1 x)
      have hread := congrFun (congrArg Prod.snd he) i
      change b (s.1 x) (s.2.symm i) = b (t.1 x) (t.2.symm i) at hread
      have hb' : b (s.1 x) = b (t.1 x) := congrArg Prod.snd rows
      rwa [← hb'] at hread
    have ms : s.1 x = t.1 x := by
      rcases hfirst with firstRow | modes
      · have hread := congrFun (congrArg Prod.fst he) (s.1 x)
        change a (s.1 x) (s.1.symm (s.1 x)) = a (t.1 x) (t.1.symm (s.1 x)) at hread
        have ha' : a (s.1 x) = a (t.1 x) := congrArg Prod.fst rows
        rw [Equiv.symm_apply_apply, ← ha'] at hread
        have hpos : t.1.symm (s.1 x) = x := firstRow _ ((ha.eq_iff (s.1 x) x _ _).mp hread.symm)
        simpa only [Equiv.apply_symm_apply] using congrArg t.1 hpos
      · exact modes rows
    simp only [target, bs, ms]

#print axioms recovery_iff

end D5.S3.Observer.Separation.ModeDependentPermutationRecovery
