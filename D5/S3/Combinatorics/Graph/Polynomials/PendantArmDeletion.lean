/- GID: D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Deletion isomorphisms before and after moving the tip of a pendant arm. -/

import D5.S3.Combinatorics.Graph.Distances.TreeGraft
import D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Graph isomorphisms for deleting the root or its closed neighborhood before and after a pendant tip move. -/

set_option autoImplicit false

open SimpleGraph OmegaMath.TreeGraft
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.PendantDeletionIso

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {v : V} {a b : ℕ} (X : PendantArm T v a) (Y : PendantArm T v b)

/-- The vertices left after removing the root and both positive-index arm images. -/
def core [DecidableEq V] : Finset V :=
  Finset.univ.erase v \
    (Finset.univ.image (fun i : Fin a => X.path i.succ) ∪
      Finset.univ.image (fun j : Fin b => Y.path j.succ))

private theorem mem_core [DecidableEq V] {w : V} :
    w ∈ core X Y ↔ w ≠ v ∧
      (∀ i : Fin a, X.path i.succ ≠ w) ∧ (∀ j : Fin b, Y.path j.succ ≠ w) := by
  simp [core, not_or]

private theorem arm_ne_root (i : Fin a) : X.path i.succ ≠ v := by
  intro h
  have he := X.injective (h.trans X.root.symm)
  have hv := congrArg Fin.val he
  change i.val + 1 = 0 at hv
  omega

private theorem arms_ne (hT : T.IsTree) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : X.first ha ≠ Y.first hb) (i : Fin a) (j : Fin b) :
    X.path i.succ ≠ Y.path j.succ := by
  intro h
  have hi := (PendantArm.shared_only_root X Y hT ha hb hfirst h).1
  change i.val + 1 = 0 at hi
  omega

private theorem arm_adj (hT : T.IsTree) (i j : Fin a) :
    T.Adj (X.path i.succ) (X.path j.succ) ↔ (pathGraph a).Adj i j := by
  rw [pathGraph_adj]
  constructor
  · intro h
    have hd := tree_dist_of_pathHom hT X.path X.injective i.succ j.succ
    rw [dist_eq_one_iff_adj.mpr h] at hd
    change 1 = max (i.val + 1) (j.val + 1) - min (i.val + 1) (j.val + 1) at hd
    omega
  · intro h
    apply X.path.map_rel
    rw [pathGraph_adj]
    change i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1
    omega

/-- A neighbor of a positive-index arm vertex that survives root deletion
is itself on the positive-index arm. -/
private theorem arm_neighbor (i : Fin a) {w : V} (hw : w ≠ v)
    (h : T.Adj (X.path i.succ) w) : ∃ j : Fin a, X.path j.succ = w := by
  have hpred : T.Adj (X.path i.succ) (X.path i.castSucc) :=
    X.path.map_rel (pathGraph_adj.mpr (Or.inr rfl))
  have hmem (k : Fin (a + 1)) (hk : X.path k = w) : ∃ j : Fin a, X.path j.succ = w := by
    revert hk
    refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) k
    intro hzero
    exact (hw (hzero.symm.trans X.root)).elim
  by_cases htip : i.val + 1 = a
  · have he : i.succ = Fin.last a := Fin.ext htip
    have hd : T.degree (X.path i.succ) = 1 := by rw [he]; exact X.tip_degree
    exact hmem i.castSucc ((adj_iff_of_degree_one hd hpred w).mp h).symm
  · let k : Fin (a + 1) := ⟨i.val + 2, by have := i.isLt; omega⟩
    have hnext : T.Adj (X.path i.succ) (X.path k) :=
      X.path.map_rel (pathGraph_adj.mpr (Or.inl rfl))
    have hd := X.internal_degree i.succ (by change 0 < i.val + 1; omega)
      (by have := i.isLt; change i.val + 1 < a; omega)
    have hne : X.path i.castSucc ≠ X.path k := by
      intro he
      have hv := congrArg Fin.val (X.injective he)
      change i.val = i.val + 2 at hv
      omega
    rcases adj_or_of_degree_two hd hpred hnext hne h with hp | hn
    · exact hmem i.castSucc hp.symm
    · exact hmem k hn.symm

/-- Deleting the root leaves the two full paths and the graph induced on the core. -/
noncomputable def deleteIso [DecidableEq V] (hT : T.IsTree) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : X.first ha ≠ Y.first hb) :
    ((pathGraph a ⊕g pathGraph b) ⊕g T.induce (core X Y : Set V)) ≃g
      T.induce ((Finset.univ.erase v : Finset V) : Set V) := by
  let left (i : Fin a) : ((Finset.univ.erase v : Finset V) : Set V) :=
    ⟨X.path i.succ, Finset.mem_erase.mpr ⟨arm_ne_root X i, Finset.mem_univ _⟩⟩
  let right (j : Fin b) : ((Finset.univ.erase v : Finset V) : Set V) :=
    ⟨Y.path j.succ, Finset.mem_erase.mpr ⟨arm_ne_root Y j, Finset.mem_univ _⟩⟩
  let includeCore (w : (core X Y : Set V)) : ((Finset.univ.erase v : Finset V) : Set V) :=
    ⟨w.val, Finset.mem_erase.mpr ⟨((mem_core X Y).mp w.property).1, Finset.mem_univ _⟩⟩
  let f : (Fin a ⊕ Fin b) ⊕ (core X Y : Set V) →
      ((Finset.univ.erase v : Finset V) : Set V) :=
    Sum.elim (Sum.elim left right) includeCore
  have left_inj : Function.Injective left := fun _ _ h =>
    Fin.succ_injective _ (X.injective (congrArg Subtype.val h))
  have right_inj : Function.Injective right := fun _ _ h =>
    Fin.succ_injective _ (Y.injective (congrArg Subtype.val h))
  have left_right (i : Fin a) (j : Fin b) : left i ≠ right j :=
    fun h => arms_ne X Y hT ha hb hfirst i j (congrArg Subtype.val h)
  have left_core (i : Fin a) (w : (core X Y : Set V)) : left i ≠ includeCore w :=
    fun h => ((mem_core X Y).mp w.property).2.1 i (congrArg Subtype.val h)
  have right_core (j : Fin b) (w : (core X Y : Set V)) : right j ≠ includeCore w :=
    fun h => ((mem_core X Y).mp w.property).2.2 j (congrArg Subtype.val h)
  have hf : Function.Injective f := by
    rintro ((i | j) | w) ((i' | j') | w') h
    · exact congrArg (fun k => Sum.inl (Sum.inl k)) (left_inj h)
    · exact (left_right i j' h).elim
    · exact (left_core i w' h).elim
    · exact (left_right i' j h.symm).elim
    · exact congrArg (fun k => Sum.inl (Sum.inr k)) (right_inj h)
    · exact (right_core j w' h).elim
    · exact (left_core i' w h.symm).elim
    · exact (right_core j' w h.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      change includeCore w = includeCore w' at h
      have hval := congrArg Subtype.val h
      exact hval
  have hs : Function.Surjective f := by
    classical
    intro w
    by_cases hx : ∃ i : Fin a, X.path i.succ = w.val
    · obtain ⟨i, hi⟩ := hx
      exact ⟨.inl (.inl i), Subtype.ext hi⟩
    by_cases hy : ∃ j : Fin b, Y.path j.succ = w.val
    · obtain ⟨j, hj⟩ := hy
      exact ⟨.inl (.inr j), Subtype.ext hj⟩
    have hw : w.val ∈ core X Y := (mem_core X Y).mpr
      ⟨(Finset.mem_erase.mp w.property).1, fun i hi => hx ⟨i, hi⟩,
        fun j hj => hy ⟨j, hj⟩⟩
    exact ⟨.inr ⟨w.val, hw⟩, Subtype.ext rfl⟩
  have no_left_right (i : Fin a) (j : Fin b) : ¬ T.Adj (left i).val (right j).val := by
    intro h
    obtain ⟨k, hk⟩ := arm_neighbor X i (arm_ne_root Y j) h
    exact arms_ne X Y hT ha hb hfirst k j hk
  have no_left_core (i : Fin a) (w : (core X Y : Set V)) : ¬ T.Adj (left i).val w.val := by
    intro h
    have hw := (mem_core X Y).mp w.property
    obtain ⟨k, hk⟩ := arm_neighbor X i hw.1 h
    exact hw.2.1 k hk
  have no_right_core (j : Fin b) (w : (core X Y : Set V)) : ¬ T.Adj (right j).val w.val := by
    intro h
    have hw := (mem_core X Y).mp w.property
    obtain ⟨k, hk⟩ := arm_neighbor Y j hw.1 h
    exact hw.2.2 k hk
  refine ⟨Equiv.ofBijective f ⟨hf, hs⟩, ?_⟩
  change ∀ p q, T.Adj (f p).val (f q).val ↔
    ((pathGraph a ⊕g pathGraph b) ⊕g T.induce (core X Y : Set V)).Adj p q
  rintro ((i | j) | w) ((i' | j') | w')
  · exact arm_adj X hT i i'
  · simpa only [f, Sum.elim, sum_adj_inl, sum_adj] using iff_false_intro (no_left_right i j')
  · simpa only [f, Sum.elim, includeCore, sum_adj] using iff_false_intro (no_left_core i w')
  · simpa only [f, Sum.elim, sum_adj_inl, sum_adj] using
      iff_false_intro (fun h : T.Adj (right j).val (left i').val => no_left_right i' j h.symm)
  · exact arm_adj Y hT j j'
  · simpa only [f, Sum.elim, includeCore, sum_adj] using iff_false_intro (no_right_core j w')
  · simpa only [f, Sum.elim, includeCore, sum_adj] using
      iff_false_intro (fun h : T.Adj w.val (left i').val => no_left_core i' w h.symm)
  · simpa only [f, Sum.elim, includeCore, sum_adj] using
      iff_false_intro (fun h : T.Adj w.val (right j').val => no_right_core j' w h.symm)
  · rfl

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.PendantDeletionIso

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.PendantClosedDeletionIso

open PendantDeletionIso (core deleteIso)

private def induceSumIso {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B)
    (s : Set (A ⊕ B)) :
    (G.induce (Sum.inl ⁻¹' s) ⊕g H.induce (Sum.inr ⁻¹' s)) ≃g (G ⊕g H).induce s where
  toEquiv := Equiv.subtypeSum.symm
  map_rel_iff' := by rintro (x | y) (x' | y') <;> rfl

/-- Reversing the path identifies its tail with a path on `n` vertices. -/
private noncomputable def pathTailIso (n : ℕ) :
    pathGraph n ≃g (pathGraph (n + 1)).induce {i | i.val ≠ 0} := by
  let emb : Fin n ↪ Fin (n + 1) := Fin.castLEEmb (Nat.le_succ n)
  let f (i : Fin n) : {j : Fin (n + 1) // j.val ≠ 0} :=
    ⟨(emb i).rev, by
      have hi := i.isLt
      simpa [emb, Fin.val_rev] using (show n - i.val ≠ 0 by omega)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact emb.injective (Fin.rev_injective (congrArg Subtype.val hij))
    · intro j
      have hj := j.property
      have hbound : j.val.rev.val < n := by
        simp only [Fin.val_rev]
        omega
      let i : Fin n := ⟨j.val.rev.val, hbound⟩
      have hi : emb i = j.val.rev := Fin.ext rfl
      exact ⟨i, Subtype.ext (by
        change (emb i).rev = j.val
        rw [hi, Fin.rev_rev])⟩
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro i j
  change (pathGraph (n + 1)).Adj (emb i).rev (emb j).rev ↔ (pathGraph n).Adj i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [pathGraph_adj, Fin.val_rev, emb, Fin.coe_castLEEmb, Fin.val_castLE]
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {v : V} {a b : ℕ} (X : PendantArm T v a) (Y : PendantArm T v b)

/-- The core vertices surviving deletion of the closed neighborhood of the root. -/
def closedCore : Finset V := (core X Y).filter fun w => ¬ T.Adj v w

private noncomputable def armTailIso (hT : T.IsTree) (ha : 1 ≤ a) :
    pathGraph (a - 1) ≃g
      (pathGraph a).induce {i | ¬ T.Adj v (X.path i.succ)} := by
  cases a with
  | zero => omega
  | succ n =>
    refine (pathTailIso n).trans ?_
    refine ⟨Equiv.subtypeEquivRight (fun i => ?_), fun {_ _} => Iff.rfl⟩
    change i.val ≠ 0 ↔ ¬ T.Adj v (X.path i.succ)
    rw [← dist_eq_one_iff_adj, PendantArm.dist_from_root X hT]
    change i.val ≠ 0 ↔ ¬ i.val + 1 = 1
    omega

/-- Before the move, closed-neighborhood deletion leaves the two arm tails and
the induced graph on the surviving core vertices. -/
noncomputable def closedDeleteIso (hT : T.IsTree) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : X.first ha ≠ Y.first hb) :
    ((pathGraph (a - 1) ⊕g pathGraph (b - 1)) ⊕g T.induce (closedCore X Y : Set V)) ≃g
      T.induce (closedComplement T Finset.univ v : Set V) := by
  let e := deleteIso X Y hT ha hb hfirst
  let left := pathGraph a
  let right := pathGraph b
  let C := T.induce (core X Y : Set V)
  let s : Set ((Fin a ⊕ Fin b) ⊕ (core X Y : Set V)) := {p | ¬ T.Adj v (e p).val}
  let t : Set ((Finset.univ.erase v : Finset V) : Set V) := {w | ¬ T.Adj v w.val}
  have leftIso : pathGraph (a - 1) ≃g left.induce (Sum.inl ⁻¹' (Sum.inl ⁻¹' s)) :=
    armTailIso X hT ha
  have rightIso : pathGraph (b - 1) ≃g right.induce (Sum.inr ⁻¹' (Sum.inl ⁻¹' s)) :=
    armTailIso Y hT hb
  have coreIso : T.induce (closedCore X Y : Set V) ≃g C.induce (Sum.inr ⁻¹' s) := by
    let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun w => w ∈ (core X Y : Set V)) (fun w => ¬ T.Adj v w)
    refine ⟨(Equiv.subtypeEquivRight (fun w => ?_)).trans flatten.symm, fun {_ _} => Iff.rfl⟩
    exact Finset.mem_filter
  have restrictIso : ((left ⊕g right) ⊕g C).induce s ≃g
      (T.induce ((Finset.univ.erase v : Finset V) : Set V)).induce t := by
    refine ⟨e.toEquiv.subtypeEquivOfSubtype (p := fun w => w ∈ t), ?_⟩
    intro u w
    change T.Adj (e u.val).val (e w.val).val ↔ ((left ⊕g right) ⊕g C).Adj u.val w.val
    exact e.map_adj_iff
  have flattenIso : (T.induce ((Finset.univ.erase v : Finset V) : Set V)).induce t ≃g
      T.induce (closedComplement T Finset.univ v : Set V) := by
    let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun w => w ∈ ((Finset.univ.erase v : Finset V) : Set V)) (fun w => ¬ T.Adj v w)
    refine ⟨flatten.trans (Equiv.subtypeEquivRight
      (q := fun w => w ∈ closedComplement T Finset.univ v) (fun w => ?_)),
      fun {_ _} => Iff.rfl⟩
    change (w ∈ (Finset.univ : Finset V).erase v ∧ ¬ T.Adj v w) ↔
      w ∈ closedComplement T Finset.univ v
    simp only [closedComplement, Finset.mem_filter]
  have armsIso : (pathGraph (a - 1) ⊕g pathGraph (b - 1)) ≃g
      (left ⊕g right).induce (Sum.inl ⁻¹' s) :=
    (leftIso.sumCongr rightIso).trans (induceSumIso left right (Sum.inl ⁻¹' s))
  exact (armsIso.sumCongr coreIso).trans <|
    (induceSumIso (left ⊕g right) C s).trans (restrictIso.trans flattenIso)

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.PendantClosedDeletionIso

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.SingleArmDeletion

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {v : V} {a : ℕ} (X : PendantArm T v a)

/-- The vertices outside the root and the positive-index part of the distinguished arm. -/
def core : Finset V :=
  Finset.univ.erase v \ Finset.univ.image (fun i : Fin a => X.path i.succ)

private theorem mem_core {w : V} :
    w ∈ core X ↔ w ≠ v ∧ ∀ i : Fin a, X.path i.succ ≠ w := by
  simp [core]

/-- The core vertices surviving deletion of the closed neighborhood of the root. -/
def closedCore : Finset V := (core X).filter fun w => ¬ T.Adj v w

/-- Root deletion splits off the full distinguished arm. -/
noncomputable def deleteIso (hT : T.IsTree) :
    (pathGraph a ⊕g T.induce (core X : Set V)) ≃g
      T.induce ((Finset.univ.erase v : Finset V) : Set V) := by
  let arm (i : Fin a) : ((Finset.univ.erase v : Finset V) : Set V) :=
    ⟨X.path i.succ, Finset.mem_erase.mpr ⟨PendantDeletionIso.arm_ne_root X i, Finset.mem_univ _⟩⟩
  let includeCore (w : (core X : Set V)) : ((Finset.univ.erase v : Finset V) : Set V) :=
    ⟨w.val, Finset.mem_erase.mpr ⟨((mem_core X).mp w.property).1, Finset.mem_univ _⟩⟩
  let f := Sum.elim arm includeCore
  have arm_core (i : Fin a) (w : (core X : Set V)) : arm i ≠ includeCore w :=
    fun h => ((mem_core X).mp w.property).2 i (congrArg Subtype.val h)
  have hf : Function.Injective f := by
    rintro (i | w) (j | z) h
    · exact congrArg Sum.inl (Fin.succ_injective _ (X.injective (congrArg Subtype.val h)))
    · exact (arm_core i z h).elim
    · exact (arm_core j w h.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      change includeCore w = includeCore z at h
      have hval := congrArg Subtype.val h
      exact hval
  have hs : Function.Surjective f := by
    classical
    intro w
    by_cases hx : ∃ i : Fin a, X.path i.succ = w.val
    · obtain ⟨i, hi⟩ := hx
      exact ⟨.inl i, Subtype.ext hi⟩
    · have hw := (mem_core X).mpr
        ⟨(Finset.mem_erase.mp w.property).1, fun i hi => hx ⟨i, hi⟩⟩
      exact ⟨.inr ⟨w.val, hw⟩, rfl⟩
  have no_cross (i : Fin a) (w : (core X : Set V)) : ¬ T.Adj (arm i).val w.val := by
    intro h
    have hw := (mem_core X).mp w.property
    obtain ⟨j, hj⟩ := PendantDeletionIso.arm_neighbor X i hw.1 h
    exact hw.2 j hj
  refine ⟨Equiv.ofBijective f ⟨hf, hs⟩, ?_⟩
  change ∀ p q, T.Adj (f p).val (f q).val ↔ (pathGraph a ⊕g T.induce (core X : Set V)).Adj p q
  rintro (i | w) (j | z)
  · exact PendantDeletionIso.arm_adj X hT i j
  · simpa only [f, Sum.elim, includeCore, sum_adj] using iff_false_intro (no_cross i z)
  · simpa only [f, Sum.elim, includeCore, sum_adj] using
      iff_false_intro (fun h : T.Adj w.val (arm j).val => no_cross j w h.symm)
  · rfl

/-- Closed-neighborhood deletion leaves the arm tail and the surviving core. -/
noncomputable def closedDeleteIso (hT : T.IsTree) (ha : 1 ≤ a) :
    (pathGraph (a - 1) ⊕g T.induce (closedCore X : Set V)) ≃g
      T.induce (closedComplement T Finset.univ v : Set V) := by
  let e := deleteIso X hT
  let C := T.induce (core X : Set V)
  let s : Set (Fin a ⊕ (core X : Set V)) := {p | ¬ T.Adj v (e p).val}
  let t : Set ((Finset.univ.erase v : Finset V) : Set V) := {w | ¬ T.Adj v w.val}
  have tailIso : pathGraph (a - 1) ≃g (pathGraph a).induce (Sum.inl ⁻¹' s) :=
    PendantClosedDeletionIso.armTailIso X hT ha
  have coreIso : T.induce (closedCore X : Set V) ≃g C.induce (Sum.inr ⁻¹' s) := by
    let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun w => w ∈ (core X : Set V)) (fun w => ¬ T.Adj v w)
    refine ⟨(Equiv.subtypeEquivRight (fun w => ?_)).trans flatten.symm, fun {_ _} => Iff.rfl⟩
    exact Finset.mem_filter
  have restrictIso : (pathGraph a ⊕g C).induce s ≃g
      (T.induce ((Finset.univ.erase v : Finset V) : Set V)).induce t := by
    refine ⟨e.toEquiv.subtypeEquivOfSubtype (p := fun w => w ∈ t), ?_⟩
    intro u w
    change T.Adj (e u.val).val (e w.val).val ↔ (pathGraph a ⊕g C).Adj u.val w.val
    exact e.map_adj_iff
  have flattenIso : (T.induce ((Finset.univ.erase v : Finset V) : Set V)).induce t ≃g
      T.induce (closedComplement T Finset.univ v : Set V) := by
    let flatten := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun w => w ∈ ((Finset.univ.erase v : Finset V) : Set V)) (fun w => ¬ T.Adj v w)
    refine ⟨flatten.trans (Equiv.subtypeEquivRight
      (q := fun w => w ∈ closedComplement T Finset.univ v) (fun w => ?_)),
      fun {_ _} => Iff.rfl⟩
    change (w ∈ (Finset.univ : Finset V).erase v ∧ ¬ T.Adj v w) ↔
      w ∈ closedComplement T Finset.univ v
    simp only [closedComplement, Finset.mem_filter]
  exact (tailIso.sumCongr coreIso).trans <|
    (PendantClosedDeletionIso.induceSumIso (pathGraph a) C s).trans (restrictIso.trans flattenIso)

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.SingleArmDeletion

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedPendantArms

private def predecessorIndex {n : ℕ} (_hn : 1 ≤ n) : Fin (n + 1) :=
  ⟨n - 1, by omega⟩

private def shortIndex {n : ℕ} (_hn : 1 ≤ n) (i : Fin (n - 1 + 1)) : Fin (n + 1) :=
  i.castLE (by omega)

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {v : V} {a b : ℕ} (X : PendantArm T v a) (Y : PendantArm T v b)

noncomputable scoped instance moveAdjDecidable (hb : 1 ≤ b) :
    DecidableRel (X.move Y hb).Adj := Classical.decRel _

variable (hT : T.IsTree) (hb : 1 ≤ b) (hab : b ≤ a)
  (hfirst : X.first (hb.trans hab) ≠ Y.first hb)

include hT hb hab hfirst in
private theorem long_ne_moved (i : Fin (a + 1)) : X.path i ≠ (Y.path (Fin.last b)) := by
  intro he
  have hz := (PendantArm.shared_only_root X Y hT (hb.trans hab) hb hfirst he).2
  simp only [Fin.val_last] at hz
  omega

include hT hb hab hfirst in
private theorem long_tip_ne_short (j : Fin (b + 1)) : (X.path (Fin.last a)) ≠ Y.path j := by
  intro he
  have hr := (PendantArm.shared_only_root X Y hT (hb.trans hab) hb hfirst he).1
  simp only [Fin.val_last] at hr
  omega

private theorem short_ne_moved (j : Fin (b + 1)) (hj : j.val < b) : Y.path j ≠ (Y.path (Fin.last b)) :=
  fun he => (Nat.ne_of_lt hj) (congrArg Fin.val (Y.injective he))

private theorem old_tip_adj : T.Adj (Y.path (Fin.last b)) (Y.path (predecessorIndex hb)) := by
  apply Y.path.map_rel
  exact pathGraph_adj.mpr (Or.inr (by change b - 1 + 1 = b; omega))

private theorem old_tip_adj_iff (w : V) : T.Adj (Y.path (Fin.last b)) w ↔ w = (Y.path (predecessorIndex hb)) :=
  adj_iff_of_degree_one Y.tip_degree (old_tip_adj Y hb) w

include hT hab hfirst in
/-- The move preserves adjacency between surviving vertices. -/
theorem adj_surviving {u w : V} (hu : u ≠ (Y.path (Fin.last b))) (hw : w ≠ (Y.path (Fin.last b))) :
    (X.move Y hb).Adj u w ↔ T.Adj u w := by
  rw [X.move_eq_graft Y hT hb hab hfirst]
  simp [graft, sup_adj, deleteIncidenceSet_adj, edge_adj, hu, hw]

include hT hab hfirst in
/-- The transplanted tip has the old long tip as its sole neighbor. -/
theorem adj_moved_tip (w : V) : (X.move Y hb).Adj (Y.path (Fin.last b)) w ↔ w = (X.path (Fin.last a)) := by
  rw [X.move_eq_graft Y hT hb hab hfirst]
  exact graft_adj_leaf (long_ne_moved X Y hT hb hab hfirst _) w

include hT hab hfirst in
/-- Away from the moved vertex and the two attachment points the degree is preserved. -/
theorem degree_surviving {u : V} (hu : u ≠ (Y.path (Fin.last b))) (hp : u ≠ (Y.path (predecessorIndex hb))) (hr : u ≠ (X.path (Fin.last a))) :
    (X.move Y hb).degree u = T.degree u := by
  have h : (X.move Y hb).neighborFinset u = T.neighborFinset u := by
    ext w
    simp only [mem_neighborFinset]
    by_cases hw : w = (Y.path (Fin.last b))
    · subst w
      rw [(X.move Y hb).adj_comm, T.adj_comm, adj_moved_tip X Y hT hb hab hfirst,
        old_tip_adj_iff Y hb]
      exact iff_of_false hr hp
    · exact adj_surviving X Y hT hb hab hfirst hu hw
  exact congrArg Finset.card h

include hT hab hfirst in
/-- The old attachment loses exactly the moved tip from its neighbor set. -/
theorem old_attachment_neighborFinset [DecidableEq V] :
    (X.move Y hb).neighborFinset (Y.path (predecessorIndex hb)) = (T.neighborFinset (Y.path (predecessorIndex hb))).erase (Y.path (Fin.last b)) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_erase]
  by_cases hw : w = (Y.path (Fin.last b))
  · subst w
    rw [(X.move Y hb).adj_comm, adj_moved_tip X Y hT hb hab hfirst]
    simp [(long_tip_ne_short X Y hT hb hab hfirst _).symm]
  · simp [hw, adj_surviving X Y hT hb hab hfirst
      (short_ne_moved Y (predecessorIndex hb) (by change b - 1 < b; omega)) hw]

include hT hab hfirst in
private theorem old_attachment_degree :
    (X.move Y hb).degree (Y.path (predecessorIndex hb)) = T.degree (Y.path (predecessorIndex hb)) - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, old_attachment_neighborFinset X Y hT hb hab hfirst,
    Finset.card_erase_of_mem ((T.mem_neighborFinset (Y.path (predecessorIndex hb)) (Y.path (Fin.last b))).mpr (old_tip_adj Y hb).symm)]
  rfl

include hT hab hfirst in
private theorem long_tip_degree : (X.move Y hb).degree (X.path (Fin.last a)) = 2 := by
  classical
  let predecessor : Fin (a + 1) := ⟨a - 1, by omega⟩
  have hadj : T.Adj (X.path (Fin.last a)) (X.path predecessor) :=
    X.path.map_rel (pathGraph_adj.mpr (Or.inr (by change a - 1 + 1 = a; omega)))
  have hne : X.path predecessor ≠ (Y.path (Fin.last b)) := long_ne_moved X Y hT hb hab hfirst _
  have hn : (X.move Y hb).neighborFinset (X.path (Fin.last a)) = {X.path predecessor, (Y.path (Fin.last b))} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    by_cases hw : w = (Y.path (Fin.last b))
    · subst w
      rw [(X.move Y hb).adj_comm, adj_moved_tip X Y hT hb hab hfirst]
      simp
    · rw [adj_surviving X Y hT hb hab hfirst (long_ne_moved X Y hT hb hab hfirst _) hw,
        adj_iff_of_degree_one X.tip_degree hadj]
      simp [hw]
  rw [← card_neighborFinset_eq_degree, hn]
  simp [hne]

include hT hab hfirst in
private theorem moved_tip_degree : (X.move Y hb).degree (Y.path (Fin.last b)) = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr
    ⟨(X.path (Fin.last a)), (adj_moved_tip X Y hT hb hab hfirst _).mpr rfl,
      fun w => (adj_moved_tip X Y hT hb hab hfirst w).mp⟩

private def longerVertex : Fin (a + 1 + 1) → V := Fin.lastCases (Y.path (Fin.last b)) X.path

include hT hb hab hfirst in
private theorem longerVertex_injective :
    Function.Injective (longerVertex X Y) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases (fun _ => rfl) (fun j => ?_) j
    intro he
    exact (long_ne_moved X Y hT hb hab hfirst j
      (by simpa only [longerVertex, Fin.lastCases_last, Fin.lastCases_castSucc] using he.symm)).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro he
      exact (long_ne_moved X Y hT hb hab hfirst i
        (by simpa only [longerVertex, Fin.lastCases_last, Fin.lastCases_castSucc] using he)).elim
    · intro he
      exact congrArg Fin.castSucc (X.injective
        (by simpa only [longerVertex, Fin.lastCases_castSucc] using he))

include hT hab hfirst in
private theorem longer_step (i j : Fin (a + 1 + 1)) (hij : i.val + 1 = j.val) :
    (X.move Y hb).Adj (longerVertex X Y i) (longerVertex X Y j) := by
  revert hij
  refine Fin.lastCases (fun hij => ?_) (fun i hij => ?_) i
  · have := j.isLt
    simp only [Fin.val_last] at hij
    omega
  · revert hij
    refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j
    · have hi : i = Fin.last a := Fin.ext (by simpa only [Fin.val_castSucc, Fin.val_last,
        Nat.add_right_cancel_iff] using hij)
      simp only [longerVertex, Fin.lastCases_castSucc, Fin.lastCases_last, hi]
      exact ((adj_moved_tip X Y hT hb hab hfirst _).mpr rfl).symm
    · simp only [longerVertex, Fin.lastCases_castSucc]
      exact (adj_surviving X Y hT hb hab hfirst (long_ne_moved X Y hT hb hab hfirst i)
        (long_ne_moved X Y hT hb hab hfirst j)).mpr
        (X.path.map_rel (pathGraph_adj.mpr (Or.inl hij)))

/-- Keep the old long path and append the moved tip as the final vertex. -/
def longer : PendantArm (X.move Y hb) v (a + 1) where
  path :=
    { toFun := longerVertex X Y
      map_rel' := by
        intro i j h
        rcases pathGraph_adj.mp h with hij | hji
        · exact longer_step X Y hT hb hab hfirst i j hij
        · exact (longer_step X Y hT hb hab hfirst j i hji).symm }
  injective := longerVertex_injective X Y hT hb hab hfirst
  root := by
    change longerVertex X Y (0 : Fin (a + 1)).castSucc = v
    simpa only [longerVertex, Fin.lastCases_castSucc] using X.root
  tip_degree := by
    change (X.move Y hb).degree (longerVertex X Y (Fin.last (a + 1))) = 1
    have hlast : longerVertex X Y (Fin.last (a + 1)) = Y.path (Fin.last b) := by
      simp only [longerVertex, Fin.lastCases_last]
    exact (congrArg (fun w => (X.move Y hb).degree w) hlast).trans
      (moved_tip_degree X Y hT hb hab hfirst)
  internal_degree := by
    intro i
    change 0 < i.val → i.val < a + 1 → (X.move Y hb).degree (longerVertex X Y i) = 2
    refine Fin.lastCases (fun _ hi => (Nat.lt_irrefl _ hi).elim) (fun j hpos _ => ?_) i
    have hcast : longerVertex X Y j.castSucc = X.path j := by
      simp only [longerVertex, Fin.lastCases_castSucc]
    refine (congrArg (fun w => (X.move Y hb).degree w) hcast).trans ?_
    by_cases hj : j.val = a
    · rw [show j = Fin.last a from Fin.ext hj]
      exact long_tip_degree X Y hT hb hab hfirst
    · have hp : X.path j ≠ (Y.path (predecessorIndex hb)) := by
        intro he
        have hz := (PendantArm.shared_only_root X Y hT (hb.trans hab) hb hfirst he).1
        exact (Nat.ne_of_gt hpos) hz
      have hr : X.path j ≠ (X.path (Fin.last a)) := fun he => hj (congrArg Fin.val (X.injective he))
      rw [degree_surviving X Y hT hb hab hfirst (long_ne_moved X Y hT hb hab hfirst j) hp hr]
      exact X.internal_degree j hpos (by have := j.isLt; omega)

@[simp] theorem longer_path_castSucc (i : Fin (a + 1)) :
    (longer X Y hT hb hab hfirst).path i.castSucc = X.path i := by
  change longerVertex X Y i.castSucc = X.path i
  simp only [longerVertex, Fin.lastCases_castSucc]

@[simp] theorem longer_path_last :
    (longer X Y hT hb hab hfirst).path (Fin.last (a + 1)) = Y.path (Fin.last b) := by
  change longerVertex X Y (Fin.last (a + 1)) = Y.path (Fin.last b)
  simp only [longerVertex, Fin.lastCases_last]

private theorem shortIndex_lt (i : Fin (b - 1 + 1)) : (shortIndex hb i).val < b := by
  have := i.isLt
  change i.val < b
  omega

/-- Restrict the old short path to the indices before the moved tip. -/
def shorter (hb2 : 1 < b) : PendantArm (X.move Y hb) v (b - 1) where
  path :=
    { toFun := fun i => Y.path (shortIndex hb i)
      map_rel' := by
        intro i j h
        apply (adj_surviving X Y hT hb hab hfirst
          (short_ne_moved Y _ (shortIndex_lt hb i))
          (short_ne_moved Y _ (shortIndex_lt hb j))).mpr
        apply Y.path.map_rel
        rw [pathGraph_adj] at h ⊢
        exact h }
  injective := by
    intro i j he
    have hij := Y.injective he
    exact Fin.ext (congrArg (fun k : Fin (b + 1) => k.val) hij)
  root := Y.root
  tip_degree := by
    change (X.move Y hb).degree (Y.path (predecessorIndex hb)) = 1
    rw [old_attachment_degree X Y hT hb hab hfirst,
      Y.internal_degree _ (by change 0 < b - 1; omega) (by change b - 1 < b; omega)]
  internal_degree := by
    intro i hpos hi
    change (X.move Y hb).degree (Y.path (shortIndex hb i)) = 2
    have hp : Y.path (shortIndex hb i) ≠ (Y.path (predecessorIndex hb)) :=
      fun he => (Nat.ne_of_lt hi) (congrArg Fin.val (Y.injective he))
    rw [degree_surviving X Y hT hb hab hfirst
      (short_ne_moved Y _ (shortIndex_lt hb i)) hp
      (long_tip_ne_short X Y hT hb hab hfirst _).symm]
    exact Y.internal_degree _ hpos (shortIndex_lt hb i)

@[simp] theorem shorter_path (hb2 : 1 < b) (i : Fin (b - 1 + 1)) :
    (shorter X Y hT hb hab hfirst hb2).path i = Y.path (i.castLE (by omega)) := rfl

include hT hab hfirst in
/-- The graph after the move is a tree on the original vertex carrier. -/
theorem move_isTree : (X.move Y hb).IsTree := by
  rw [X.move_eq_graft Y hT hb hab hfirst, ← X.terminalArms_right Y hT hb hab hfirst]
  exact (X.terminalArms Y hT hb hab hfirst).graft_tree hT

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedPendantArms

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedCoreInvariant

open PendantDeletionIso (core)
open PendantClosedDeletionIso (closedCore)

variable {V : Type*} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} {a b : ℕ}
  (X : PendantArm T v a) (Y : PendantArm T v b)

private theorem last_succ (hb : 1 ≤ b) :
    (⟨b - 1, by omega⟩ : Fin b).succ = Fin.last b :=
  Fin.ext (by change b - 1 + 1 = b; omega)

/-- Appending the old short tip and truncating the short arm preserve the exact core.
The short map has empty domain when the old short arm has length one. -/
theorem core_eq_of_append_truncate (hb : 1 ≤ b)
    (long : Fin (a + 1) → V) (short : Fin (b - 1) → V)
    (hlong : ∀ i : Fin a, long i.castSucc = X.path i.succ)
    (htip : long (Fin.last a) = Y.path (Fin.last b))
    (hshort : ∀ j : Fin (b - 1), short j = Y.path (j.castLE (Nat.sub_le b 1)).succ) :
    Finset.univ.erase v \ (Finset.univ.image long ∪ Finset.univ.image short) = core X Y := by
  suffices h :
      Finset.univ.image long ∪ Finset.univ.image short =
        Finset.univ.image (fun i : Fin a => X.path i.succ) ∪
          Finset.univ.image (fun j : Fin b => Y.path j.succ) by
    rw [h, core]
  ext w
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact Or.inr ⟨⟨b - 1, by omega⟩, (congrArg Y.path (last_succ hb)).trans htip.symm⟩
      · exact Or.inl ⟨i, (hlong i).symm⟩
    · exact Or.inr ⟨j.castLE (Nat.sub_le b 1), (hshort j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨i.castSucc, hlong i⟩
    · by_cases hj : j.val < b - 1
      · exact Or.inr ⟨j.castLT hj, (hshort (j.castLT hj)).trans
          (congrArg Y.path (congrArg Fin.succ (Fin.ext rfl)))⟩
      · have hjlast : j.succ = Fin.last b := by
          apply Fin.ext
          have hjlt := j.isLt
          change j.val + 1 = b
          omega
        exact Or.inl ⟨Fin.last a, htip.trans (congrArg Y.path hjlast.symm)⟩

/-- The same core equality stated using the moved pendant arms. -/
theorem core_eq (hb : 1 ≤ b)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : PendantArm G v (a + 1)) (B : PendantArm G v (b - 1))
    (hA : ∀ i : Fin a, A.path i.castSucc.succ = X.path i.succ)
    (hTip : A.path (Fin.last (a + 1)) = Y.path (Fin.last b))
    (hB : ∀ j : Fin (b - 1), B.path j.succ = Y.path (j.castLE (Nat.sub_le b 1)).succ) :
    core A B = core X Y :=
  core_eq_of_append_truncate X Y hb (fun i => A.path i.succ) (fun j => B.path j.succ)
    hA (by simpa only [Fin.succ_last] using hTip) hB

private theorem tip_not_mem_core (hb : 1 ≤ b) :
    Y.path (Fin.last b) ∉ core X Y := by
  intro h
  apply (Finset.mem_sdiff.mp h).2
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr
    ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, congrArg Y.path (last_succ hb)⟩

omit [DecidableEq V] in
private theorem root_ne_tip (hb : 1 ≤ b) : v ≠ Y.path (Fin.last b) := by
  intro h
  have he := congrArg Fin.val (Y.injective (Y.root.trans h))
  change 0 = b at he
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem graft_adj_iff {z r u w : V} (hu : u ≠ z) (hw : w ≠ z) :
    (graft T z r).Adj u w ↔ T.Adj u w :=
  Iff.of_eq (congrArg (fun G : SimpleGraph (Surviving z) => G.Adj ⟨u, hu⟩ ⟨w, hw⟩)
    (surviving_graft (T := T) (z := z) (r := r)))

/-- Root adjacency is preserved at each vertex of the pre-move core. -/
theorem graft_root_adj_iff (hb : 1 ≤ b) (r : V) {w : V} (hw : w ∈ core X Y) :
    (graft T (Y.path (Fin.last b)) r).Adj v w ↔ T.Adj v w :=
  graft_adj_iff (root_ne_tip Y hb) (fun h => tip_not_mem_core X Y hb (h ▸ hw))

/-- Any computed post-move core equal to the old core has the same root-neighbor filter. -/
theorem graft_filter_eq_closedCore (hb : 1 ≤ b) (r : V)
    [DecidableRel (graft T (Y.path (Fin.last b)) r).Adj]
    {C : Finset V} (hC : C = core X Y) :
    C.filter (fun w => ¬ (graft T (Y.path (Fin.last b)) r).Adj v w) = closedCore X Y := by
  subst C
  ext w
  simp only [closedCore, Finset.mem_filter]
  exact and_congr_right (fun hw => not_congr (graft_root_adj_iff X Y hb r hw))

/-- The computed core equality also identifies the two closed cores of the pendant arms. -/
theorem closedCore_eq (hb : 1 ≤ b) (r : V)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : PendantArm G v (a + 1)) (B : PendantArm G v (b - 1))
    (hG : G = graft T (Y.path (Fin.last b)) r)
    (hC : core A B = core X Y) :
    closedCore A B = closedCore X Y := by
  subst G
  exact graft_filter_eq_closedCore X Y hb r hC

/-- On the pre-move core carrier, the induced graphs are equal. -/
theorem graft_induce_core (hb : 1 ≤ b) (r : V) :
    (graft T (Y.path (Fin.last b)) r).induce (core X Y : Set V) =
      T.induce (core X Y : Set V) := by
  ext u w
  exact graft_adj_iff
    (fun h => tip_not_mem_core X Y hb (h ▸ u.property))
    (fun h => tip_not_mem_core X Y hb (h ▸ w.property))

/-- The induced graph on the common root-neighbor filter is also equal. -/
theorem graft_induce_closedCore (hb : 1 ≤ b) (r : V) :
    (graft T (Y.path (Fin.last b)) r).induce (closedCore X Y : Set V) =
      T.induce (closedCore X Y : Set V) := by
  ext u w
  exact graft_adj_iff
    (fun h => tip_not_mem_core X Y hb (h ▸ (Finset.mem_filter.mp u.property).1))
    (fun h => tip_not_mem_core X Y hb (h ▸ (Finset.mem_filter.mp w.property).1))

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedCoreInvariant

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion

private def induceIsoOfEq {V : Type*} {G H : SimpleGraph V} {s t : Set V}
    (hst : s = t) (hGraph : G.induce t = H.induce t) : H.induce t ≃g G.induce s := by
  subst s
  rw [hGraph]

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedDeletionIso

open scoped D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedPendantArms
open MovedPendantArms (longer shorter longer_path_castSucc longer_path_last shorter_path move_isTree)
open PendantDeletionIso (core deleteIso)
open PendantClosedDeletionIso (closedCore closedDeleteIso)

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {v : V} {a b : ℕ}
  (X : PendantArm T v a) (Y : PendantArm T v b)
  (hT : T.IsTree) (hb : 1 ≤ b) (hab : b ≤ a)
  (hfirst : X.first (hb.trans hab) ≠ Y.first hb) (hb2 : 1 < b)

local notation "Moved" => X.move Y hb
local notation "A" => longer X Y hT hb hab hfirst
local notation "B" => shorter X Y hT hb hab hfirst hb2

omit [DecidableEq V] in
private theorem moved_first_ne (ha' : 1 ≤ a + 1) (hb' : 1 ≤ b - 1) :
    (A).first ha' ≠ (B).first hb' := by
  have hA : (A).first ha' = X.first (hb.trans hab) := by
    exact longer_path_castSucc X Y hT hb hab hfirst ⟨1, by omega⟩
  have hB : (B).first hb' = Y.first hb := by
    exact shorter_path X Y hT hb hab hfirst hb2 ⟨1, by omega⟩
  rw [hA, hB]
  exact hfirst

private theorem moved_core_eq : core A B = core X Y := by
  apply MovedCoreInvariant.core_eq X Y hb A B
  · intro i
    exact longer_path_castSucc X Y hT hb hab hfirst i.succ
  · exact longer_path_last X Y hT hb hab hfirst
  · intro j
    exact shorter_path X Y hT hb hab hfirst hb2 j.succ

/-- After the move, deleting the root leaves the full moved paths and the original core. -/
noncomputable def movedDeleteIso :
    ((pathGraph (a + 1) ⊕g pathGraph (b - 1)) ⊕g T.induce (core X Y : Set V)) ≃g
      (Moved).induce ((Finset.univ.erase v : Finset V) : Set V) := by
  have ha' : 1 ≤ a + 1 := by omega
  have hb' : 1 ≤ b - 1 := by omega
  have hGraph : (Moved).induce (core X Y : Set V) = T.induce (core X Y : Set V) := by
    rw [X.move_eq_graft Y hT hb hab hfirst]
    exact MovedCoreInvariant.graft_induce_core X Y hb (X.path (Fin.last a))
  have eCore : T.induce (core X Y : Set V) ≃g (Moved).induce (core A B : Set V) :=
    D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.induceIsoOfEq (congrArg (fun s : Finset V => (s : Set V)) (moved_core_eq X Y hT hb hab hfirst hb2)) hGraph
  exact (Iso.sumCongr (Iso.refl (G := pathGraph (a + 1) ⊕g pathGraph (b - 1))) eCore).trans
    (deleteIso A B (move_isTree X Y hT hb hab hfirst) ha' hb'
      (moved_first_ne X Y hT hb hab hfirst hb2 ha' hb'))

/-- After the move, deleting the closed neighborhood leaves the moved path tails
and the original closed core. -/
noncomputable def movedClosedDeleteIso :
    ((pathGraph a ⊕g pathGraph (b - 1 - 1)) ⊕g T.induce (closedCore X Y : Set V)) ≃g
      (Moved).induce (closedComplement Moved Finset.univ v : Set V) := by
  have ha' : 1 ≤ a + 1 := by omega
  have hb' : 1 ≤ b - 1 := by omega
  have hGraft := X.move_eq_graft Y hT hb hab hfirst
  have hCore : closedCore A B = closedCore X Y :=
    MovedCoreInvariant.closedCore_eq X Y hb (X.path (Fin.last a)) A B hGraft
      (moved_core_eq X Y hT hb hab hfirst hb2)
  have hGraph : (Moved).induce (closedCore X Y : Set V) = T.induce (closedCore X Y : Set V) := by
    rw [hGraft]
    exact MovedCoreInvariant.graft_induce_closedCore X Y hb (X.path (Fin.last a))
  have eCore : T.induce (closedCore X Y : Set V) ≃g (Moved).induce (closedCore A B : Set V) :=
    D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.induceIsoOfEq (congrArg (fun s : Finset V => (s : Set V)) hCore) hGraph
  have e := (Iso.sumCongr
    (Iso.refl (G := pathGraph (a + 1 - 1) ⊕g pathGraph (b - 1 - 1))) eCore).trans
    (closedDeleteIso A B (move_isTree X Y hT hb hab hfirst) ha' hb'
      (moved_first_ne X Y hT hb hab hfirst hb2 ha' hb'))
  have hLength : a + 1 - 1 = a := by omega
  exact Eq.mp (congrArg (fun n =>
    ((pathGraph n ⊕g pathGraph (b - 1 - 1)) ⊕g T.induce (closedCore X Y : Set V)) ≃g
      (Moved).induce (closedComplement Moved Finset.univ v : Set V)) hLength) e

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedDeletionIso

namespace D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedSingletonDeletionIso

open scoped D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedPendantArms

open MovedPendantArms (longer longer_path_castSucc longer_path_last move_isTree)
open PendantDeletionIso (core)
open PendantClosedDeletionIso (closedCore)

private def sumEmptyPathIso (n : ℕ) : (pathGraph n ⊕g pathGraph 0) ≃g pathGraph n where
  toEquiv := Equiv.sumEmpty (Fin n) (Fin 0)
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {v : V} {a : ℕ}
  (X : PendantArm T v a) (Y : PendantArm T v 1)
  (hT : T.IsTree) (ha : 1 ≤ a) (hfirst : X.first ha ≠ Y.first (Nat.le_refl 1))

local notation "G" => X.move Y (Nat.le_refl 1)
local notation "A" => longer X Y hT (Nat.le_refl 1) ha hfirst

/-- The longer arm contains both old positive-index arm images. -/
theorem movedCore_eq : SingleArmDeletion.core A = core X Y := by
  let short : Fin 0 → V := Fin.elim0
  have h := MovedCoreInvariant.core_eq_of_append_truncate X Y (Nat.le_refl 1)
    (fun i => (A).path i.succ) short
    (fun i => longer_path_castSucc X Y hT (Nat.le_refl 1) ha hfirst i.succ)
    (by simpa only [Fin.succ_last] using longer_path_last X Y hT (Nat.le_refl 1) ha hfirst)
    (fun j => Fin.elim0 j)
  have hEmpty : (Finset.univ : Finset (Fin (1 - 1))) = ∅ := by
    change (Finset.univ : Finset (Fin 0)) = ∅
    exact Finset.univ_eq_empty
  rw [hEmpty, Finset.image_empty, Finset.union_empty] at h
  exact h

/-- The root has the same neighbors on the common core before and after the graft. -/
theorem movedClosedCore_eq : SingleArmDeletion.closedCore A = closedCore X Y := by
  ext w
  simp only [SingleArmDeletion.closedCore, closedCore, Finset.mem_filter,
    movedCore_eq X Y hT ha hfirst]
  rw [X.move_eq_graft Y hT (Nat.le_refl 1) ha hfirst]
  exact and_congr_right (fun hw => not_congr
    (MovedCoreInvariant.graft_root_adj_iff X Y (Nat.le_refl 1) (X.path (Fin.last a)) hw))

/-- Root deletion has the full longer path, an empty short path, and the old core. -/
noncomputable def movedDeleteIso :
    ((pathGraph (a + 1) ⊕g pathGraph 0) ⊕g T.induce (core X Y : Set V)) ≃g
      (G).induce ((Finset.univ.erase v : Finset V) : Set V) := by
  have hGraph : (G).induce (core X Y : Set V) = T.induce (core X Y : Set V) := by
    rw [X.move_eq_graft Y hT (Nat.le_refl 1) ha hfirst]
    exact MovedCoreInvariant.graft_induce_core X Y (Nat.le_refl 1) (X.path (Fin.last a))
  have eCore : T.induce (core X Y : Set V) ≃g (G).induce (SingleArmDeletion.core A : Set V) :=
    D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.induceIsoOfEq
      (congrArg (fun s : Finset V => (s : Set V)) (movedCore_eq X Y hT ha hfirst)) hGraph
  exact ((sumEmptyPathIso (a + 1)).sumCongr eCore).trans
    (SingleArmDeletion.deleteIso A (move_isTree X Y hT (Nat.le_refl 1) ha hfirst))

/-- Closed-neighborhood deletion has the longer path tail, an empty short path,
and the old closed core. -/
noncomputable def movedClosedDeleteIso :
    ((pathGraph a ⊕g pathGraph 0) ⊕g T.induce (closedCore X Y : Set V)) ≃g
      (G).induce (closedComplement G Finset.univ v : Set V) := by
  have hGraph : (G).induce (closedCore X Y : Set V) = T.induce (closedCore X Y : Set V) := by
    rw [X.move_eq_graft Y hT (Nat.le_refl 1) ha hfirst]
    exact MovedCoreInvariant.graft_induce_closedCore X Y (Nat.le_refl 1) (X.path (Fin.last a))
  have eCore : T.induce (closedCore X Y : Set V) ≃g
      (G).induce (SingleArmDeletion.closedCore A : Set V) :=
    D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.induceIsoOfEq
      (congrArg (fun s : Finset V => (s : Set V)) (movedClosedCore_eq X Y hT ha hfirst)) hGraph
  have e := SingleArmDeletion.closedDeleteIso A
    (move_isTree X Y hT (Nat.le_refl 1) ha hfirst) (Nat.succ_le_succ (Nat.zero_le a))
  have hTail : a + 1 - 1 = a := by omega
  have hIso := congrArg (fun n =>
    (pathGraph n ⊕g (G).induce (SingleArmDeletion.closedCore A : Set V)) ≃g
      (G).induce (closedComplement G Finset.univ v : Set V)) hTail
  exact ((sumEmptyPathIso a).sumCongr eCore).trans
    (Eq.mp hIso e)

end D5.S3.Combinatorics.Graph.Polynomials.PendantArmDeletion.MovedSingletonDeletionIso
