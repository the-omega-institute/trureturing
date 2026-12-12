/- GID: D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.claim; result=D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.result; claim=D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.claim
   digest: The ratio of consecutive signed rooted-tree orbit counts drops from 3 to 7/3. -/

/-
admission_basis: escape-witness
result: proof_shape: content
escape_witness: paperTreesEquivClasses identifies the classes of rooted, edge-signed trees
on Fin n with the finite recursive codes. The exact counts at 2, 3 and 4 give the strict decrease.
-/

import D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Global monotonicity of the signed rooted-tree ratios

Cho–Lee–Masuda–Park, arXiv:2106.12788v1, Sections 3 and 4, Lemma 4.3 and Question 4.5.
-/

namespace D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation

open D5.S3.Combinatorics.UnorderedTrees.ParentTree
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (EdgeSigned)

namespace EdgeSigned

variable {V : Type*}

/-- Switch an edge according to the mask at its parent. -/
private def switch [DecidableEq V] (T : EdgeSigned V) (mask : V → Bool) : EdgeSigned V where
  tree := T.tree
  sign v := if v = T.tree.root then false else T.sign v ^^ mask (T.tree.parent v)
  sign_root := by simp

/-- A rooted relabeling and a simultaneous choice of parent flips. -/
private def Orbit {W : Type*} (T : EdgeSigned V) (S : EdgeSigned W) : Prop :=
  ∃ e : Iso T.tree S.tree, ∃ mask : V → Bool,
    ∀ v, v ≠ T.tree.root → S.sign (e.equiv v) = (T.sign v ^^ mask (T.tree.parent v))

/-- The generators on labeled representatives of the paper's quotient. -/
inductive Move [DecidableEq V] : EdgeSigned V → EdgeSigned V → Prop
  | iso {T S} (e : Iso T.tree S.tree) (sign_eq : ∀ v, S.sign (e.equiv v) = T.sign v) :
      Move T S
  | flip (T : EdgeSigned V) (p : V) :
      Move T (switch T (fun v => decide (v = p)))

private def reflIso (T : Tree V) : Iso T T :=
  ⟨Equiv.refl V, rfl, fun _ => rfl⟩

private theorem nonroot {W : Type*} {T : Tree V} {S : Tree W} (e : Iso T S) {v : V} :
    e.equiv v ≠ S.root ↔ v ≠ T.root := by
  rw [← e.root_eq]
  exact not_congr e.equiv.injective.eq_iff

private theorem orbit_refl (T : EdgeSigned V) : Orbit T T :=
  ⟨reflIso T.tree, fun _ => false, fun v _ => by simp [reflIso]⟩

private theorem orbit_symm {W : Type*} {T : EdgeSigned V} {S : EdgeSigned W} (h : Orbit T S) : Orbit S T := by
  obtain ⟨e, mask, signs⟩ := h
  refine ⟨e.symm, mask ∘ e.equiv.symm, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := e.equiv.surjective w
  simp only [Iso.symm, Equiv.symm_apply_apply, Function.comp_apply]
  rw [← e.parent_eq, Equiv.symm_apply_apply, signs v ((nonroot e).mp hw)]
  simp

private theorem orbit_trans {W Z : Type*} {T : EdgeSigned V} {S : EdgeSigned W}
    {U : EdgeSigned Z} (hTS : Orbit T S) (hSU : Orbit S U) :
    Orbit T U := by
  obtain ⟨e, mask, signs⟩ := hTS
  obtain ⟨f, next, more⟩ := hSU
  refine ⟨e.trans f, fun p => mask p ^^ next (e.equiv p), ?_⟩
  intro v hv
  change U.sign (f.equiv (e.equiv v)) = _
  rw [more _ ((nonroot e).mpr hv), signs v hv, ← e.parent_eq, Bool.xor_assoc]

private theorem move_orbit [DecidableEq V] {T S : EdgeSigned V} (m : Move T S) :
    Orbit T S := by
  cases m with
  | iso e signs => exact ⟨e, fun _ => false, fun v _ => by simpa using signs v⟩
  | flip p => exact ⟨reflIso T.tree, fun v => decide (v = p),
      fun v hv => by simp [switch, reflIso, hv]⟩

private theorem switch_member [DecidableEq V] (T : EdgeSigned V) (s : Finset V) :
    Relation.ReflTransGen Move T (switch T (fun p => decide (p ∈ s))) := by
  induction s using Finset.induction_on with
  | empty =>
    have same : switch T (fun p => decide (p ∈ (∅ : Finset V))) = T := by
      cases T with
      | mk tree sign sign_root =>
        have eqSign : (fun v => if v = tree.root then false else
            sign v ^^ decide (tree.parent v ∈ (∅ : Finset V))) = sign := by
          funext v
          by_cases h : v = tree.root <;> simp_all
        unfold switch
        simp only [eqSign]
    rw [same]
  | @insert p s hp ih =>
    have next :
        switch (switch T (fun v => decide (v ∈ s))) (fun v => decide (v = p)) =
          switch T (fun v => decide (v ∈ insert p s)) := by
      unfold switch
      congr 1
      funext v
      by_cases hv : v = T.tree.root
      · simp [hv]
      · simp only [hv, ite_false]
        by_cases h : T.tree.parent v = p
        · simp [h, hp]
        · simp [h]
    rw [← next]
    exact ih.tail (Move.flip _ p)

private theorem orbit_iff_moves [Fintype V] [DecidableEq V] (T S : EdgeSigned V) :
    Orbit T S ↔ Relation.ReflTransGen Move T S := by
  constructor
  · rintro ⟨e, mask, signs⟩
    let active : Finset V := Finset.univ.filter (fun v => mask v = true)
    have active_eq (v : V) : decide (v ∈ active) = mask v := by
      simp [active]
    apply (switch_member T active).tail
    apply Move.iso (T := switch T (fun p => decide (p ∈ active))) e
    intro v
    by_cases hv : v = T.tree.root
    · subst v
      simp [switch, e.root_eq, S.sign_root]
    · simpa only [switch, hv, ite_false, active_eq] using signs v hv
  · intro h
    induction h with
    | refl => exact orbit_refl _
    | tail _ step ih => exact orbit_trans ih (move_orbit step)

/-- The equivalence generated by relabelings and single-vertex flips. -/
def orbitSetoid (n : ℕ) : Setoid (EdgeSigned (Fin n)) where
  r := Relation.ReflTransGen Move
  iseqv := ⟨fun _ => .refl,
    fun {x y} h => (orbit_iff_moves y x).mp (orbit_symm ((orbit_iff_moves x y).mpr h)),
    fun h k => h.trans k⟩

/-- Connected signed rooted trees with exactly `n` vertices modulo the generating moves. -/
abbrev PaperTrees (n : ℕ) := Quotient (orbitSetoid n)

end EdgeSigned

private theorem depth_iterate {V : Type*} (T : Tree V) (v : V) (k : ℕ) :
    depth T ((T.parent^[k]) v) = depth T v - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : (T.parent^[k]) v = T.root
    · rw [h, T.fixed_root, depth_root]
      rw [h, depth_root] at ih
      omega
    · have next := depth_parent T h
      omega

/-- The first root-reaching parent walk visits `depth + 1` distinct vertices. -/
private theorem depth_lt_card {V : Type*} [Fintype V] (T : Tree V) (v : V) :
    depth T v < Fintype.card V := by
  let walk : Fin (depth T v + 1) → V := fun i => (T.parent^[i.val]) v
  have injective : Function.Injective walk := by
    intro i j hv
    apply Fin.ext
    have sameDepth := congrArg (depth T) hv
    change depth T ((T.parent^[i.val]) v) = depth T ((T.parent^[j.val]) v) at sameDepth
    rw [depth_iterate, depth_iterate] at sameDepth
    have hi := i.isLt
    have hj := j.isLt
    omega
  have h := Fintype.card_le_of_injective walk injective
  rw [Fintype.card_fin] at h
  omega

open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (ChildIndex Classes LocalStep SignedTree SizedSignedTree Vertices
  child childSign classesEquivFinset graft orbitsEquivClasses realize signedSize sizedLocalSetoid toClass
  toClass_eq_iff_moves)

noncomputable section

@[instance_reducible] def vertexFintype : (h : ℕ) → (t : SignedTree h) → Fintype (Vertices h t)
  | 0, t => nomatch t
  | h + 1, t =>
    letI : ∀ i : ChildIndex t, Fintype (Vertices h (child t i)) :=
      fun i => vertexFintype h (child t i)
    inferInstanceAs (Fintype (Option (Σ i : ChildIndex t, Vertices h (child t i))))

private theorem sum_list_get {α : Type*} (xs : List α) (f : α → ℕ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  change ((Finset.univ : Finset (Fin xs.length)).val.map (f ∘ xs.get)).sum = _
  rw [Fin.univ_val_map, ← List.map_ofFn, List.ofFn_get]
  rfl

private theorem card_vertices (h : ℕ) (t : SignedTree h) :
    @Fintype.card _ (vertexFintype h t) = signedSize h t := by
  induction h with
  | zero => exact nomatch t
  | succ h ih =>
    let : ∀ i : ChildIndex t, Fintype (Vertices h (child t i)) :=
      fun i => vertexFintype h (child t i)
    change Fintype.card (Option (Σ i : ChildIndex t, Vertices h (child t i))) = _
    rw [Fintype.card_option, Fintype.card_sigma, Fintype.sum_sum_type]
    change (∑ i : Fin t.1.length, @Fintype.card _ (vertexFintype h (t.1.get i))) +
      (∑ i : Fin t.2.length, @Fintype.card _ (vertexFintype h (t.2.get i))) + 1 = _
    simp only [ih, sum_list_get, signedSize]
    omega

/-- Relabel the occurrences by `Fin n` for the paper's labeled representative type. -/
private noncomputable def realizeOnFin {n : ℕ} (t : SizedSignedTree n) :
    EdgeSigned (Fin n) := by
  letI := vertexFintype n t.1
  let e := Fintype.equivFinOfCardEq ((card_vertices n t.1).trans t.2)
  let T := realize n t.1
  exact
    { tree := relabel T.tree e
      sign := T.sign ∘ e.symm
      sign_root := by simp [relabel, T.sign_root] }

open D5.S1.FixedPoints.RootedTransientTreeClassification (TransientChild)
open D5.S1.FixedPoints.TransientTrees.RootedVertexReconstruction
  (Descendant descendantPartition)
variable {V : Type}

private abbrev Children (T : EdgeSigned V) (r : V) :=
  {c : V // TransientChild T.tree.parent c r}

private abbrev Bin (T : EdgeSigned V) (r : V) (b : Bool) :=
  {c : Children T r // T.sign c.1 = b}

private abbrev Branch (T : EdgeSigned V) (r : V) :=
  Descendant T.tree.parent r

private def branchRoot (T : EdgeSigned V) (r : V) : Branch T r := ⟨r, .refl⟩

private theorem path_parent {T : EdgeSigned V} {r v : V}
    (p : Relation.ReflTransGen (TransientChild T.tree.parent) v r) (hv : v ≠ r) :
    Relation.ReflTransGen (TransientChild T.tree.parent) (T.tree.parent v) r := by
  rcases p.cases_head with same | ⟨w, hw, rest⟩
  · exact (hv same).elim
  · exact hw.2.symm ▸ rest

private def branchParent (T : EdgeSigned V) (r : V) (v : Branch T r) : Branch T r := by
  classical
  exact if hv : v.1 = r then branchRoot T r else ⟨T.tree.parent v.1, path_parent v.2 hv⟩

private theorem branch_reaches (T : EdgeSigned V) {v r : V}
    (p : Relation.ReflTransGen (TransientChild T.tree.parent) v r) :
    ∃ k, ((branchParent T r)^[k]) ⟨v, p⟩ = branchRoot T r := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head a b edge path ih =>
    by_cases ha : a = r
    · exact ⟨0, Subtype.ext ha⟩
    · obtain ⟨k, hk⟩ := ih
      have hp : branchParent T r ⟨a, path.head edge⟩ = ⟨b, path⟩ := by
        simp only [branchParent, ha, dite_false]
        exact Subtype.ext edge.2
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply, hp]⟩

private def branch (T : EdgeSigned V) (r : V) : EdgeSigned (Branch T r) := by
  classical
  exact
    { tree :=
        { parent := branchParent T r
          root := branchRoot T r
          fixed_root := by simp [branchParent, branchRoot]
          reaches := fun v => branch_reaches T v.2 }
      sign := fun v => if v.1 = r then false else T.sign v.1
      sign_root := by simp [branchRoot] }

@[instance_reducible] private def binFintype [Finite V] (T : EdgeSigned V) (r : V) (b : Bool) :
    Fintype (Bin T r b) := Fintype.ofFinite _

private def binEnum [Finite V] (T : EdgeSigned V) (r : V) (b : Bool) :
    Fin (@Fintype.card _ (binFintype T r b)) ≃ Bin T r b :=
  letI := binFintype T r b
  (Fintype.equivFin _).symm

private def binChildren (T : EdgeSigned V) (r : V) :
    Bin T r true ⊕ Bin T r false ≃ Children T r := by
  classical
  refine ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight ?_)).trans
    (Equiv.sumCompl (fun c : Children T r => T.sign c.1 = true))
  intro c
  cases T.sign c.1 <;> simp

private def Fits (T : EdgeSigned V) (r : V) (h : ℕ) : Prop :=
  ∀ v : Branch T r, depth T.tree v.1 < depth T.tree r + h

private theorem fits_child {T : EdgeSigned V} {r : V} {h : ℕ}
    (bound : Fits T r (h + 1)) (c : Children T r) : Fits T c.1 h := by
  intro v
  have hv := bound ⟨v.1, v.2.tail c.2⟩
  change depth T.tree v.1 < depth T.tree r + (h + 1) at hv
  have hc := (transient_iff_child T.tree _ _).mp c.2
  have hd := depth_parent T.tree hc.1
  rw [hc.2] at hd
  omega

/-- Enumerate the actual children in each sign bin and recurse on the height bound. -/
private def encodeBranch [Finite V] (T : EdgeSigned V) :
    (h : ℕ) → (r : V) → Fits T r h → SignedTree h
  | 0, r, bound => False.elim (by simpa [branchRoot] using bound (branchRoot T r))
  | h + 1, r, bound =>
    let forest := fun b => List.ofFn (fun i =>
      let c := (binEnum T r b i).1
      encodeBranch T h c.1 (fits_child bound c))
    (forest true, forest false)

private structure SignedIso {W : Type} (T : EdgeSigned V) (S : EdgeSigned W) where
  iso : Iso T.tree S.tree
  sign_eq : ∀ v, S.sign (iso.equiv v) = T.sign v

private def SignedIso.trans {W Z : Type} {T : EdgeSigned V} {S : EdgeSigned W}
    {U : EdgeSigned Z} (e : SignedIso T S) (f : SignedIso S U) : SignedIso T U :=
  ⟨e.iso.trans f.iso, fun v => (f.sign_eq _).trans (e.sign_eq v)⟩

private def SignedIso.symm {W : Type} {T : EdgeSigned V} {S : EdgeSigned W}
    (e : SignedIso T S) : SignedIso S T :=
  ⟨e.iso.symm, fun w => by simpa [Iso.symm] using (e.sign_eq (e.iso.equiv.symm w)).symm⟩

private theorem SignedIso.orbit {W : Type} {T : EdgeSigned V} {S : EdgeSigned W}
    (e : SignedIso T S) : EdgeSigned.Orbit T S :=
  ⟨e.iso, fun _ => false, fun v _ => by simpa using e.sign_eq v⟩

private theorem branch_parent_val_of_ne (T : EdgeSigned V) {r : V} {v : Branch T r}
    (hv : v.1 ≠ r) : (branchParent T r v).1 = T.tree.parent v.1 := by
  simp [branchParent, hv]

private theorem branch_ne_parent [Finite V] (T : EdgeSigned V) {r : V}
    (c : Children T r) (v : Branch T c.1) : v.1 ≠ r := by
  intro same
  exact (D5.S1.FixedPoints.RootedTransientTreeClassification.transient_child_well_founded
    T.tree.parent).transGen.irrefl.irrefl c.1 (Relation.TransGen.head' c.2 (by simpa [same] using v.2))

private theorem graft_parent_some {I : Type} {A : I → Type} (edge : I → Bool)
    (children : ∀ i, EdgeSigned (A i)) (i : I) (v : A i) :
    (graft edge children).tree.parent (some ⟨i, v⟩) =
      (@ite _ (v = (children i).tree.root) (Classical.propDecidable _) none
        (some ⟨i, (children i).tree.parent v⟩)) := by
  rfl

private theorem graft_sign_some {I : Type} {A : I → Type} (edge : I → Bool)
    (children : ∀ i, EdgeSigned (A i)) (i : I) (v : A i) :
    (graft edge children).sign (some ⟨i, v⟩) =
      (@ite _ (v = (children i).tree.root) (Classical.propDecidable _) (edge i)
        ((children i).sign v)) := by
  rfl

private def graftBranch [Finite V] (T : EdgeSigned V) (r : V) :
    SignedIso (graft (fun c : Children T r => T.sign c.1) (fun c => branch T c.1))
      (branch T r) := by
  classical
  let e := descendantPartition T.tree.parent r
  have atRoot : e none = branchRoot T r := rfl
  have atChild (c : Children T r) (v : Branch T c.1) :
      e (some ⟨c, v⟩) = ⟨v.1, v.2.tail c.2⟩ := rfl
  refine ⟨⟨e, atRoot, ?_⟩, ?_⟩
  · intro w
    cases w with
    | none =>
      change e none = branchParent T r (e none)
      simp [atRoot, branchParent, branchRoot]
    | some w =>
      obtain ⟨c, v⟩ := w
      have hvr := branch_ne_parent T c v
      have hparent : (branchParent T r (e (some ⟨c, v⟩))).1 = T.tree.parent v.1 := by
        rw [atChild, branch_parent_val_of_ne T hvr]
      apply Subtype.ext
      rw [graft_parent_some]
      change (e _).1 = (branchParent T r (e (some ⟨c, v⟩))).1
      rw [hparent]
      by_cases hv : v = branchRoot T c.1
      · have heq : v = (branch T c.1).tree.root := hv
        rw [ite_eq_left heq, atRoot, hv]
        exact c.2.2.symm
      · have hvc : v.1 ≠ c.1 := fun same => hv (Subtype.ext same)
        have hne : v ≠ (branch T c.1).tree.root := hv
        rw [ite_eq_right hne, atChild]
        exact branch_parent_val_of_ne T hvc
  · intro w
    cases w with
    | none =>
      change (branch T r).sign (e none) = false
      rw [atRoot]
      exact (branch T r).sign_root
    | some w =>
      obtain ⟨c, v⟩ := w
      have hvr := branch_ne_parent T c v
      change (branch T r).sign (e (some ⟨c, v⟩)) = _
      rw [graft_sign_some]
      change (if (e (some ⟨c, v⟩)).1 = r then false else T.sign (e (some ⟨c, v⟩)).1) =
        @ite _ (v = branchRoot T c.1) (Classical.propDecidable _) (T.sign c.1)
          ((branch T c.1).sign v)
      rw [atChild, ite_eq_right hvr]
      by_cases hv : v = branchRoot T c.1
      · simp [hv, branchRoot]
      · have hvc : v.1 ≠ c.1 := fun same => hv (Subtype.ext same)
        simp [hv, branch, hvc]

private def graftCongr {I J : Type} {A : I → Type} {B : J → Type}
    {edgeA : I → Bool} {edgeB : J → Bool}
    {left : ∀ i, EdgeSigned (A i)} {right : ∀ j, EdgeSigned (B j)}
    (index : I ≃ J) (children : ∀ i, SignedIso (left i) (right (index i)))
    (signs : ∀ i, edgeB (index i) = edgeA i) :
    SignedIso (graft edgeA left) (graft edgeB right) := by
  classical
  let e := (Equiv.sigmaCongr index (fun i => (children i).iso.equiv)).optionCongr
  have atChild (i : I) (v : A i) :
      e (some ⟨i, v⟩) = some ⟨index i, (children i).iso.equiv v⟩ := rfl
  refine ⟨⟨e, rfl, ?_⟩, ?_⟩
  · intro w
    cases w with
    | none => rfl
    | some w =>
      obtain ⟨i, v⟩ := w
      let sub := (children i).iso
      have root_iff : sub.equiv v = (right (index i)).tree.root ↔ v = (left i).tree.root := by
        rw [← sub.root_eq, sub.equiv.injective.eq_iff]
      change e (if v = (left i).tree.root then none else some ⟨i, (left i).tree.parent v⟩) =
        (graft edgeB right).tree.parent (e (some ⟨i, v⟩))
      rw [atChild]
      rw [graft_parent_some edgeB right]
      rw [root_iff]
      split_ifs
      · rfl
      · rw [atChild, sub.parent_eq]
  · intro w
    cases w with
    | none => rfl
    | some w =>
      obtain ⟨i, v⟩ := w
      let sub := (children i).iso
      have root_iff : sub.equiv v = (right (index i)).tree.root ↔ v = (left i).tree.root := by
        rw [← sub.root_eq, sub.equiv.injective.eq_iff]
      change (graft edgeB right).sign (e (some ⟨i, v⟩)) = _
      rw [atChild]
      change (if sub.equiv v = (right (index i)).tree.root then edgeB (index i)
        else (right (index i)).sign (sub.equiv v)) =
        (if v = (left i).tree.root then edgeA i else (left i).sign v)
      rw [root_iff, signs i, (children i).sign_eq]

private def castRealize {h : ℕ} {x y : SignedTree h} (eq : x = y) :
    SignedIso (realize h x) (realize h y) := by
  let vertices := Equiv.cast (congrArg (Vertices h) eq)
  refine ⟨⟨vertices, ?_, ?_⟩, ?_⟩ <;> cases eq <;> intros <;> rfl

private def realizeEncodeBranch [Finite V] (T : EdgeSigned V) :
    (h : ℕ) → (r : V) → (bound : Fits T r h) →
      SignedIso (realize h (encodeBranch T h r bound)) (branch T r)
  | 0, r, bound => nomatch encodeBranch T 0 r bound
  | h + 1, r, bound => by
    let forest := fun b => List.ofFn (fun i =>
      let c := (binEnum T r b i).1
      encodeBranch T h c.1 (fits_child bound c))
    let e := fun b =>
      (finCongr (show (forest b).length = _ by simp [forest])).trans (binEnum T r b)
    have get_eq (b : Bool) (i : Fin (forest b).length) :
        (forest b).get i = encodeBranch T h (e b i).1.1 (fits_child bound (e b i).1) := by
      unfold forest
      rw [List.get_ofFn]
      rfl
    let index := ((e true).sumCongr (e false)).trans (binChildren T r)
    let encoded : SignedTree (h + 1) := (forest true, forest false)
    have sub (i : ChildIndex encoded) :
        SignedIso (realize h (child encoded i)) (branch T (index i).1) := by
      cases i with
      | inl i =>
        exact (castRealize (get_eq true i)).trans (realizeEncodeBranch T h _ _)
      | inr i =>
        exact (castRealize (get_eq false i)).trans (realizeEncodeBranch T h _ _)
    have signs (i : ChildIndex encoded) : T.sign (index i).1 = childSign (t := encoded) i := by
      cases i with
      | inl i => exact (e true i).2
      | inr i => exact (e false i).2
    have encoded_eq : encodeBranch T (h + 1) r bound = encoded := by
      rw [encodeBranch]
    have graftIso : SignedIso (realize (h + 1) encoded) (branch T r) :=
      (graftCongr index sub signs).trans (graftBranch T r)
    exact (castRealize encoded_eq).trans graftIso

private def rootBranch [Finite V] (T : EdgeSigned V) :
    SignedIso (branch T T.tree.root) T := by
  classical
  let e : Branch T T.tree.root ≃ V :=
    ⟨Subtype.val, fun v => ⟨v, all_descendant T.tree v⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨⟨e, rfl, ?_⟩, ?_⟩
  · intro v
    change (branchParent T T.tree.root v).1 = T.tree.parent v.1
    by_cases hv : v.1 = T.tree.root
    · simp [branchParent, branchRoot, hv, T.tree.fixed_root]
    · exact branch_parent_val_of_ne T hv
  · intro v
    change T.sign v.1 = (if v.1 = T.tree.root then false else T.sign v.1)
    by_cases hv : v.1 = T.tree.root
    · simp [hv, T.sign_root]
    · simp [hv]

private theorem fits_fin {n : ℕ} (T : EdgeSigned (Fin n)) : Fits T T.tree.root n := by
  intro v
  simpa [depth_root] using depth_lt_card T.tree v.1

private def encodeTree {n : ℕ} (T : EdgeSigned (Fin n)) : SignedTree n :=
  encodeBranch T n T.tree.root (fits_fin T)

private def realizeEncodeTree {n : ℕ} (T : EdgeSigned (Fin n)) :
    SignedIso (realize n (encodeTree T)) T :=
  (realizeEncodeBranch T n T.tree.root (fits_fin T)).trans (rootBranch T)

/-- The bounded encoding counts every original vertex once. -/
private def encodeRepresentative {n : ℕ} (T : EdgeSigned (Fin n)) : SizedSignedTree n := by
  refine ⟨encodeTree T, ?_⟩
  rw [← card_vertices]
  exact (@Fintype.card_congr _ _ (vertexFintype n (encodeTree T)) _
    (realizeEncodeTree T).iso.equiv).trans (Fintype.card_fin n)

private def realizeOnFinIso {n : ℕ} (x : SizedSignedTree n) :
    SignedIso (realize n x.1) (realizeOnFin x) := by
  unfold realizeOnFin
  exact ⟨relabelIso _ _, fun v => by simp [relabelIso]⟩

/-- Decoding the encoding of a labeled tree recovers its signed rooted isomorphism type. -/
private theorem realize_encodeRepresentative {n : ℕ} (T : EdgeSigned (Fin n)) :
    EdgeSigned.Orbit (realizeOnFin (encodeRepresentative T)) T :=
  ((realizeOnFinIso (encodeRepresentative T)).symm.trans (realizeEncodeTree T)).orbit

private theorem realize_covers (n : ℕ) (T : EdgeSigned (Fin n)) :
    ∃ x : SizedSignedTree n, EdgeSigned.Orbit (realizeOnFin x) T :=
  ⟨encodeRepresentative T, realize_encodeRepresentative T⟩

private theorem graft_orbit {I J : Type} {A : I → Type} {B : J → Type}
    {edgeA : I → Bool} {edgeB : J → Bool}
    {left : ∀ i, EdgeSigned (A i)} {right : ∀ j, EdgeSigned (B j)}
    (index : I ≃ J)
    (children : ∀ i, EdgeSigned.Orbit (left i) (right (index i)))
    (flip : Bool) (signs : ∀ i, edgeB (index i) = (edgeA i ^^ flip)) :
    EdgeSigned.Orbit (graft edgeA left) (graft edgeB right) := by
  classical
  choose iso mask preserved using children
  let e := (Equiv.sigmaCongr index (fun i => (iso i).equiv)).optionCongr
  let flips : Option (Σ i, A i) → Bool
    | none => flip
    | some ⟨i, v⟩ => mask i v
  have atChild (i : I) (v : A i) :
      e (some ⟨i, v⟩) = some ⟨index i, (iso i).equiv v⟩ := rfl
  have parentA (i : I) (v : A i) : (graft edgeA left).tree.parent (some ⟨i, v⟩) =
      (if v = (left i).tree.root then none else some ⟨i, (left i).tree.parent v⟩) := rfl
  have parentB (j : J) (w : B j) : (graft edgeB right).tree.parent (some ⟨j, w⟩) =
      (if w = (right j).tree.root then none else some ⟨j, (right j).tree.parent w⟩) := rfl
  refine ⟨⟨e, rfl, ?_⟩, flips, ?_⟩
  · intro x
    cases x with
    | none => rfl
    | some x =>
      obtain ⟨i, v⟩ := x
      change e ((graft edgeA left).tree.parent (some ⟨i, v⟩)) =
        (graft edgeB right).tree.parent (e (some ⟨i, v⟩))
      rw [parentA, atChild, parentB, ← (iso i).root_eq, (iso i).equiv.injective.eq_iff]
      split_ifs
      · rfl
      · rw [atChild, (iso i).parent_eq]
  · intro x hx
    cases x with
    | none => exact (hx rfl).elim
    | some x =>
      obtain ⟨i, v⟩ := x
      change (graft edgeB right).sign (e (some ⟨i, v⟩)) =
        ((graft edgeA left).sign (some ⟨i, v⟩) ^^ flips ((graft edgeA left).tree.parent (some ⟨i, v⟩)))
      rw [atChild, parentA]
      change (if (iso i).equiv v = (right (index i)).tree.root then edgeB (index i)
        else (right (index i)).sign ((iso i).equiv v)) =
        ((if v = (left i).tree.root then edgeA i else (left i).sign v) ^^
          flips (if v = (left i).tree.root then none else some ⟨i, (left i).tree.parent v⟩))
      rw [← (iso i).root_eq, (iso i).equiv.injective.eq_iff]
      split_ifs with hv
      · exact signs i
      · exact preserved i v hv

private def univOccurrences (I : Type) [Fintype I] [DecidableEq I] :
    I ≃ (Finset.univ : Finset I).val.ToType := by
  refine ⟨fun i => ⟨i, ⟨0, by simp⟩⟩, Sigma.fst, fun _ => rfl, ?_⟩
  rintro ⟨i, k⟩
  have hk : k.val = 0 := by
    have := k.isLt
    simp at this
    omega
  have eq : k = ⟨0, by simp⟩ := Fin.ext hk
  cases eq
  rfl

private theorem matchPositions {X Y : Type} (f : X → Y) (xs ys : List X)
    (codes : (↑(xs.map f) : Multiset Y) = ↑(ys.map f)) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, f (xs.get i) = f (ys.get (e i)) := by
  classical
  let left := (univOccurrences (Fin xs.length)).trans
    ((Finset.univ : Finset (Fin xs.length)).val.mapEquiv (f ∘ xs.get))
  let right := (univOccurrences (Fin ys.length)).trans
    ((Finset.univ : Finset (Fin ys.length)).val.mapEquiv (f ∘ ys.get))
  have eq :
      (Finset.univ : Finset (Fin xs.length)).val.map (f ∘ xs.get) =
        (Finset.univ : Finset (Fin ys.length)).val.map (f ∘ ys.get) := by
    simpa only [Fin.univ_val_map, ← List.map_ofFn, List.ofFn_get] using codes
  let e := (left.trans (Multiset.cast eq)).trans right.symm
  refine ⟨e, fun i => ?_⟩
  have h : right (e i) = Multiset.cast eq (left i) := right.apply_symm_apply _
  have hv := congrArg Sigma.fst h
  change (right (e i)).fst = (left i).fst at hv
  simp only [left, right, Equiv.trans_apply, Multiset.mapEquiv_apply,
    Function.comp_apply, univOccurrences] at hv
  exact hv.symm

private theorem realize_succ_orbit {h : ℕ} (x y : SignedTree (h + 1))
    (index : ChildIndex x ≃ ChildIndex y)
    (children : ∀ i, EdgeSigned.Orbit (realize h (child x i)) (realize h (child y (index i))))
    (flip : Bool) (signs : ∀ i, childSign (t := y) (index i) = (childSign (t := x) i ^^ flip)) :
    EdgeSigned.Orbit (realize (h + 1) x) (realize (h + 1) y) :=
  graft_orbit index children flip signs

/-- Realization respects equality of the recursively unordered pair of child multisets. -/
private theorem realize_respects_class (h : ℕ) (x y : SignedTree h)
    (same : toClass h x = toClass h y) : EdgeSigned.Orbit (realize h x) (realize h y) := by
  induction h with
  | zero => exact nomatch x
  | succ h ih =>
    change (s(↑(x.1.map (toClass h)), ↑(x.2.map (toClass h))) :
      Sym2 (Multiset (SignedTreeClasses.TreeClass h))) =
        s(↑(y.1.map (toClass h)), ↑(y.2.map (toClass h))) at same
    have bins := Sym2.eq_iff.mp same
    rcases bins with ⟨positive, negative⟩ | ⟨positive, negative⟩
    · obtain ⟨p, hp⟩ := matchPositions _ _ _ positive
      obtain ⟨q, hq⟩ := matchPositions _ _ _ negative
      refine realize_succ_orbit x y (p.sumCongr q) ?_ false ?_
      · intro i
        cases i with
        | inl a => exact ih _ _ (hp a)
        | inr a => exact ih _ _ (hq a)
      · intro i
        cases i <;> rfl
    · obtain ⟨p, hp⟩ := matchPositions _ _ _ positive
      obtain ⟨q, hq⟩ := matchPositions _ _ _ negative
      let index := (p.sumCongr q).trans (Equiv.sumComm _ _)
      refine realize_succ_orbit x y index ?_ true ?_
      · intro i
        cases i with
        | inl a => exact ih _ _ (hp a)
        | inr a => exact ih _ _ (hq a)
      · intro i
        cases i <;> rfl

section

open Relation (ReflTransGen)

variable {I J : Type} {A : I → Type} {B : J → Type}
variable {edgeA : I → Bool} {edgeB : J → Bool}
variable {left : ∀ i, EdgeSigned (A i)} {right : ∀ j, EdgeSigned (B j)}

private def vertex (i : I) (v : A i) : Option (Σ i, A i) := some ⟨i, v⟩

private def tag (w : Option (Σ i, A i)) : Option I := w.map Sigma.fst

private theorem vertex_injective (i : I) : Function.Injective (@vertex I A i) := by
  intro v w h
  simpa [vertex] using h

private theorem graft_parent (i : I) (v : A i) :
    (graft edgeA left).tree.parent (vertex i v) =
      (@ite _ (v = (left i).tree.root) (Classical.propDecidable _) none
        (vertex i ((left i).tree.parent v))) := rfl

private theorem graft_sign (i : I) (v : A i) :
    (graft edgeA left).sign (vertex i v) =
      (@ite _ (v = (left i).tree.root) (Classical.propDecidable _) (edgeA i)
        ((left i).sign v)) := rfl

private def rootChild :
    I ≃ {w // Child (graft edgeA left).tree w none} := by
  classical
  have child_iff (i : I) (v : A i) :
      Child (graft edgeA left).tree (vertex i v) none ↔ v = (left i).tree.root := by
    change (vertex i v ≠ none ∧ (graft edgeA left).tree.parent (vertex i v) = none) ↔ _
    rw [graft_parent]
    by_cases hv : v = (left i).tree.root
    · simp [hv, vertex]
    · simp [hv, vertex]
  refine Equiv.ofBijective (fun i => ⟨vertex i (left i).tree.root, (child_iff i _).mpr rfl⟩) ⟨?_, ?_⟩
  · intro i j h
    exact Option.some.inj (congrArg (tag ∘ Subtype.val) h)
  · rintro ⟨w, hw⟩
    cases w with
    | none => exact (hw.1 rfl).elim
    | some w =>
      obtain ⟨i, v⟩ := w
      have hv := (child_iff i v).mp hw
      exact ⟨i, Subtype.ext (congrArg (vertex i) hv.symm)⟩

private theorem path_graft (i : I) (v : A i) :
    ReflTransGen (Child (graft edgeA left).tree) (vertex i v) (vertex i (left i).tree.root) := by
  have path := all_descendant (left i).tree v
  apply ReflTransGen.lift (vertex i) _ _ _ path
  intro a b step
  obtain ⟨ha, hb⟩ := (transient_iff_child (left i).tree a b).mp step
  refine ⟨?_, ?_⟩
  · change some (⟨i, a⟩ : Σ i, A i) ≠ none
    exact Option.some_ne_none _
  · rw [graft_parent, ite_eq_right ha, hb]

private theorem edge_tag {i : I} {x y : Option (Σ i, A i)}
    (step : Child (graft edgeA left).tree x y) (hy : tag y = some i) :
    tag x = some i := by
  cases x with
  | none => exact (step.1 rfl).elim
  | some x =>
    obtain ⟨j, v⟩ := x
    have p := step.2
    change (graft edgeA left).tree.parent (vertex j v) = y at p
    rw [graft_parent] at p
    split at p
    · subst y
      cases hy
    · subst y
      exact hy

private theorem path_tag {i : I} {x y : Option (Σ i, A i)}
    (path : ReflTransGen (Child (graft edgeA left).tree) x y) (hy : tag y = some i) :
    tag x = some i := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact hy
  | head step _ ih => exact edge_tag step ih

private theorem tag_iff (w : Option (Σ i, A i)) (i : I) :
    tag w = some i ↔ ∃ v : A i, w = vertex i v := by
  cases w with
  | none => simp [tag, vertex]
  | some w =>
    obtain ⟨j, v⟩ := w
    constructor
    · intro h
      have eq : j = i := Option.some.inj h
      subst j
      exact ⟨v, rfl⟩
    · rintro ⟨v, h⟩
      rw [h]
      rfl

private theorem iso_tag
    (e : Iso (graft edgeA left).tree (graft edgeB right).tree)
    {i : I} {j : J} (root_image :
      e.equiv (vertex i (left i).tree.root) = vertex j (right j).tree.root)
    (v : A i) : tag (e.equiv (vertex i v)) = some j := by
  have path := path_graft (edgeA := edgeA) (left := left) i v
  have mapped := ReflTransGen.lift e.equiv (fun a b => (iso_child e a b).mp) _ _ path
  apply path_tag (edgeA := edgeB) (left := right) mapped
  rw [root_image]
  rfl

private def fiber (i : I) : A i ≃ {w : Option (Σ i, A i) // tag w = some i} :=
  Equiv.ofBijective (fun v => ⟨vertex i v, rfl⟩)
    ⟨fun _ _ h => vertex_injective i (congrArg Subtype.val h),
      fun w => by
        obtain ⟨v, hv⟩ := (tag_iff w.1 i).mp w.2
        exact ⟨v, Subtype.ext hv.symm⟩⟩

private def childIso
    (e : Iso (graft edgeA left).tree (graft edgeB right).tree)
    {i : I} {j : J} (root_image :
      e.equiv (vertex i (left i).tree.root) = vertex j (right j).tree.root) :
    Iso (left i).tree (right j).tree := by
  have inverse_image : e.symm.equiv (vertex j (right j).tree.root) =
      vertex i (left i).tree.root := e.equiv.symm_apply_eq.mpr root_image.symm
  let restricted : {w : Option (Σ i, A i) // tag w = some i} ≃
      {w : Option (Σ j, B j) // tag w = some j} :=
    e.equiv.subtypeEquiv fun w => by
      constructor
      · intro h
        obtain ⟨v, rfl⟩ := (tag_iff w i).mp h
        exact iso_tag e root_image v
      · intro h
        obtain ⟨v, hv⟩ := (tag_iff _ j).mp h
        have back := iso_tag e.symm inverse_image v
        change tag (e.equiv.symm (vertex j v)) = some i at back
        rwa [← hv, e.equiv.symm_apply_apply] at back
  let f := (fiber i).trans (restricted.trans (fiber j).symm)
  have image (v : A i) : e.equiv (vertex i v) = vertex j (f v) := by
    exact congrArg Subtype.val ((fiber j).apply_symm_apply (restricted (fiber i v))).symm
  have root_eq : f (left i).tree.root = (right j).tree.root :=
    vertex_injective j ((image _).symm.trans root_image)
  refine ⟨f, root_eq, fun v => ?_⟩
  by_cases hv : v = (left i).tree.root
  · rw [hv, (left i).tree.fixed_root, root_eq, (right j).tree.fixed_root]
  · have hw : f v ≠ (right j).tree.root := fun h => hv (f.injective (h.trans root_eq.symm))
    apply vertex_injective j
    have hp := e.parent_eq (vertex i v)
    rw [graft_parent, ite_eq_right hv, image ((left i).tree.parent v), image v,
      graft_parent, ite_eq_right hw] at hp
    exact hp

private theorem childIso_image
    (e : Iso (graft edgeA left).tree (graft edgeB right).tree)
    {i : I} {j : J} (root_image :
      e.equiv (vertex i (left i).tree.root) = vertex j (right j).tree.root) (v : A i) :
    e.equiv (vertex i v) = vertex j ((childIso e root_image).equiv v) := by
  unfold childIso
  dsimp only
  exact congrArg Subtype.val
    ((fiber j).apply_symm_apply ⟨e.equiv (vertex i v), iso_tag e root_image v⟩).symm

/-- Recover the pairing of child occurrences and the single root flip from a graft orbit. -/
private theorem graft_orbit_reflect (orbit : EdgeSigned.Orbit (graft edgeA left) (graft edgeB right)) :
    ∃ index : I ≃ J, ∃ flip : Bool,
      (∀ i, edgeB (index i) = (edgeA i ^^ flip)) ∧
      ∀ i, EdgeSigned.Orbit (left i) (right (index i)) := by
  obtain ⟨e, mask, signs⟩ := orbit
  let roots : {w // Child (graft edgeA left).tree w none} ≃
      {w // Child (graft edgeB right).tree w none} :=
    e.equiv.subtypeEquiv fun w => by
      have h := iso_child e w none
      have root_eq : e.equiv none = none := e.root_eq
      rwa [root_eq] at h
  let index := (rootChild (edgeA := edgeA) (left := left)).trans
    (roots.trans (rootChild (edgeA := edgeB) (left := right)).symm)
  have root_image (i : I) :
      e.equiv (vertex i (left i).tree.root) =
        vertex (index i) (right (index i)).tree.root := by
    exact congrArg Subtype.val
      ((rootChild (edgeA := edgeB) (left := right)).apply_symm_apply
        (roots (rootChild (edgeA := edgeA) (left := left) i))).symm
  refine ⟨index, mask none, ?_, ?_⟩
  · intro i
    have hs := signs (vertex i (left i).tree.root) (by simp [vertex, graft])
    rw [root_image, graft_sign, graft_sign, graft_parent,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl] at hs
    exact hs
  · intro i
    let f := childIso e (root_image i)
    refine ⟨f, fun v => mask (vertex i v), fun v hv => ?_⟩
    have hw : f.equiv v ≠ (right (index i)).tree.root :=
      fun h => hv (f.equiv.injective (h.trans f.root_eq.symm))
    have hs := signs (vertex i v) (by simp [vertex, graft])
    rw [childIso_image e (root_image i)] at hs
    change (graft edgeB right).sign (vertex (index i) (f.equiv v)) = _ at hs
    simp only [graft_sign, graft_parent, ite_eq_right hw, ite_eq_right hv] at hs
    exact hs
end

section

private def binTrue {h : ℕ} (x : SignedTree (h + 1)) :
    Fin x.1.length ≃ {i // childSign (t := x) i = true} :=
  Equiv.ofBijective (fun i => ⟨.inl i, rfl⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨i, hi⟩
      cases i with
      | inl i => exact ⟨i, rfl⟩
      | inr i => cases hi⟩

private def binFalse {h : ℕ} (x : SignedTree (h + 1)) :
    Fin x.2.length ≃ {i // childSign (t := x) i = false} :=
  Equiv.ofBijective (fun i => ⟨.inr i, rfl⟩)
    ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), by
      rintro ⟨i, hi⟩
      cases i with
      | inl i => cases hi
      | inr i => exact ⟨i, rfl⟩⟩

private def binEquiv {h : ℕ} {x y : SignedTree (h + 1)}
    (index : ChildIndex x ≃ ChildIndex y) (flip : Bool)
    (hs : ∀ i, childSign (t := y) (index i) = (childSign (t := x) i ^^ flip)) (b : Bool) :
    {i // childSign (t := x) i = b} ≃ {j // childSign (t := y) j = (b ^^ flip)} :=
  index.subtypeEquiv fun i => by
    rw [hs]
    cases flip <;> cases b <;> cases childSign (t := x) i <;> decide

private theorem map_eq_of_positions {X Y : Type} (f : X → Y) (xs ys : List X)
    (e : Fin xs.length ≃ Fin ys.length) (matchCode : ∀ i, f (xs.get i) = f (ys.get (e i))) :
    (↑(xs.map f) : Multiset Y) = ↑(ys.map f) := by
  have mapXs : ((Finset.univ : Finset (Fin xs.length)).val.map (f ∘ xs.get)) =
      (↑(xs.map f) : Multiset Y) := by
    simp only [Fin.univ_val_map, ← List.map_ofFn, List.ofFn_get]
  have mapYs : ((Finset.univ : Finset (Fin ys.length)).val.map (f ∘ ys.get)) =
      (↑(ys.map f) : Multiset Y) := by
    simp only [Fin.univ_val_map, ← List.map_ofFn, List.ofFn_get]
  rw [← mapXs, ← mapYs]
  have relabel := congrArg (Multiset.map (f ∘ ys.get)) (Multiset.map_univ_val_equiv e)
  rw [← relabel, Multiset.map_map]
  exact congrArg (fun g => (Finset.univ : Finset (Fin xs.length)).val.map g) (funext matchCode)

private theorem class_of_graft_matches {h : ℕ} {x y : SignedTree (h + 1)}
    (index : ChildIndex x ≃ ChildIndex y) (flip : Bool)
    (hs : ∀ i, childSign (t := y) (index i) = (childSign (t := x) i ^^ flip))
    (hm : ∀ i, toClass h (child x i) = toClass h (child y (index i))) :
    toClass (h + 1) x = toClass (h + 1) y := by
  change List (SignedTree h) × List (SignedTree h) at x y
  let xt := binTrue x
  let xf := binFalse x
  let yt := binTrue y
  let yf := binFalse y
  have tmatch (b : Bool)
      (bin : {j // childSign (t := y) j = (true ^^ flip)} ≃ Fin (if b then y.1 else y.2).length)
      (vertex_eq : ∀ j, child y j.1 = (if b then y.1 else y.2).get (bin j)) :
      (↑(x.1.map (toClass h)) : Multiset (SignedTreeClasses.TreeClass h)) =
        ↑((if b then y.1 else y.2).map (toClass h)) := by
    exact map_eq_of_positions _ _ _ (xt.trans ((binEquiv index flip hs true).trans bin))
      fun i => (hm (.inl i)).trans (congrArg (toClass h) (vertex_eq (binEquiv index flip hs true (xt i))))
  have fmatch (b : Bool)
      (bin : {j // childSign (t := y) j = (false ^^ flip)} ≃ Fin (if b then y.1 else y.2).length)
      (vertex_eq : ∀ j, child y j.1 = (if b then y.1 else y.2).get (bin j)) :
      (↑(x.2.map (toClass h)) : Multiset (SignedTreeClasses.TreeClass h)) =
        ↑((if b then y.1 else y.2).map (toClass h)) := by
    exact map_eq_of_positions _ _ _ (xf.trans ((binEquiv index flip hs false).trans bin))
      fun i => (hm (.inr i)).trans (congrArg (toClass h) (vertex_eq (binEquiv index flip hs false (xf i))))
  have yt_get (j : {j // childSign (t := y) j = true}) : child y j.1 = y.1.get (yt.symm j) :=
    congrArg (fun k => child y k.1) (yt.apply_symm_apply j).symm
  have yf_get (j : {j // childSign (t := y) j = false}) : child y j.1 = y.2.get (yf.symm j) :=
    congrArg (fun k => child y k.1) (yf.apply_symm_apply j).symm
  change Sym2.mk (α := Multiset (SignedTreeClasses.TreeClass h)) ↑(x.1.map (toClass h)) ↑(x.2.map (toClass h)) =
    Sym2.mk ↑(y.1.map (toClass h)) ↑(y.2.map (toClass h))
  cases flip
  · exact Sym2.eq_iff.mpr (.inl ⟨tmatch true yt.symm yt_get, fmatch false yf.symm yf_get⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨tmatch false yf.symm yf_get, fmatch true yt.symm yt_get⟩)

/-- An orbit of occurrence trees determines equality of their unordered recursive codes. -/
private theorem class_of_realize_orbit (h : ℕ) (x y : SignedTree h)
    (orbit : EdgeSigned.Orbit (realize h x) (realize h y)) : toClass h x = toClass h y := by
  induction h with
  | zero => exact nomatch x
  | succ h ih =>
    have orbit' : EdgeSigned.Orbit (graft (childSign (t := x)) (fun i => realize h (child x i)))
        (graft (childSign (t := y)) (fun i => realize h (child y i))) := orbit
    obtain ⟨index, flip, signs, branches⟩ := graft_orbit_reflect orbit'
    exact class_of_graft_matches index flip signs (fun i => ih _ _ (branches i))
end

/-- Relabeling occurrences preserves and reflects the paper's orbit relation. -/
private theorem realizeOnFin_orbit_iff {n : ℕ} (x y : SizedSignedTree n) :
    Relation.ReflTransGen EdgeSigned.Move (realizeOnFin x) (realizeOnFin y) ↔
      Relation.ReflTransGen (LocalStep n) x.1 y.1 := by
  rw [← EdgeSigned.orbit_iff_moves, ← toClass_eq_iff_moves]
  constructor
  · intro h
    exact class_of_realize_orbit n x.1 y.1
      (EdgeSigned.orbit_trans (realizeOnFinIso x).orbit
        (EdgeSigned.orbit_trans h (EdgeSigned.orbit_symm (realizeOnFinIso y).orbit)))
  · intro h
    exact EdgeSigned.orbit_trans (EdgeSigned.orbit_symm (realizeOnFinIso x).orbit)
      (EdgeSigned.orbit_trans (realize_respects_class n x.1 y.1 h) (realizeOnFinIso y).orbit)

/-- The paper's quotient on actual vertices is equivalent to the recursive codes. -/
def paperTreesEquivClasses (n : ℕ) : EdgeSigned.PaperTrees n ≃ Classes n := by
  let lift : Quotient (sizedLocalSetoid n) → EdgeSigned.PaperTrees n :=
    Quotient.lift (fun x => Quotient.mk _ (realizeOnFin x))
      (fun x y h => Quotient.sound ((realizeOnFin_orbit_iff x y).mpr h))
  have bij : Function.Bijective lift := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y h => ?_)
      exact Quotient.sound ((realizeOnFin_orbit_iff x y).mp (Quotient.exact h))
    · intro q
      refine Quotient.inductionOn q (fun T => ?_)
      obtain ⟨x, hx⟩ := realize_covers n T
      exact ⟨Quotient.mk _ x, Quotient.sound ((EdgeSigned.orbit_iff_moves _ _).mp hx)⟩
  exact (Equiv.ofBijective lift bij).symm.trans (orbitsEquivClasses n)

/-- The connected-tree count in Question 4.5. -/
def t (n : ℕ) : ℕ := Nat.card (EdgeSigned.PaperTrees n)

private theorem count_of_equiv_fin {n k : ℕ} (e : Classes n ≃ Fin k) : t n = k :=
  (Nat.card_congr ((paperTreesEquivClasses n).trans e)).trans (Nat.card_fin k)

private theorem t_two : t 2 = 1 :=
  count_of_equiv_fin ((classesEquivFinset 2).trans (Finset.equivFinOfCardEq (by decide)))
private theorem t_three : t 3 = 3 :=
  count_of_equiv_fin ((classesEquivFinset 3).trans (Finset.equivFinOfCardEq (by decide)))
private theorem t_four : t 4 = 7 :=
  count_of_equiv_fin ((classesEquivFinset 4).trans (Finset.equivFinOfCardEq (by decide)))

/-- Index zero gives the ratio at two vertices. -/
def ratio (i : ℕ) : ℚ := (t (i + 2) : ℚ) / (t (i + 1) : ℚ)

/-- Global weak monotonicity of the connected-tree ratios. -/
def claim : Prop := Monotone ratio

private theorem ratio_decrease : ratio 2 < ratio 1 := by
  change (t 4 : ℚ) / (t 3 : ℚ) < (t 3 : ℚ) / (t 2 : ℚ)
  rw [t_two, t_three, t_four]
  decide +kernel

theorem result : ¬ claim :=
  fun increasing => (not_le_of_gt ratio_decrease) (increasing (show 1 ≤ 2 by decide))
end

end D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation
