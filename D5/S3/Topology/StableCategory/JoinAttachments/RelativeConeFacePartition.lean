/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabeling exterior flags gives a categorical cover criterion for relative cones. -/

import D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption
import D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization

/-!
Face-poset calculation for the relative derived cone. For an augmented
simplicial face poset, the bottom element is the label of the exterior apex.
-/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition

open D5.S3.Topology.ConnectedCategoryGraft (Categorical HasCategoricalCover)
open D5.S3.Topology.DescendingClosureContiguity (exists_relative_contiguity_of_le)
open D5.S3.Topology.BarycentricGraphDistance (Face)
open D5.S3.Topology.StableCategory.MarkedNerveGraphAbsorption
  (hasCategoricalCover_of_height_two_factors)
open D5.S3.Topology.StableCategory.OrdinarySubdivisionTransfer (finiteSpaceSubdivision)
open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open Relation (EqvGen)

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {A : Type} [PartialOrder A] [OrderBot A]

/-- Old support and exterior flag, ordered by inclusion in each coordinate. -/
abbrev ConeFace (A : Type) [PartialOrder A] [OrderBot A] :=
  {p : A × Finset A //
    (p.1 ≠ ⊥ ∨ p.2.Nonempty) ∧ IsChain (· ≤ ·) (p.2 : Set A) ∧
      ∀ a ∈ p.2, p.1 ≤ a}

def old (x : ConeFace A) : A := x.val.1
def flag (x : ConeFace A) : Finset A := x.val.2

def apexFace : ConeFace A :=
  ⟨(⊥, {⊥}), Or.inr (Finset.singleton_nonempty _), by simp, by simp⟩

variable {U : Set (ConeFace A)}

/-- A label map must keep every nonempty old support of this region nonempty. -/
structure LabelRow (U : Set (ConeFace A)) where
  hom : A →o A
  live : ∀ x : U, old x.val ≠ ⊥ → hom (old x.val) ≠ ⊥

def identityRow (U : Set (ConeFace A)) : LabelRow U :=
  ⟨OrderHom.id, fun _ h => h⟩

private theorem image_chain (f : A →o A) (x : ConeFace A) :
    IsChain (· ≤ ·) ((flag x).image f : Set A) := by
  rw [Finset.coe_image]
  exact x.property.2.1.image f

private def row (base : LabelRow U) (labels : A →o A) (h : base.hom ≤ labels) :
    U →o ConeFace A where
  toFun x := by
    refine ⟨(base.hom (old x.val), (flag x.val).image labels), ?_,
      image_chain labels x.val, ?_⟩
    · rcases x.val.property.1 with ho | hf
      · exact Or.inl (base.live x ho)
      · exact Or.inr (hf.image _)
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (h (old x.val)).trans (labels.monotone (x.val.property.2.2 b hb))
  monotone' := fun _ _ hxy =>
    ⟨base.hom.monotone hxy.1, Finset.image_subset_image hxy.2⟩

private def unionRow (base : LabelRow U) (f g : A →o A)
    (hf : base.hom ≤ f) (hg : base.hom ≤ g)
    (hc : ∀ x : U, IsChain (· ≤ ·) (↑((flag x.val).image f ∪ (flag x.val).image g) : Set A)) :
    U →o ConeFace A where
  toFun x := by
    let xf := row base f hf x
    let xg := row base g hg x
    refine ⟨(old xf, flag xf ∪ flag xg), ?_, hc x, ?_⟩
    · rcases xf.property.1 with ho | hflag
      · exact Or.inl ho
      · exact Or.inr (hflag.mono Finset.subset_union_left)
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact xf.property.2.2 a ha
      · exact xg.property.2.2 a ha
  monotone' := fun _ _ hxy =>
    ⟨base.hom.monotone hxy.1,
      Finset.union_subset_union (Finset.image_subset_image hxy.2)
        (Finset.image_subset_image hxy.2)⟩

def diagonal (f : LabelRow U) : U →o ConeFace A := row f f.hom le_rfl

theorem diagonal_identity (U : Set (ConeFace A)) :
    diagonal (identityRow U) = (OrderEmbedding.subtype U).toOrderHom := by
  apply OrderHom.ext
  funext x
  apply Subtype.ext
  change (old x.val, (flag x.val).image id) = x.val.val
  rw [Finset.image_id]
  rfl

variable (rank : A → ℕ) (strictRank : StrictMono rank)
variable (bound : ℕ) (rankBound : ∀ a, rank a ≤ bound)

include strictRank rankBound in
theorem relabel (base : LabelRow U) (f g : A →o A)
    (hbg : base.hom ≤ g) (hgf : g ≤ f) :
    EqvGen (· ≤ ·) (row base f (hbg.trans hgf)) (row base g hbg) := by
  obtain ⟨F, h0, hlast, _, habove, hchain⟩ :=
    exists_relative_contiguity_of_le rank strictRank f g hgf bound rankBound
  let R (k : ℕ) := row base (F k) (fun a => (hbg a).trans (habove k a))
  have step (k : ℕ) : EqvGen (· ≤ ·) (R k) (R (k + 1)) := by
    let M := unionRow base (F k) (F (k + 1))
      (fun a => (hbg a).trans (habove k a)) (fun a => (hbg a).trans (habove (k + 1) a))
      (fun x => by
        rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
        exact hchain k _ x.val.property.2.1)
    have front : R k ≤ M := fun _ => ⟨le_rfl, Finset.subset_union_left⟩
    have back : R (k + 1) ≤ M := fun _ => ⟨le_rfl, Finset.subset_union_right⟩
    exact .trans _ _ _ (.rel _ _ front) (.symm _ _ (.rel _ _ back))
  have path (k : ℕ) : EqvGen (· ≤ ·) (R 0) (R k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact .trans _ _ _ ih (step k)
  have first : R 0 = row base f (hbg.trans hgf) := by
    unfold R
    congr 1
  have last : R (bound + 1) = row base g hbg := by
    unfold R
    congr 1
  simpa only [first, last] using path (bound + 1)

include strictRank rankBound in
theorem diagonal_fence {f g : LabelRow U}
    (h : EqvGen (fun f g : LabelRow U => f.hom ≤ g.hom) f g) :
    EqvGen (· ≤ ·) (diagonal f) (diagonal g) := by
  induction h with
  | rel f g hfg =>
    let mid := row f g.hom hfg
    have up : EqvGen (· ≤ ·) (diagonal f) mid :=
      .symm _ _ (relabel rank strictRank bound rankBound f g.hom f.hom le_rfl hfg)
    exact .trans _ _ _ up (.rel _ _ (fun x => ⟨hfg (old x.val), le_rfl⟩))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

/-- A label map with an antichain of nonbottom values lets the old part
move to the exterior and then to the apex. -/
theorem diagonal_to_apex (f : LabelRow U)
    (small : ∀ a b, f.hom a ≠ ⊥ → f.hom a ≤ f.hom b → f.hom a = f.hom b) :
    EqvGen (· ≤ ·) (diagonal f) (OrderHom.const U (apexFace : ConeFace A)) := by
  let d := diagonal f
  let add : U →o ConeFace A := {
    toFun x := by
      let y := d x
      by_cases h : old y = ⊥
      · exact y
      · have same : ∀ a ∈ flag y, a = old y := by
          intro a ha
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact (small (old x.val) b h (f.hom.monotone (x.val.property.2.2 b hb))).symm
        refine ⟨(old y, insert (old y) (flag y)), Or.inl h, ?_, ?_⟩
        · intro a ha b hb _
          have eqv : ∀ a ∈ insert (old y) (flag y), a = old y := by
            intro a ha
            rcases Finset.mem_insert.mp ha with he | hm
            · exact he
            · exact same a hm
          exact Or.inl (le_of_eq ((eqv a ha).trans (eqv b hb).symm))
        · intro a ha
          rcases Finset.mem_insert.mp ha with he | hm
          · exact he.ge
          · exact y.property.2.2 a hm
    monotone' := by
      intro x y hxy
      have hd := d.monotone hxy
      change (if _ : old (d x) = ⊥ then d x else _) ≤
        (if _ : old (d y) = ⊥ then d y else _)
      by_cases hx : old (d x) = ⊥
      · by_cases hy : old (d y) = ⊥
        · simpa only [dite_eq_left hx, dite_eq_left hy] using hd
        · simp only [dite_eq_left hx, dite_eq_right hy]
          exact ⟨hd.1, hd.2.trans (Finset.subset_insert _ _)⟩
      · have he : old (d x) = old (d y) := small (old x.val) (old y.val) hx hd.1
        have hy : old (d y) ≠ ⊥ := he ▸ hx
        simp only [dite_eq_right hx, dite_eq_right hy]
        refine ⟨hd.1, ?_⟩
        change insert (old (d x)) (flag (d x)) ⊆ insert (old (d y)) (flag (d y))
        rw [he]
        exact Finset.insert_subset_insert _ hd.2 }
  have flagNonempty (x : U) : (flag (add x)).Nonempty := by
    change (flag (if _ : old (d x) = ⊥ then d x else _)).Nonempty
    by_cases h : old (d x) = ⊥
    · have hn : (flag (d x)).Nonempty := (d x).property.1.resolve_left (fun he => he h)
      simpa only [dite_eq_left h] using hn
    · simp only [dite_eq_right h, flag]
      exact Finset.insert_nonempty _ _
  let ext : U →o ConeFace A := {
    toFun x := ⟨(⊥, flag (add x)), Or.inr (flagNonempty x),
      (add x).property.2.1, fun _ _ => bot_le⟩
    monotone' := fun _ _ h => ⟨le_rfl, (add.monotone h).2⟩ }
  let cap : U →o ConeFace A := {
    toFun x := by
      refine ⟨(⊥, insert ⊥ (flag (ext x))), Or.inr (Finset.insert_nonempty _ _),
        ?_, fun _ _ => bot_le⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl bot_le
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inr bot_le
      exact (ext x).property.2.1 ha hb hab
    monotone' := fun _ _ h => ⟨le_rfl, Finset.insert_subset_insert _ (ext.monotone h).2⟩ }
  have hda : d ≤ add := by
    intro x
    change d x ≤ (if _ : old (d x) = ⊥ then d x else _)
    by_cases h : old (d x) = ⊥
    · simp only [dite_eq_left h, le_refl]
    · simp only [dite_eq_right h]
      exact ⟨le_rfl, Finset.subset_insert _ _⟩
  have hea : ext ≤ add := fun _ => ⟨bot_le, le_rfl⟩
  have hec : ext ≤ cap := fun _ => ⟨le_rfl, Finset.subset_insert _ _⟩
  have hac : OrderHom.const U (apexFace : ConeFace A) ≤ cap :=
    fun _ => ⟨le_rfl, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
  exact .trans _ _ _ (.rel _ _ hda) (.trans _ _ _ (.symm _ _ (.rel _ _ hea))
    (.trans _ _ _ (.rel _ _ hec) (.symm _ _ (.rel _ _ hac))))

include strictRank rankBound in
theorem categorical_of_label_fence (endpoint : LabelRow U)
    (h : EqvGen (fun f g : LabelRow U => f.hom ≤ g.hom) (identityRow U) endpoint)
    (small : ∀ a b, endpoint.hom a ≠ ⊥ → endpoint.hom a ≤ endpoint.hom b →
      endpoint.hom a = endpoint.hom b) : Categorical U := by
  refine ⟨apexFace, ?_⟩
  rw [← diagonal_identity U]
  exact .trans _ _ _ (diagonal_fence rank strictRank bound rankBound h)
    (diagonal_to_apex endpoint small)

/-- Old supports of rank one or two give the graph parameter. -/
abbrev LowSupport (rank : A → ℕ) := {a : A // 0 < rank a ∧ rank a ≤ 2}

omit [OrderBot A] in
theorem low_height (rank : A → ℕ) (strictRank : StrictMono rank)
    {a b c : LowSupport rank} (hab : a < b) (hbc : b < c) : False := by
  have h₁ : rank a.val < rank b.val := strictRank hab
  have h₂ : rank b.val < rank c.val := strictRank hbc
  have ha := a.property.1
  have hc := c.property.2
  have hb : 2 ≤ rank b.val :=
    (Nat.succ_le_succ ha).trans (Nat.succ_le_of_lt h₁)
  have hthree : 3 ≤ rank c.val := (Nat.succ_le_succ hb).trans (Nat.succ_le_of_lt h₂)
  exact Nat.not_succ_le_self 2 (hthree.trans hc)

private def oldOnly (rank : A → ℕ) (bottomRank : rank ⊥ = 0) :
    LowSupport rank →o ConeFace A where
  toFun a := ⟨(a.val, ∅), Or.inl (by
    intro ha
    change a.val = ⊥ at ha
    have hp := a.property.1
    rw [ha, bottomRank] at hp
    exact (Nat.lt_irrefl 0) hp), by simp, by simp⟩
  monotone' := fun _ _ h => ⟨h, le_rfl⟩

/-- The upper certificate and the old-rank graph factor yield two categorical
lower sets in one common ordinary subdivision of the actual face poset. -/
theorem cover_of_upper_categorical {V : Type} [Finite V] [Finite A]
    (K : PreAbstractSimplicialComplex V) [ContractibleSpace (Space K)]
    (e : Face K ≃o ConeFace A) (rank : A → ℕ) (strictRank : StrictMono rank)
    (bottomRank : rank ⊥ = 0)
    (upper : Categorical {x : ConeFace A | ¬ (0 < rank (old x) ∧ rank (old x) ≤ 2)}) :
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision (Face K) (depth + 2)).1
      (finiteSpaceSubdivision (Face K) (depth + 2)).2 2 := by
  classical
  let colour : Face K → Bool := fun x =>
    decide (0 < rank (old (e x)) ∧ rank (old (e x)) ≤ 2)
  let Q := LowSupport rank
  let U : Set (ConeFace A) := {x | ¬ (0 < rank (old x) ∧ rank (old x) ≤ 2)}
  let lowPre : {x : Face K // colour x = true} →o Q :=
    ⟨fun x => ⟨old (e x.val), of_decide_eq_true x.property⟩,
      fun _ _ h => (e.monotone h).1⟩
  let back : ConeFace A →o Face K := ⟨e.symm, e.symm.monotone⟩
  let lowPost : Q →o Face K := back.comp (oldOnly rank bottomRank)
  let highIn : {x : Face K // (!colour x) = true} →o U :=
    ⟨fun x => ⟨e x.val, by
      change ¬ (0 < rank (old (e x.val)) ∧ rank (old (e x.val)) ≤ 2)
      intro hx
      have hc : colour x.val = true := decide_eq_true hx
      simpa only [hc, Bool.not_true, Bool.false_eq_true] using x.property⟩,
      fun _ _ h => e.monotone h⟩
  obtain ⟨point, contract⟩ := upper
  let highPre : {x : Face K // (!colour x) = true} →o Fin 1 := OrderHom.const _ 0
  let highPost : Fin 1 →o Face K := OrderHom.const _ (e.symm point)
  have lowFence : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | colour x = true}).toOrderHom
      (lowPost.comp lowPre) := by
    apply EqvGen.symm
    apply EqvGen.rel
    intro x
    apply e.le_iff_le.mp
    change e (e.symm (oldOnly rank bottomRank (lowPre x))) ≤ e x.val
    rw [e.apply_symm_apply]
    exact ⟨le_rfl, Finset.empty_subset _⟩
  have highFence : EqvGen (· ≤ ·)
      (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom
      (highPost.comp highPre) := by
    let transfer := fun f : U →o ConeFace A => back.comp (f.comp highIn)
    have transferFence {f g : U →o ConeFace A} (h : EqvGen (· ≤ ·) f g) :
        EqvGen (· ≤ ·) (transfer f) (transfer g) := by
      induction h with
      | rel f g hfg => exact .rel _ _ (fun x => e.symm.monotone (hfg (highIn x)))
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
    have first : transfer (OrderEmbedding.subtype U).toOrderHom =
        (OrderEmbedding.subtype {x : Face K | (!colour x) = true}).toOrderHom := by
      apply OrderHom.ext
      funext x
      exact e.symm_apply_apply x.val
    have last : transfer (OrderHom.const U point) = highPost.comp highPre := rfl
    have path := transferFence (show EqvGen (· ≤ ·) (OrderEmbedding.subtype U).toOrderHom
      (OrderHom.const U point) from contract)
    rwa [first, last] at path
  exact hasCategoricalCover_of_height_two_factors K colour lowPre lowPost highPre highPost
    lowFence highFence (fun _ _ _ h₁ h₂ => low_height rank strictRank h₁ h₂) (by
      intro a b _ hab _
      exact (ne_of_lt hab) (Subsingleton.elim a b))

end

noncomputable section Simplicial

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (AugmentedFace Fresh cone)
open RelativeDerivedContiguity (OutsideFace mixedSimplex relativeDerived)

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

abbrev AugFace (J : PreAbstractSimplicialComplex V) := {s // AugmentedFace J s}

local instance augFaceBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

omit [Fintype V] in
private theorem augFace_ne_bot_iff (s : AugFace J) : s ≠ ⊥ ↔ s.val.Nonempty := by
  constructor
  · intro h
    by_contra! he
    exact h (Subtype.ext he)
  · intro h he
    exact h.ne_empty (congrArg Subtype.val he)

private theorem outside_has_apex (s : OutsideFace (cone o J) J) : o ∈ s.val := by
  obtain ⟨hne, haug⟩ := s.property.1
  by_contra ho
  rw [Finset.erase_eq_of_notMem ho] at haug
  rcases haug with he | hj
  · exact hne.ne_empty he
  · exact s.property.2 hj

omit [Fintype V] in
private theorem apex_not_mem_aug (fresh : Fresh o J) (s : AugFace J) : o ∉ s.val := by
  rcases s.property with he | hs
  · simp [he]
  · exact fresh _ hs

/-- Deleting the apex identifies every exterior cone label with an augmented base face. -/
def exteriorIso (fresh : Fresh o J) : OutsideFace (cone o J) J ≃o AugFace J where
  toFun s := ⟨s.val.erase o, s.property.1.2⟩
  invFun s := ⟨insert o s.val, ⟨Finset.insert_nonempty _ _, by
      simpa only [Finset.erase_insert (apex_not_mem_aug fresh s)] using s.property⟩,
    fun hs => fresh _ hs (Finset.mem_insert_self _ _)⟩
  left_inv s := Subtype.ext (Finset.insert_erase (outside_has_apex s))
  right_inv s := Subtype.ext (Finset.erase_insert (apex_not_mem_aug fresh s))
  map_rel_iff' {s t} := by
    change s.val.erase o ⊆ t.val.erase o ↔ s.val ⊆ t.val
    constructor
    · intro h
      have hinsert := Finset.insert_subset_insert o h
      rwa [Finset.insert_erase (outside_has_apex s), Finset.insert_erase (outside_has_apex t)] at hinsert
    · exact Finset.erase_subset_erase o

/-- The mixed simplices of the relative derived cone realize the pair model. -/
def coneFaceIso (fresh : Fresh o J) :
    Face (relativeDerived (cone o J) J) ≃o ConeFace (AugFace J) := by
  let e := exteriorIso fresh
  let forward (x : Face (relativeDerived (cone o J) J)) : ConeFace (AugFace J) := by
    have hx := x.property
    let s : AugFace J := ⟨x.val.toLeft, by
      by_cases h : x.val.toLeft = ∅
      · exact Or.inl h
      · exact Or.inr (hx.2.1 (Finset.nonempty_iff_ne_empty.mpr h))⟩
    refine ⟨(s, x.val.toRight.map e.toEquiv.toEmbedding), ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hx.1
      cases v with
      | inl v => exact Or.inl ((augFace_ne_bot_iff s).mpr ⟨v, Finset.mem_toLeft.mpr hv⟩)
      | inr v => exact Or.inr (Finset.Nonempty.map (s := x.val.toRight) ⟨v, Finset.mem_toRight.mpr hv⟩)
    · intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      rcases hx.2.2.1 ha' hb' (fun h => hab (congrArg e h)) with h | h
      · exact Or.inl (e.monotone h)
      · exact Or.inr (e.monotone h)
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      change x.val.toLeft ⊆ a'.val.erase o
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun h => apex_not_mem_aug fresh s (h ▸ hv),
        hx.2.2.2 a' ha' hv⟩
  let backward (x : ConeFace (AugFace J)) : Face (relativeDerived (cone o J) J) := by
    let t := (old x).val
    let c := (flag x).map e.symm.toEquiv.toEmbedding
    have ht : t.Nonempty → t ∈ J := fun h => (old x).property.resolve_left h.ne_empty
    have hc : IsChain (· ≤ ·) (c : Set (OutsideFace (cone o J) J)) := by
      intro a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      rcases x.property.2.1 ha' hb' (fun h => hab (congrArg e.symm h)) with h | h
      · exact Or.inl (e.symm.monotone h)
      · exact Or.inr (e.symm.monotone h)
    refine ⟨t.disjSum c, ?_⟩
    change (t.disjSum c).Nonempty ∧ mixedSimplex J Subtype.val
      (t.disjSum c).toLeft ((t.disjSum c).toRight : Set (OutsideFace (cone o J) J))
    rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
    refine ⟨?_, ht, hc, ?_⟩
    · rcases x.property.1 with h | h
      · obtain ⟨v, hv⟩ := (augFace_ne_bot_iff (old x)).mp h
        exact ⟨Sum.inl v, Finset.inl_mem_disjSum.mpr hv⟩
      · have hflag : c.Nonempty := Finset.Nonempty.map (show (flag x).Nonempty from h)
        obtain ⟨v, hv⟩ := hflag
        exact ⟨Sum.inr v, Finset.inr_mem_disjSum.mpr hv⟩
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      change t ⊆ insert o a'.val
      have hta : t ⊆ a'.val := x.property.2.2 _ ha'
      exact hta.trans (Finset.subset_insert _ _)
  have hforward : Monotone forward := by
    intro a b h
    exact ⟨Finset.toLeft_subset_toLeft h,
      Finset.map_subset_map.mpr (Finset.toRight_subset_toRight h)⟩
  have hbackward : Monotone backward := by
    intro a b h
    apply Finset.disjSum_subset.mpr
    rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
    exact ⟨h.1, Finset.map_subset_map.mpr h.2⟩
  have leftInverse (x) : backward (forward x) = x := by
    apply Subtype.ext
    change x.val.toLeft.disjSum ((x.val.toRight.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding) = x.val
    calc
      _ = x.val.toLeft.disjSum x.val.toRight := by
        congr 1
        ext v
        simp [e.symm_apply_apply]
      _ = x.val := Finset.toLeft_disjSum_toRight
  have rightInverse (x) : forward (backward x) = x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Finset.toLeft_disjSum
    · change (((old x).val.disjSum ((flag x).map e.symm.toEquiv.toEmbedding)).toRight).map e.toEquiv.toEmbedding = flag x
      rw [Finset.toRight_disjSum]
      ext v
      simp [e.apply_symm_apply]
  refine ⟨⟨forward, backward, leftInverse, rightInverse⟩, ?_⟩
  intro a b
  change forward a ≤ forward b ↔ a ≤ b
  exact ⟨fun h => by simpa only [leftInverse] using hbackward h, fun h => hforward h⟩

/-- Base faces of rank at least three. In dimension three these are the
vertices of the triangle-tetrahedron incidence graph. -/
abbrev UpperBase (J : PreAbstractSimplicialComplex V) :=
  {s : AugFace J // 3 ≤ s.val.card}

omit [Fintype V] in
private theorem upperBase_mem (s : UpperBase J) : s.val.val ∈ J := by
  refine s.val.property.resolve_left ?_
  intro he
  have h := s.property
  rw [he, Finset.card_empty] at h
  exact Nat.not_succ_le_zero 2 h

/-- The inclusion that forgets the lower bound on rank. -/
def upperBaseInclusion (J : PreAbstractSimplicialComplex V) : UpperBase J →o Face J :=
  ⟨fun s => ⟨s.val.val, upperBase_mem s⟩, fun _ _ h => h⟩

private def augmentFace (J : PreAbstractSimplicialComplex V) : Face J →o AugFace J :=
  ⟨fun s => ⟨s.val, Or.inr s.property⟩, fun _ _ h => h⟩

private def augRank (J : PreAbstractSimplicialComplex V) (s : AugFace J) : ℕ := s.val.card

omit [Fintype V] in
private theorem augRank_strict (J : PreAbstractSimplicialComplex V) :
    StrictMono (augRank J) :=
  fun _ _ h => Finset.card_lt_card h

private theorem transportContractibility {X : Type} (K : PreAbstractSimplicialComplex X)
    (d e : DecidableEq X) (h : ContractibleSpace (@Space X d K)) :
    ContractibleSpace (@Space X e K) := by
  cases Subsingleton.elim d e
  exact h

/-- An order fence of the upper base incidence into singleton faces gives a
stable categorical two-cover of the relative derived cone. -/
theorem two_cover_of_upper_base_fence (fresh : Fresh o J)
    (f : UpperBase J →o Face J)
    (hf : EqvGen (· ≤ ·) (upperBaseInclusion J) f)
    (single : ∀ s, (f s).val.card = 1) :
    let P := Face (relativeDerived (cone o J) J)
    ∃ depth : ℕ, @HasCategoricalCover (finiteSpaceSubdivision P (depth + 2)).1
      (finiteSpaceSubdivision P (depth + 2)).2 2 := by
  let rank := augRank J
  let U : Set (ConeFace (AugFace J)) := {x | ¬ (0 < rank (old x) ∧ rank (old x) ≤ 2)}
  let extend (h : UpperBase J →o Face J) : AugFace J →o AugFace J :=
    ⟨fun s => if hs : 3 ≤ s.val.card then augmentFace J (h ⟨s, hs⟩) else ⊥, by
      intro a b hab
      by_cases ha : 3 ≤ a.val.card
      · have hb := ha.trans (Finset.card_le_card hab)
        simp only [dite_eq_left ha, dite_eq_left hb]
        exact (augmentFace J).monotone (h.monotone (show (⟨a, ha⟩ : UpperBase J) ≤ ⟨b, hb⟩ from hab))
      · simp only [dite_eq_right ha, bot_le]⟩
  let liftRow (h : UpperBase J →o Face J) : LabelRow U :=
    ⟨extend h, by
      intro x hx
      have hp : 0 < rank (old x.val) :=
        Finset.card_pos.mpr ((augFace_ne_bot_iff _).mp hx)
      have hc : 3 ≤ (old x.val).val.card :=
        Nat.succ_le_of_lt (lt_of_not_ge (fun hh => x.property ⟨hp, hh⟩))
      change (if hs : 3 ≤ (old x.val).val.card then
        augmentFace J (h ⟨old x.val, hs⟩) else ⊥) ≠ ⊥
      rw [dite_eq_left hc]
      exact (augFace_ne_bot_iff _).mpr (J.isRelLowerSet_faces (h ⟨old x.val, hc⟩).property).1⟩
  have extend_apply (h : UpperBase J →o Face J) (s : AugFace J) :
      (extend h) s = if hs : 3 ≤ s.val.card then augmentFace J (h ⟨s, hs⟩) else ⊥ := rfl
  have liftMono {a b : UpperBase J →o Face J} (h : a ≤ b) :
      (liftRow a).hom ≤ (liftRow b).hom := by
    intro x
    change (extend a) x ≤ (extend b) x
    rw [extend_apply, extend_apply]
    by_cases hx : 3 ≤ x.val.card
    · rw [dite_eq_left hx, dite_eq_left hx]
      exact (augmentFace J).monotone (h _)
    · rw [dite_eq_right hx, dite_eq_right hx]
  have start : (liftRow (upperBaseInclusion J)).hom ≤ (identityRow U).hom := by
    intro x
    change (extend (upperBaseInclusion J)) x ≤ x
    rw [extend_apply]
    by_cases hx : 3 ≤ x.val.card
    · rw [dite_eq_left hx]
      exact le_rfl
    · rw [dite_eq_right hx]
      exact bot_le
  have mapFence {a b : UpperBase J →o Face J} (h : EqvGen (· ≤ ·) a b) :
      EqvGen (fun a b : LabelRow U => a.hom ≤ b.hom) (liftRow a) (liftRow b) := by
    induction h with
    | rel a b h => exact .rel _ _ (liftMono h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second
  have small (a b : AugFace J) (ha : (liftRow f).hom a ≠ ⊥)
      (hab : (liftRow f).hom a ≤ (liftRow f).hom b) : (liftRow f).hom a = (liftRow f).hom b := by
    change (extend f) a ≠ ⊥ at ha
    change (extend f) a ≤ (extend f) b at hab
    change (extend f) a = (extend f) b
    by_cases hia : 3 ≤ a.val.card
    · by_cases hib : 3 ≤ b.val.card
      · rw [extend_apply, dite_eq_left hia, extend_apply, dite_eq_left hib] at hab ⊢
        apply Subtype.ext
        change (f ⟨a, hia⟩).val = (f ⟨b, hib⟩).val
        exact Finset.eq_of_subset_of_card_le hab (by rw [single, single])
      · have he : (extend f) b = ⊥ := by rw [extend_apply, dite_eq_right hib]
        exact (ha (le_bot_iff.mp (he ▸ hab))).elim
    · exact (ha (by rw [extend_apply, dite_eq_right hia])).elim
  have upper : Categorical U :=
    categorical_of_label_fence rank (augRank_strict J) (Fintype.card V)
      (fun s => Finset.card_le_univ s.val) (liftRow f)
      (.trans _ _ _ (.symm _ _ (.rel _ _ start)) (mapFence hf)) small
  let : ContractibleSpace (Space (relativeDerived (cone o J) J)) :=
    transportContractibility _ _ _
      (D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization.contractibleSpace_relativeCone o J)
  exact cover_of_upper_categorical _ (coneFaceIso fresh) rank (augRank_strict J) rfl upper

end Simplicial

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
