/- GID: D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded strict-coloring polynomial determines a rooted tree order. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.

rootedCompletenessAtAlphabet
proof_shape: content
escape_witness: The least-color split and the branch isomorphism gluing law realize the abstract induction on actual ancestor orders.

rootedCompleteness
proof_shape: content
escape_witness: The strict coloring polynomial coefficient calculation turns equality of the count tables into the proportionality premise.
-/

import D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction
import D5.S3.Combinatorics.Graph.Coloring.OrientationCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

open FiniteAlphabetReconstruction

open MvPolynomial
open OrientationCoefficients

def StrictColor {V : Type*} (R : V → V → Prop) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ a b, R a b → a ≠ b → c a < c b

noncomputable def colorWeight {V : Type*} [Fintype V] {k : ℕ} (c : V → Fin k) :
    MvPolynomial (Fin k) ℚ :=
  ∏ v, X (c v)

open scoped Classical in
noncomputable def coloringPolynomial {V : Type*} [Fintype V] (R : V → V → Prop) :
    ColorPolynomial :=
  fun k => ∑ c : V → Fin k, if StrictColor R c then colorWeight c else 0

private theorem colorWeight_eq_monomial {V : Type*} [Fintype V] {k : ℕ} (c : V → Fin k) :
    colorWeight c = monomial (Finsupp.equivFunOnFinite.symm (profile c)) 1 := by
  classical
  rw [colorWeight, ← Finset.prod_fiberwise' Finset.univ c (fun i => (X i : MvPolynomial (Fin k) ℚ))]
  simp only [Finset.prod_const]
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

open scoped Classical in
private theorem coeff_coloringPolynomial {V : Type*} [Fintype V] (R : V → V → Prop)
    {k : ℕ} (m : Fin k →₀ ℕ) :
    (coloringPolynomial R k).coeff m =
      ((Finset.univ.filter fun c : V → Fin k =>
        StrictColor R c ∧ profile c = ⇑m).card : ℚ) := by
  classical
  rw [coloringPolynomial, MvPolynomial.coeff_sum]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [colorWeight_eq_monomial]
  by_cases hs : StrictColor R c
  · have he : Finsupp.equivFunOnFinite.symm (profile c) = m ↔ profile c = ⇑m := by
      exact Equiv.symm_apply_eq Finsupp.equivFunOnFinite
    simp [hs, coeff_monomial, he]
  · simp [hs]

private theorem eval_ones_coloringPolynomial_ne_zero {V : Type*} [Fintype V] (R : V → V → Prop)
    {k : ℕ} (h : ∃ c : V → Fin k, StrictColor R c) :
    eval (fun _ => 1) (coloringPolynomial R k) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := h
  rw [coloringPolynomial, map_sum]
  apply ne_of_gt
  refine Finset.sum_pos' ?_ ⟨c, Finset.mem_univ _, ?_⟩
  · intro d _
    by_cases hd : StrictColor R d <;> simp [hd, colorWeight]
  · simp [hc, colorWeight]

private def embedColors {V : Type*} {k m : ℕ} (h : k ≤ m) :
    (V → Fin k) ↪ (V → Fin m) where
  toFun c v := (c v).castLE h
  inj' := by
    intro a b hab
    funext v
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (congrFun hab v))

private theorem stable_coloringPolynomial {V : Type*} [Fintype V] (R : V → V → Prop) :
    Stable (coloringPolynomial R) := by
  classical
  intro k m hk
  rw [coloringPolynomial, coloringPolynomial, map_sum]
  let e : (V → Fin k) ↪ (V → Fin m) := embedColors hk
  let F (c : V → Fin m) := truncate k m (if StrictColor R c then colorWeight c else 0)
  change ∑ c, F c = _
  have hin : Finset.univ.map e ⊆ (Finset.univ : Finset (V → Fin m)) := Finset.subset_univ _
  rw [← Finset.sum_subset hin]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro c _
    have hstrict : StrictColor R (e c) ↔ StrictColor R c := Iff.rfl
    have hw : truncate k m (colorWeight (e c)) = colorWeight c := by
      simp only [colorWeight, map_prod]
      apply Finset.prod_congr rfl
      intro v _
      have hlt : (e c v).val < k := (c v).isLt
      simp only [truncate, eval₂Hom_X', hlt, dite_true]
      rfl
    by_cases hc : StrictColor R c <;> simp [F, hstrict, hc, hw]
  · intro c _ hc
    have hbad : ∃ v, ¬ (c v).val < k := by
      by_contra! hlt
      apply hc
      exact Finset.mem_map.mpr ⟨fun v => ⟨(c v).val, hlt v⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨v, hv⟩ := hbad
    by_cases hstrict : StrictColor R c
    · simp only [F, hstrict, ite_true, colorWeight, map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [truncate, hv]
    · simp [F, hstrict]

private theorem rooted_polynomial_eq_of_coefficients {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {s : W}
    (h : strictRootedCoefficients G r = strictRootedCoefficients H s) :
    coloringPolynomial (Ancestor G r) = coloringPolynomial (Ancestor H s) := by
  classical
  funext k
  ext m
  rw [coeff_coloringPolynomial, coeff_coloringPolynomial]
  exact congrArg (fun f : ColorTable => (f k (⇑m) : ℚ)) h

end D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

end

section

namespace D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

open FiniteAlphabetReconstruction

open OrientationCoefficients
open SimpleGraph

/-- The ancestor order of a finite rooted tree, with the chain property of every down-set. -/
structure RootedOrder where
  V : Type u
  finite : Fintype V
  le : V → V → Prop
  root : V
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  root_le : ∀ a, le root a
  chain : ∀ {a b c}, le a c → le b c → le a b ∨ le b a

namespace RootedOrder

instance (T : RootedOrder) : Fintype T.V := T.finite

abbrev Iso (T : RootedOrder.{u}) (S : RootedOrder.{v}) := Nonempty (T.le ≃r S.le)

private theorem follows_comparable {V : Type u} {G : SimpleGraph V} (D : Orientation G)
    {x y} (p : G.Walk x y) (hp : D.Follows p) :
    ∀ a b, a ∈ p.support → b ∈ p.support →
      (∃ q : G.Walk a b, D.Follows q) ∨ (∃ q : G.Walk b a, D.Follows q) := by
  have fromStart {x y} (p : G.Walk x y) (hp : D.Follows p) {b}
      (hb : b ∈ p.support) : ∃ q : G.Walk x b, D.Follows q := by
    obtain ⟨q, w, rfl⟩ := Walk.mem_support_iff_exists_append.mp hb
    exact ⟨q, ((D.follows_append q w).mp hp).1⟩
  induction p with
  | @nil x =>
    intro a b ha hb
    have ha' : a = x := by simpa using ha
    have hb' : b = x := by simpa using hb
    subst a
    subst b
    exact Or.inl ⟨Walk.nil, trivial⟩
  | @cons x z y adj p ih =>
    intro a b ha hb
    simp only [Walk.support_cons, List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · exact Or.inl (fromStart (.cons adj p) hp (by simpa using hb))
    rcases hb with rfl | hb
    · exact Or.inr (fromStart (.cons adj p) hp (by simp [ha]))
    exact ih hp.2 a b ha hb

/-- A finite graph tree enters the reconstruction with its actual ancestor relation. -/
def ofGraph {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : RootedOrder.{u} where
  V := V
  finite := inferInstance
  le := Ancestor G r
  root := r
  refl a := (ancestor_iff_follows hG r a a).mpr ⟨Walk.nil, trivial⟩
  trans {a b c} hab hbc := by
    obtain ⟨p, hp⟩ := (ancestor_iff_follows hG r a b).mp hab
    obtain ⟨q, hq⟩ := (ancestor_iff_follows hG r b c).mp hbc
    exact (ancestor_iff_follows hG r a c).mpr ⟨_, ((Orientation.away hG r).follows_append p q).mpr ⟨hp, hq⟩⟩
  antisymm {a b} hab hba := by
    by_contra hn
    have h := ((before_iff_ancestor_ne hG r a b).mpr ⟨hab, hn⟩).trans
      ((before_iff_ancestor_ne hG r b a).mpr ⟨hba, Ne.symm hn⟩)
    exact (Orientation.away hG r).before_irrefl hG.isAcyclic _ h
  root_le a := by
    let D := Orientation.away hG r
    obtain ⟨p, hp⟩ := D.reaches_of_unique_source hG.isAcyclic
      (fun a => (Orientation.isSource_away_iff hG r a).mp) a
    exact ⟨p, D.isPath_of_follows hG.isAcyclic p hp, p.start_mem_support⟩
  chain {a b c} ha hb := by
    obtain ⟨p, hp, hap⟩ := ha
    obtain ⟨q, hq, hbq⟩ := hb
    let D := Orientation.away hG r
    obtain ⟨w, hw⟩ := D.reaches_of_unique_source hG.isAcyclic
      (fun a => (Orientation.isSource_away_iff hG r a).mp) c
    have hwp : w.IsPath := D.isPath_of_follows hG.isAcyclic _ hw
    have hpw : p = w := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path r c).elim ⟨p, hp⟩ ⟨w, hwp⟩)
    have hqw : q = w := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path r c).elim ⟨q, hq⟩ ⟨w, hwp⟩)
    exact (follows_comparable D w hw a b (hpw ▸ hap) (hqw ▸ hbq)).imp
      (ancestor_iff_follows hG r a b).mpr (ancestor_iff_follows hG r b a).mpr

open scoped Classical in
noncomputable def predecessors (T : RootedOrder) (b : T.V) : Finset T.V :=
  Finset.univ.filter (fun a => T.le a b ∧ a ≠ b)

@[simp] private theorem mem_predecessors (T : RootedOrder) {a b : T.V} :
    a ∈ T.predecessors b ↔ T.le a b ∧ a ≠ b := by simp [predecessors]

private theorem predecessors_lt (T : RootedOrder) {a b : T.V} (hab : T.le a b) (hne : a ≠ b) :
    (T.predecessors a).card < (T.predecessors b).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxa, hne'⟩ := (T.mem_predecessors.mp hx)
    exact T.mem_predecessors.mpr ⟨T.trans hxa hab, fun heq =>
      hne' (heq.symm ▸ T.antisymm hab (heq ▸ hxa) |>.symm)⟩
  · intro he
    have ha : a ∈ T.predecessors b := T.mem_predecessors.mpr ⟨hab, hne⟩
    have ha' : a ∈ T.predecessors a := he ▸ ha
    exact (T.mem_predecessors.mp ha').2 rfl

private theorem rank_lt_card (T : RootedOrder) (a : T.V) :
    (T.predecessors a).card < Fintype.card T.V := by
  classical
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  intro h
  have hm : a ∈ T.predecessors a := h ▸ Finset.mem_univ a
  exact (T.mem_predecessors.mp hm).2 rfl

private theorem strict_exists (T : RootedOrder) {k : ℕ} (hk : Fintype.card T.V ≤ k) :
    ∃ c : T.V → Fin k, StrictColor T.le c := by
  exact ⟨fun a => ⟨(T.predecessors a).card, (T.rank_lt_card a).trans_le hk⟩,
    fun _ _ h hn => T.predecessors_lt h hn⟩

def IsChild (T : RootedOrder) (a : T.V) : Prop :=
  a ≠ T.root ∧ ∀ b, T.le b a → b ≠ T.root → b = a

abbrev Child (T : RootedOrder) := {a : T.V // T.IsChild a}

noncomputable instance (T : RootedOrder) : Fintype T.Child := Fintype.ofFinite _

abbrev Branch (T : RootedOrder) (a : T.Child) := {b : T.V // T.le a.val b}

noncomputable instance (T : RootedOrder) (a : T.Child) : Fintype (T.Branch a) :=
  Fintype.ofFinite _

noncomputable def branch (T : RootedOrder) (a : T.Child) : RootedOrder where
  V := T.Branch a
  finite := inferInstance
  le b c := T.le b.val c.val
  root := ⟨a.val, T.refl _⟩
  refl _ := T.refl _
  trans := T.trans
  antisymm h₁ h₂ := Subtype.ext (T.antisymm h₁ h₂)
  root_le b := b.property
  chain := T.chain

private theorem exists_child_le (T : RootedOrder) {x : T.V} (hx : x ≠ T.root) :
    ∃ a : T.Child, T.le a.val x := by
  classical
  let s := Finset.univ.filter (fun b => T.le b x ∧ b ≠ T.root)
  have hne : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.refl _, hx⟩⟩
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun b => (T.predecessors b).card) hne
  obtain ⟨hax, har⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨⟨a, har, ?_⟩, hax⟩
  intro b hba hbr
  by_contra hne'
  have hb : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.trans hba hax, hbr⟩
  exact (not_lt_of_ge (hmin b hb)) (T.predecessors_lt hba hne')

private theorem child_eq_of_le (T : RootedOrder) {a b : T.Child} {x : T.V}
    (ha : T.le a.val x) (hb : T.le b.val x) : a = b := by
  apply Subtype.ext
  rcases T.chain ha hb with h | h
  · exact b.property.2 _ h a.property.1
  · exact (a.property.2 _ h b.property.1).symm

private theorem branch_ne_root (T : RootedOrder) (a : T.Child) (b : T.Branch a) :
    b.val ≠ T.root := by
  intro hb
  have hle : T.le a.val T.root := hb ▸ b.property
  exact a.property.1 (T.antisymm hle (T.root_le _))

private theorem branch_card_lt (T : RootedOrder) (a : T.Child) :
    Fintype.card (T.branch a).V < Fintype.card T.V := by
  apply Fintype.card_lt_of_injective_not_surjective (fun x : (T.branch a).V => x.val)
    Subtype.val_injective
  intro h
  obtain ⟨b, hb⟩ := h T.root
  exact T.branch_ne_root a b hb

def fromParts (T : RootedOrder) : Unit ⊕ (Σ a : T.Child, T.Branch a) → T.V
  | .inl _ => T.root
  | .inr ⟨_, b⟩ => b.val

private theorem fromParts_bijective (T : RootedOrder) : Function.Bijective T.fromParts := by
  constructor
  · intro a b hab
    rcases a with u | ⟨a, x⟩ <;> rcases b with v | ⟨b, y⟩
    · cases u; cases v; rfl
    · exact (T.branch_ne_root b y hab.symm).elim
    · exact (T.branch_ne_root a x hab).elim
    · change x.val = y.val at hab
      have h : a = b := T.child_eq_of_le x.property (hab ▸ y.property)
      subst b
      cases Subtype.ext hab
      rfl
  · intro x
    by_cases hx : x = T.root
    · exact ⟨.inl (), hx.symm⟩
    · obtain ⟨a, ha⟩ := T.exists_child_le hx
      exact ⟨.inr ⟨a, x, ha⟩, rfl⟩

noncomputable def partsEquiv (T : RootedOrder) :
    (Unit ⊕ (Σ a : T.Child, T.Branch a)) ≃ T.V :=
  Equiv.ofBijective T.fromParts T.fromParts_bijective

private theorem same_branch_of_le (T : RootedOrder) {a b : T.Child} {x : T.Branch a} {y : T.Branch b}
    (h : T.le x.val y.val) : a = b :=
  T.child_eq_of_le (T.trans x.property h) y.property

end RootedOrder
end D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

end

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial.RootedOrder

open FiniteAlphabetReconstruction

open MvPolynomial

abbrev Painting (T : RootedOrder) (k : ℕ) := {c : T.V → Fin k // StrictColor T.le c}

noncomputable instance (T : RootedOrder) (k : ℕ) : Fintype (T.Painting k) := Fintype.ofFinite _

private theorem sum_paintings (T : RootedOrder) (k : ℕ) :
    ∑ c : T.Painting k, colorWeight c.val = coloringPolynomial T.le k := by
  classical
  unfold coloringPolynomial
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  intro c
  simp

private def liftPaint (T : RootedOrder) {k : ℕ} (c : T.Painting k) : T.Painting (k + 1) :=
  ⟨fun v => (c.val v).succ, fun a b hab hn => Fin.succ_lt_succ_iff.mpr (c.property a b hab hn)⟩

private noncomputable def joinColor (T : RootedOrder) {k : ℕ}
    (cs : ∀ a : T.Child, (T.branch a).Painting k) (v : T.V) : Fin (k + 1) :=
  match T.partsEquiv.symm v with
  | .inl _ => 0
  | .inr ⟨a, b⟩ => (cs a |>.val b).succ

@[simp] private theorem partsEquiv_root (T : RootedOrder) :
    T.partsEquiv (.inl ()) = T.root := rfl

@[simp] private theorem partsEquiv_branch (T : RootedOrder) (a : T.Child) (b : T.Branch a) :
    T.partsEquiv (.inr ⟨a, b⟩) = b.val := rfl

@[simp] private theorem joinColor_root (T : RootedOrder) {k : ℕ} (cs : ∀ a, (T.branch a).Painting k) :
    T.joinColor cs T.root = 0 := by
  have h := T.partsEquiv.symm_apply_apply (.inl ())
  rw [T.partsEquiv_root] at h
  simp [joinColor, h]

@[simp] private theorem joinColor_branch (T : RootedOrder) {k : ℕ} (cs : ∀ a, (T.branch a).Painting k)
    (a : T.Child) (b : T.Branch a) : T.joinColor cs b.val = (cs a |>.val b).succ := by
  have h := T.partsEquiv.symm_apply_apply (.inr ⟨a, b⟩)
  simp only [partsEquiv_branch] at h
  simp [joinColor, h]

private noncomputable def joinPaint (T : RootedOrder) {k : ℕ}
    (cs : ∀ a : T.Child, (T.branch a).Painting k) : T.Painting (k + 1) :=
  ⟨T.joinColor cs, by
    intro x y hxy hne
    obtain ⟨x', rfl⟩ := T.partsEquiv.surjective x
    obtain ⟨y', rfl⟩ := T.partsEquiv.surjective y
    rcases x' with ⟨⟩ | ⟨a, b⟩ <;> rcases y' with ⟨⟩ | ⟨c, d⟩
    · exact (hne rfl).elim
    · rename_i u
      cases u
      simp
    · exact (hne (T.antisymm hxy (T.root_le _))).elim
    · have hc : a = c := T.same_branch_of_le hxy
      subst c
      simp only [partsEquiv_branch, joinColor_branch, Fin.succ_lt_succ_iff]
      exact (cs a).property b d hxy (fun he => hne (he ▸ rfl))⟩

private theorem succ_eq_succ_iff {k : ℕ} {a b : Fin k} : a.succ = b.succ ↔ a = b :=
  (Fin.succ_injective k).eq_iff

private theorem paintMap_bijective (T : RootedOrder) (k : ℕ) : Function.Bijective
    (Sum.elim T.liftPaint T.joinPaint :
      T.Painting k ⊕ (∀ a : T.Child, (T.branch a).Painting k) → T.Painting (k + 1)) := by
  constructor
  · intro p q h
    rcases p with p | p <;> rcases q with q | q
    · congr 1
      apply Subtype.ext
      funext x
      exact succ_eq_succ_iff.mp (congrArg (fun c : T.Painting (k + 1) => c.val x) h)
    · have hx := congrArg (fun c : T.Painting (k + 1) => c.val T.root) h
      simp [liftPaint, joinPaint] at hx
    · have hx := congrArg (fun c : T.Painting (k + 1) => c.val T.root) h
      simp [liftPaint, joinPaint, eq_comm (a := (0 : Fin (k + 1)))] at hx
    · congr 1
      funext a
      apply Subtype.ext
      funext x
      have hx := congrArg (fun c : T.Painting (k + 1) => c.val x.val) h
      change T.joinColor p x.val = T.joinColor q x.val at hx
      rw [T.joinColor_branch p a x, T.joinColor_branch q a x, succ_eq_succ_iff] at hx
      exact hx
  · intro p
    have hn (x) (hx : x ≠ T.root) : p.val x ≠ 0 :=
      Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (p.property _ _ (T.root_le x) (Ne.symm hx)))
    by_cases hr : p.val T.root = 0
    · let cs (a : T.Child) : (T.branch a).Painting k :=
        ⟨fun x => (p.val x.val).pred (hn _ (T.branch_ne_root a x)), by
          intro x y hxy hne
          apply Fin.succ_lt_succ_iff.mp
          simpa only [Fin.succ_pred] using p.property _ _ hxy (Subtype.val_injective.ne hne)⟩
      refine ⟨.inr cs, Subtype.ext (funext fun x => ?_)⟩
      obtain ⟨x', rfl⟩ := T.partsEquiv.surjective x
      rcases x' with ⟨⟩ | ⟨a, x⟩
      · rename_i u
        cases u
        simpa [joinPaint] using hr.symm
      · simp [joinPaint, cs]
    · have hall (x) : p.val x ≠ 0 := by
        by_cases hx : x = T.root
        · exact hx ▸ hr
        · exact hn x hx
      let q : T.Painting k :=
        ⟨fun x => (p.val x).pred (hall x), by
          intro x y hxy hne
          apply Fin.succ_lt_succ_iff.mp
          simpa only [Fin.succ_pred] using p.property _ _ hxy hne⟩
      exact ⟨.inl q, Subtype.ext (funext fun x => by simp [liftPaint, q])⟩

private noncomputable def paintEquiv (T : RootedOrder) (k : ℕ) :
    T.Painting k ⊕ (∀ a : T.Child, (T.branch a).Painting k) ≃ T.Painting (k + 1) :=
  Equiv.ofBijective _ (T.paintMap_bijective k)

private theorem weight_lift (T : RootedOrder) {k : ℕ} (c : T.Painting k) :
    colorWeight (T.liftPaint c).val = prepend k (colorWeight c.val) := by
  simp [colorWeight, liftPaint, map_prod, prepend]

private theorem weight_join (T : RootedOrder) {k : ℕ} (c : ∀ a, (T.branch a).Painting k) :
    colorWeight (T.joinPaint c).val =
      X 0 * ∏ a : T.Child, prepend k (colorWeight (c a).val) := by
  classical
  unfold colorWeight
  rw [← Equiv.prod_comp T.partsEquiv (fun v => X ((T.joinPaint c).val v)), Fintype.prod_sum_type,
    Fintype.prod_sigma]
  simp [joinPaint, map_prod, prepend]
  apply Finset.prod_congr rfl
  intro a _
  rfl

private theorem polynomial_recurrence (T : RootedOrder) (k : ℕ) :
    coloringPolynomial T.le (k + 1) = prepend k (coloringPolynomial T.le k) +
      X 0 * prepend k (∏ a : T.Child, coloringPolynomial (T.branch a).le k) := by
  classical
  rw [← T.sum_paintings (k + 1)]
  rw [← Equiv.sum_comp (T.paintEquiv k) (fun c => colorWeight c.val), Fintype.sum_sum_type]
  change (∑ c : T.Painting k, colorWeight (T.liftPaint c).val) +
    (∑ cs : ∀ a, (T.branch a).Painting k, colorWeight (T.joinPaint cs).val) = _
  simp only [weight_lift, weight_join, ← map_sum, T.sum_paintings, ← Finset.mul_sum, map_prod]
  congr 2
  rw [← Fintype.prod_sum (fun a (c : (T.branch a).Painting k) => prepend k (colorWeight c.val))]
  simp only [← map_sum, sum_paintings]

/-- The reconstruction data are supplied by strict colorings of the rooted order. -/
noncomputable def colorSystem : ColorSystem RootedOrder.{u} where
  size T := Fintype.card T.V
  children T := (Finset.univ : Finset T.Child).val.map T.branch
  P T := coloringPolynomial T.le
  positive_size T := Fintype.card_pos_iff.mpr ⟨T.root⟩
  child_lt T S h := by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp h
    exact T.branch_card_lt a
  stable T := stable_coloringPolynomial T.le
  nonzero_at_ones T k hk := eval_ones_coloringPolynomial_ne_zero T.le (T.strict_exists hk)

private theorem colorSystem_recurrence : (colorSystem.{u}).HasLeastColorRecurrence := by
  intro T k
  have hr := T.polynomial_recurrence k
  change coloringPolynomial T.le (k + 1) = prepend k (coloringPolynomial T.le k) +
    X 0 * prepend k (((Finset.univ : Finset T.Child).val.map T.branch
      |>.map (fun b => coloringPolynomial b.le k)).prod)
  rw [Multiset.map_map]
  exact hr

end D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial.RootedOrder

end

section

namespace D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

open FiniteAlphabetReconstruction

private theorem paired_multiset {U V : Type*} {R : U → V → Prop}
    {s : Multiset U} {t : Multiset V} (h : Multiset.Rel R s t) :
    ∃ pairs : Multiset (U × V), pairs.map Prod.fst = s ∧ pairs.map Prod.snd = t ∧
      ∀ p ∈ pairs, R p.1 p.2 := by
  induction h with
  | zero => exact ⟨0, rfl, rfl, by simp⟩
  | @cons a b s t hab _ ih =>
    obtain ⟨pairs, ha, hb, hR⟩ := ih
    refine ⟨(a, b) ::ₘ pairs, by simp [ha], by simp [hb], ?_⟩
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact hab
    · exact hR _ hp

private theorem equivalence_of_rel {U V : Type*} [Fintype U] [Fintype V] {R : U → V → Prop}
    (h : Multiset.Rel R (Finset.univ : Finset U).val (Finset.univ : Finset V).val) :
    ∃ e : U ≃ V, ∀ a, R a (e a) := by
  classical
  obtain ⟨pairs, hfst, hsnd, hR⟩ := paired_multiset h
  have hx : ∀ a : U, ∃ p ∈ pairs, p.1 = a := by
    intro a
    apply Multiset.mem_map.mp
    rw [hfst]
    exact Finset.mem_univ _
  let f (a : U) := ((hx a).choose).2
  have hinj₁ := Multiset.inj_on_of_nodup_map (hfst.symm ▸ (Finset.univ : Finset U).nodup)
  have hinj₂ := Multiset.inj_on_of_nodup_map (hsnd.symm ▸ (Finset.univ : Finset V).nodup)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have he := hinj₂ _ (hx a).choose_spec.1 _ (hx b).choose_spec.1 hab
      exact (hx a).choose_spec.2.symm.trans ((congrArg Prod.fst he).trans (hx b).choose_spec.2)
    · intro b
      have hb : b ∈ pairs.map Prod.snd := hsnd.symm ▸ Finset.mem_univ b
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hb
      exact ⟨p.1, congrArg Prod.snd
        (hinj₁ _ (hx p.1).choose_spec.1 _ hp (hx p.1).choose_spec.2)⟩
  refine ⟨Equiv.ofBijective f hf, fun a => ?_⟩
  change R a ((hx a).choose).2
  exact Eq.mp (congrArg (fun x => R x ((hx a).choose).2) (hx a).choose_spec.2)
    (hR _ (hx a).choose_spec.1)

namespace RootedOrder

private theorem glue {T : RootedOrder.{u}} {S : RootedOrder.{v}}
    (h : Multiset.Rel Iso (colorSystem.children T) (colorSystem.children S)) : Iso T S := by
  classical
  change Multiset.Rel Iso ((Finset.univ : Finset T.Child).val.map T.branch)
    ((Finset.univ : Finset S.Child).val.map S.branch) at h
  obtain ⟨e, he⟩ := equivalence_of_rel (Multiset.rel_map.mp h)
  let branchIso (a : T.Child) := (he a).some
  let partsIso := Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sigmaCongr (β₁ := T.Branch) (β₂ := S.Branch) e fun a => (branchIso a).toEquiv)
  let f := T.partsEquiv.symm.trans (partsIso.trans S.partsEquiv)
  have rootMap (x : Unit) : f (T.fromParts (.inl x)) = S.root := by
    change f (T.partsEquiv (.inl x)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have branchMap (a : T.Child) (b : T.Branch a) :
      f b.val = ((branchIso a) b).val := by
    change f (T.partsEquiv (.inr ⟨a, b⟩)) = _
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨p, rfl⟩ := T.fromParts_bijective.surjective x
  obtain ⟨q, rfl⟩ := T.fromParts_bijective.surjective y
  rcases p with z | ⟨a, b⟩ <;> rcases q with w | ⟨c, d⟩
  · rw [rootMap]
    exact iff_of_true (S.refl S.root) (T.refl T.root)
  · rw [rootMap]
    exact iff_of_true (S.root_le _) (T.root_le _)
  · rw [rootMap]
    change S.le (f b.val) S.root ↔ T.le b.val T.root
    rw [branchMap]
    exact iff_of_false
      (fun h => S.branch_ne_root (e a) _ (S.antisymm h (S.root_le _)))
      (fun h => T.branch_ne_root a b (T.antisymm h (T.root_le _)))
  · change S.le (f b.val) (f d.val) ↔ T.le b.val d.val
    rw [branchMap, branchMap]
    by_cases hac : a = c
    · subst c
      exact (branchIso a).map_rel_iff
    · apply iff_of_false _ (fun h => hac (T.same_branch_of_le h))
      intro h
      exact hac (e.injective (S.same_branch_of_le h))

end RootedOrder

/-- One sufficiently large alphabet recovers the ancestor order from proportional
strict-coloring polynomials. -/
theorem rootedCompletenessAtAlphabet.{u, v} {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (r : V) (s : W)
    (h : Proportional
      (coloringPolynomial (OrientationCoefficients.Ancestor G r))
      (coloringPolynomial (OrientationCoefficients.Ancestor H s))
      (alphabetBound (max (Fintype.card V) (Fintype.card W)))) :
    Nonempty (OrientationCoefficients.Ancestor G r ≃r OrientationCoefficients.Ancestor H s) := by
  let T := RootedOrder.ofGraph hG r
  let S := RootedOrder.ofGraph hH s
  let n := max (Fintype.card V) (Fintype.card W)
  change RootedOrder.Iso T S
  exact reconstruct RootedOrder.colorSystem RootedOrder.colorSystem
    RootedOrder.colorSystem_recurrence RootedOrder.colorSystem_recurrence
    RootedOrder.Iso (fun _ _ => RootedOrder.glue) n T S (Nat.le_max_left ..) (Nat.le_max_right ..) h

/-- Finite-alphabet reconstruction supplies the sibling's exact rooted-order dependency. -/
theorem rootedCompleteness.{u, v} {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (r : V) (s : W)
    (he : OrientationCoefficients.strictRootedCoefficients G r =
      OrientationCoefficients.strictRootedCoefficients H s) :
    Nonempty (OrientationCoefficients.Ancestor G r ≃r OrientationCoefficients.Ancestor H s) := by
  apply rootedCompletenessAtAlphabet hG hH r s
  have hp := rooted_polynomial_eq_of_coefficients he
  exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [hp]⟩

end D5.S3.Combinatorics.Graph.Coloring.RootedColoringPolynomial

end
