/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/BinaryInduction
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Irreducibility and reconstruction of full binary rooted trees. -/

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.PartitionRecurrence
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.MarkComplement

section

open Finsupp MvPowerSeries
open Set

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V : Type} [PartialOrder V] [Fintype V]

def strictMark (label : V ≃ Fin (Fintype.card V)) (r c : V) : Bool :=
  decide (label c < label r)

omit [PartialOrder V] in
private theorem root_threshold_iff {f : V → ℕ} (label : V ≃ Fin (Fintype.card V)) (r c : V) :
    f r + thresholdOfMark (strictMark label r c) ≤ f c ↔
      f r ≤ f c ∧ (label c < label r → f r < f c) := by
  by_cases h : label c < label r
  · simp [strictMark,thresholdOfMark,h]
    omega
  · simp [strictMark,thresholdOfMark,h]

private theorem valid_restrict_upper {c : V} [Fintype (Ici c)]
    {label : V ≃ Fin (Fintype.card V)} {a : Ici c ≃ Fin (Fintype.card (Ici c))}
    (ha : ∀ x y, a x < a y ↔ label x.1 < label y.1)
    {f : V → ℕ} (hf : Valid label f) :
    Valid a (fun x : Ici c => f x.1) := by
  apply (valid_covBy a _).mpr
  intro x y hxy
  have h := (valid_covBy label f).mp hf x.1 y.1 (covBy_upper_iff.mp hxy)
  exact ⟨h.1,fun hy => h.2 ((ha y x).mp hy)⟩

private theorem valid_root_branches {r u v : V} [Fintype (Ici u)] [Fintype (Ici v)]
    (hG : (SimpleGraph.hasse V).IsAcyclic)
    (hr : ∀ x, r ≤ x) (hu : r ⋖ u) (hv : r ⋖ v) (hne : u ≠ v)
    (hchildren : ∀ c, r ⋖ c → c = u ∨ c = v)
    (label : V ≃ Fin (Fintype.card V))
    (a : Ici u ≃ Fin (Fintype.card (Ici u))) (b : Ici v ≃ Fin (Fintype.card (Ici v)))
    (ha : ∀ x y, a x < a y ↔ label x.1 < label y.1)
    (hb : ∀ x y, b x < b y ↔ label x.1 < label y.1) (f : V → ℕ) :
    Valid label f ↔ rootedPred (sumPred (Valid a) (Valid b))
      (Sum.elim (fun _ => thresholdOfMark (strictMark label r u))
        (fun _ => thresholdOfMark (strictMark label r v)))
      (f ∘ rootBranchMap r u v) := by
  constructor
  · intro hf
    refine ⟨⟨valid_restrict_upper ha hf,valid_restrict_upper hb hf⟩,?_⟩
    intro t
    cases t with
    | inl x =>
      change f r + thresholdOfMark (strictMark label r u) ≤ f x.1
      exact ((root_threshold_iff label r u).mpr ((valid_covBy label f).mp hf r u hu)).trans
        (valid_monotone hf x.2)
    | inr y =>
      change f r + thresholdOfMark (strictMark label r v) ≤ f y.1
      exact ((root_threshold_iff label r v).mpr ((valid_covBy label f).mp hf r v hv)).trans
        (valid_monotone hf y.2)
  · intro H
    apply (valid_covBy label f).mpr
    intro x y hxy
    rcases root_branches_cover hr hchildren x with hroot | hx | hx
    · subst x
      rcases hchildren y hxy with hleft | hright
      · subst y
        exact (root_threshold_iff label r u).mp (H.2 (Sum.inl ⟨u,le_rfl⟩))
      · subst y
        exact (root_threshold_iff label r v).mp (H.2 (Sum.inr ⟨v,le_rfl⟩))
    · have Hy := hx.trans hxy.le
      let x' : Ici u := ⟨x,hx⟩
      let y' : Ici u := ⟨y,Hy⟩
      have hvalid : Valid a (fun t : Ici u => f t.1) := H.1.1
      have h := (valid_covBy a _).mp hvalid x' y' (covBy_upper_iff.mpr hxy)
      exact ⟨h.1,fun hlt => h.2 ((ha y' x').mpr hlt)⟩
    · have Hy := hx.trans hxy.le
      let x' : Ici v := ⟨x,hx⟩
      let y' : Ici v := ⟨y,Hy⟩
      have hvalid : Valid b (fun t : Ici v => f t.1) := H.1.2
      have h := (valid_covBy b _).mp hvalid x' y' (covBy_upper_iff.mpr hxy)
      exact ⟨h.1,fun hlt => h.2 ((hb y' x').mpr hlt)⟩

omit [PartialOrder V] in
private theorem weight_of_equiv {W : Type*} [Fintype W]
    (e : W ≃ V) (f : V → ℕ) : weight (f ∘ e) = weight f := by
  unfold weight
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem enumerator_of_root_branches {r u v : V} [Fintype (Ici u)] [Fintype (Ici v)]
    (hG : (SimpleGraph.hasse V).IsAcyclic)
    (hr : ∀ x, r ≤ x) (hu : r ⋖ u) (hv : r ⋖ v) (hne : u ≠ v)
    (hchildren : ∀ c, r ⋖ c → c = u ∨ c = v)
    (label : V ≃ Fin (Fintype.card V))
    (a : Ici u ≃ Fin (Fintype.card (Ici u))) (b : Ici v ≃ Fin (Fintype.card (Ici v)))
    (ha : ∀ x y, a x < a y ↔ label x.1 < label y.1)
    (hb : ∀ x y, b x < b y ↔ label x.1 < label y.1) :
    prepend (enumerator label) = Polynomial.C (enumerator label) + Polynomial.X *
      (childPoly (strictMark label r u) (enumerator a) *
        childPoly (strictMark label r v) (enumerator b)) := by
  classical
  apply root_factorization
  let pred := rootedPred (sumPred (Valid a) (Valid b))
    (Sum.elim (fun _ => thresholdOfMark (strictMark label r u))
      (fun _ => thresholdOfMark (strictMark label r v)))
  let e := Equiv.ofBijective (rootBranchMap r u v)
    (rootBranchMap_bijective hG hr hu hv hne hchildren)
  have hvld (f : V → ℕ) : Valid label f ↔ pred (f ∘ e) :=
    valid_root_branches hG hr hu hv hne hchildren label a b ha hb f
  apply MvPowerSeries.ext
  intro d
  have eqv : Assignments label d ≃ Weighted pred d := by
    let funEq : (V → ℕ) ≃ (Option (Ici u ⊕ Ici v) → ℕ) :=
      Equiv.arrowCongr e.symm (Equiv.refl ℕ)
    apply Equiv.subtypeEquiv funEq
    intro f
    change (Valid label f ∧ weight f = d) ↔ (pred (f ∘ e) ∧ weight (f ∘ e) = d)
    rw [weight_of_equiv, hvld]
  change (Nat.card (Assignments label d) : ℚ) = (Nat.card (Weighted pred d) : ℚ)
  exact_mod_cast Nat.card_congr eqv

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Set Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

def BinaryRooted (V : Type) [PartialOrder V] : Prop :=
  (SimpleGraph.hasse V).IsTree ∧
    (∃! r : V, ∀ x : V, ¬x < r) ∧
    (∀ x : V, Nat.card {y : V // x ⋖ y} = 0 ∨ Nat.card {y : V // x ⋖ y} = 2)

variable {V : Type} [Fintype V] [PartialOrder V]

private theorem BinaryRooted.upper (H : BinaryRooted V) (c : V) : BinaryRooted (Ici c) := by
  refine ⟨coverGraph_upper_isTree H.1.isAcyclic, ?_, ?_⟩
  · let r : Ici c := ⟨c,le_rfl⟩
    refine ⟨r,fun x hx => (not_lt_of_ge x.2) hx,?_⟩
    intro x hx
    exact ((show r ≤ x from x.2).eq_or_lt.resolve_right (hx r)).symm
  · intro x
    rw [Nat.card_congr (upper_cover_equiv x)]
    exact H.2.2 x.1

private theorem card_upper_less {r c : V} [Fintype (Ici c)] (h : r < c) :
    Fintype.card (Ici c) < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective
    (fun x : Ici c => (x : V)) Subtype.val_injective
  intro he
  obtain ⟨x,hx⟩ := he r
  change x.val = r at hx
  exact h.not_ge (by
    have hh : c ≤ x.val := x.2
    rwa [hx] at hh)

def reverseLabel (label : V ≃ Fin (Fintype.card V)) : V ≃ Fin (Fintype.card V) :=
  label.trans Fin.revPerm

omit [PartialOrder V] in
private theorem reverseLabel_lt (label : V ≃ Fin (Fintype.card V)) (x y : V) :
    reverseLabel label x < reverseLabel label y ↔ label y < label x := by
  change (label x).rev < (label y).rev ↔ _
  exact Fin.rev_lt_rev

omit [PartialOrder V] in
private theorem strictMark_reverse (label : V ≃ Fin (Fintype.card V)) {r c : V} (h : r ≠ c) :
    strictMark (reverseLabel label) r c = !(strictMark label r c) := by
  have hne : label r ≠ label c := fun e => h (label.injective e)
  rcases lt_or_gt_of_ne hne with hr | hc
  · have he := (reverseLabel_lt label c r).mpr hr
    simp [strictMark,he,hr.not_gt]
  · have he := (reverseLabel_lt label r c).mpr hc
    simp [strictMark,he.le,hc]

private theorem enumerator_nonzero (label : V ≃ Fin (Fintype.card V)) : enumerator label ≠ 0 := by
  obtain ⟨d,hd⟩ := coefficient_one label
  intro hz
  rw [hz] at hd
  change MvPowerSeries.coeff d 0 = 1 at hd
  simp at hd

private theorem enumerator_const_zero (label : V ≃ Fin (Fintype.card V)) [Nonempty V] :
    MvPowerSeries.coeff 0 (enumerator label).1 = 0 :=
  MvPowerSeries.IsHomogeneous.coeff_eq_zero (partitionSeries_homogeneous label)
    (by change 0 ≠ Fintype.card V; exact (Fintype.card_pos : 0 < Fintype.card V).ne)

private theorem firstDifference_singleton (label : V ≃ Fin (Fintype.card V)) (r : V)
    (hr : ∀ x, x = r) : firstDifference (enumerator label) = 1 := by
  classical
  let : Unique V := {default := r,uniq := hr}
  have hcard : Fintype.card V = 1 := Fintype.card_unique
  apply Polynomial.ext
  intro j
  rw [firstDifference_coeff,Polynomial.coeff_one]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl]
    change MvPowerSeries.coeff (degreeHead 1 d) (enumerator label).1 =
      MvPowerSeries.coeff d (1 : MvPowerSeries ℕ ℚ)
    by_cases hd : d = 0
    · subst d
      rw [MvPowerSeries.coeff_one,ite_eq_left rfl]
      change (Nat.card (Assignments label (degreeHead 1 0)) : ℚ) = 1
      have hw : weight (fun _ : V => 0) = degreeHead 1 0 := by
        simp [weight,degreeHead,Finsupp.embDomain_zero]
      have hvalid : Valid label (fun _ : V => 0) := by
        intro x y h
        rw [hr x,hr y] at h
        exact False.elim ((lt_irrefl r) h.1)
      have hcc : Nat.card (Assignments label (degreeHead 1 0)) = 1 := by
        apply Nat.card_eq_one_iff_exists.mpr
        refine ⟨⟨fun _ => 0,hvalid,hw⟩,fun a => ?_⟩
        apply Subtype.ext
        funext x
        have hm := mem_weight_support a.1 x
        rw [a.2.2] at hm
        simpa [degreeHead,Finsupp.embDomain_zero] using hm
      exact_mod_cast hcc
    · rw [MvPowerSeries.coeff_one,ite_eq_right hd]
      apply MvPowerSeries.IsHomogeneous.coeff_eq_zero (partitionSeries_homogeneous label)
      rw [degreeHead_degree,hcard]
      have hp := Nat.pos_of_ne_zero (fun h => hd ((Finsupp.degree_eq_zero_iff d).mp h))
      omega
  · rw [ite_eq_right hj]
    change MvPowerSeries.coeff (degreeHead (j+1) d) (enumerator label).1 =
      MvPowerSeries.coeff d 0
    rw [map_zero]
    apply MvPowerSeries.IsHomogeneous.coeff_eq_zero (partitionSeries_homogeneous label)
    rw [degreeHead_degree,hcard]
    omega

private theorem firstDifference_of_prepend_eq {t : QSym} {p : Polynomial QSym}
    (h : prepend t = Polynomial.C t + Polynomial.X * p) : firstDifference t = p := by
  apply Polynomial.ext
  intro n
  have he := (prepend_eq_firstDifference t).symm.trans h
  have hc := congrArg (fun q : Polynomial QSym => q.coeff (n+1)) he
  simpa [Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C] using hc

private theorem transform_child_factor (s : Bool) (f : QSym) :
    transformMarkRingHom (childPoly s f) = childPoly (!s) (markComplement f) := by
  cases s with
  | true =>
    change transformPoly markComplement (Polynomial.C f) = prepend (markComplement f)
    exact transformPoly_C f
  | false =>
    change transformPoly markComplement (prepend f) = Polynomial.C (markComplement f)
    exact transformPoly_prepend f

private theorem irreducible_of_complement (f : QSym) (h : Irreducible (markComplement f)) :
    Irreducible f := (MulEquiv.irreducible_iff markComplementEquiv.toMulEquiv).mp h

def RootOrientation (sa sb : Bool) (a b : ℕ) : Prop :=
  match sa,sb with
  | true,true => True
  | true,false => b ≤ a
  | false,true => a ≤ b
  | false,false => False

private theorem good_orientation_or_complement (sa sb : Bool) (a b : ℕ) :
    RootOrientation sa sb a b ∨ RootOrientation (!sa) (!sb) a b := by
  cases sa <;> cases sb <;> simp [RootOrientation] <;> omega

private theorem irreducible_oriented_root {t a b : QSym} (sa sb : Bool) {k l : ℕ}
    (ht : t ≠ 0) (htu : 0 < sizeBound t)
    (ha : Irreducible a) (hb : Irreducible b)
    (hA : a.1.IsHomogeneous k) (hB : b.1.IsHomogeneous l)
    (hk : 0 < k) (hl : 0 < l)
    (hgood : RootOrientation sa sb k l)
    (hform : prepend t = Polynomial.C t + Polynomial.X * (childPoly sa a * childPoly sb b)) :
    Irreducible t := by
  cases sa <;> cases sb
  · exact False.elim hgood
  · have hf' : prepend t = Polynomial.C t + Polynomial.X * Polynomial.C b * prepend a := by
      rw [hform]
      change _ + Polynomial.X * (prepend a * Polynomial.C b) = _
      ring
    exact irreducible_of_qsym_mixed_root ht htu (homogeneous_irreducible_prime hb hB hl)
      hB hl ha.ne_zero hA hk hgood hf'
  · have hf' : prepend t = Polynomial.C t + Polynomial.X * Polynomial.C a * prepend b := by
      rw [hform]
      change _ + Polynomial.X * (Polynomial.C a * prepend b) = _
      ring
    exact irreducible_of_qsym_mixed_root ht htu (homogeneous_irreducible_prime ha hA hk)
      hA hk hb.ne_zero hB hl hgood hf'
  · apply irreducible_of_strict_root ht (not_unit_of_positive_bound htu) (mul_ne_zero ha.ne_zero hb.ne_zero)
    rw [hform]
    change _ + Polynomial.X * (Polynomial.C a * Polynomial.C b) = _
    rw [map_mul]

private theorem complement_root_formula {t t' a a' b b' : QSym} (sa sb : Bool)
    (hConst : MvPowerSeries.coeff 0 t.1 = MvPowerSeries.coeff 0 t'.1)
    (ha : markComplement a = a') (hb : markComplement b = b')
    (h₁ : prepend t = Polynomial.C t + Polynomial.X * (childPoly sa a * childPoly sb b))
    (h₂ : prepend t' = Polynomial.C t' + Polynomial.X * (childPoly (!sa) a' * childPoly (!sb) b')) :
    markComplement t = t' := by
  apply eq_of_firstDifference_const
  · rw [firstDifference_markComplement,firstDifference_of_prepend_eq h₁,firstDifference_of_prepend_eq h₂]
    change transformMarkRingHom (childPoly sa a * childPoly sb b) = _
    rw [map_mul,transform_child_factor,transform_child_factor,ha,hb]
  · rwa [constant_markComplement]

private theorem binary_facts_aux (n : ℕ) :
    ∀ (V : Type) [Fintype V] [PartialOrder V], Fintype.card V = n →
      BinaryRooted V → ∀ label : V ≃ Fin (Fintype.card V),
        Irreducible (enumerator label) ∧
          markComplement (enumerator label) = enumerator (reverseLabel label) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hsize H label
    obtain ⟨r,hrm,hru⟩ := H.2.1
    have hr := unique_minimum_is_least hrm hru
    let : Nonempty V := ⟨r⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    let t := enumerator label
    have ht0 : t ≠ 0 := enumerator_nonzero label
    have htpos : 0 < sizeBound t :=
      (sizeBound_of_homogeneous ht0 (partitionSeries_homogeneous label)).symm ▸ hpos
    have hconst : MvPowerSeries.coeff 0 t.1 =
        MvPowerSeries.coeff 0 (enumerator (reverseLabel label)).1 := by
      rw [enumerator_const_zero,enumerator_const_zero]
    rcases H.2.2 r with hno | htwo
    · have hsing := isSingleton_if_no_children hr hno
      have hD := firstDifference_singleton label r hsing
      refine ⟨irreducible_of_strict_root ht0 (not_unit_of_positive_bound htpos)
        (one_ne_zero (α := QSym)) ?_,?_⟩
      · rw [prepend_eq_firstDifference,hD,map_one]
      · apply eq_of_firstDifference_const
        · rw [firstDifference_markComplement,hD,firstDifference_singleton (reverseLabel label) r hsing]
          exact map_one transformMarkRingHom
        · rw [constant_markComplement]
          exact hconst
    · obtain ⟨u,v,hu,hv,huv,hchildren⟩ := two_children_cover_all htwo
      let : Fintype (Ici u) := Fintype.ofFinite _
      let : Fintype (Ici v) := Fintype.ofFinite _
      let : Nonempty (Ici u) := ⟨⟨u,le_rfl⟩⟩
      let : Nonempty (Ici v) := ⟨⟨v,le_rfl⟩⟩
      obtain ⟨a,ha⟩ := exists_ordered_renumbering (fun x : Ici u => label x.1)
        (label.injective.comp Subtype.val_injective)
      obtain ⟨b,hb⟩ := exists_ordered_renumbering (fun x : Ici v => label x.1)
        (label.injective.comp Subtype.val_injective)
      have hsU := card_upper_less hu.lt
      have hsV := card_upper_less hv.lt
      rw [hsize] at hsU hsV
      have hA := ih _ hsU (Ici u) rfl (H.upper u)
      have hB := ih _ hsV (Ici v) rfl (H.upper v)
      have hforward := enumerator_of_root_branches H.1.isAcyclic hr hu hv huv hchildren label a b ha hb
      have ha' (x y : Ici u) : reverseLabel a x < reverseLabel a y ↔
          reverseLabel label x.1 < reverseLabel label y.1 := by
        rw [reverseLabel_lt,reverseLabel_lt]
        exact ha y x
      have hb' (x y : Ici v) : reverseLabel b x < reverseLabel b y ↔
          reverseLabel label x.1 < reverseLabel label y.1 := by
        rw [reverseLabel_lt,reverseLabel_lt]
        exact hb y x
      have hback := enumerator_of_root_branches H.1.isAcyclic hr hu hv huv hchildren
        (reverseLabel label) (reverseLabel a) (reverseLabel b) ha' hb'
      rw [strictMark_reverse label hu.lt.ne,strictMark_reverse label hv.lt.ne] at hback
      have hflip := complement_root_formula _ _ hconst (hA a).2 (hB b).2 hforward hback
      refine ⟨?_,hflip⟩
      rcases good_orientation_or_complement (strictMark label r u) (strictMark label r v)
        (Fintype.card (Ici u)) (Fintype.card (Ici v)) with h | h
      · exact irreducible_oriented_root _ _ ht0 htpos (hA a).1 (hB b).1
          (partitionSeries_homogeneous a) (partitionSeries_homogeneous b)
          Fintype.card_pos Fintype.card_pos h hforward
      · apply irreducible_of_complement
        rw [hflip]
        have hr0 := enumerator_nonzero (reverseLabel label)
        have hrpos : 0 < sizeBound (enumerator (reverseLabel label)) :=
          (sizeBound_of_homogeneous hr0 (partitionSeries_homogeneous (reverseLabel label))).symm ▸ hpos
        exact irreducible_oriented_root _ _ hr0 hrpos (hA (reverseLabel a)).1 (hB (reverseLabel b)).1
          (partitionSeries_homogeneous (reverseLabel a)) (partitionSeries_homogeneous (reverseLabel b))
          Fintype.card_pos Fintype.card_pos h hback

private theorem binary_enumerator_irreducible (H : BinaryRooted V) (label : V ≃ Fin (Fintype.card V)) :
    Irreducible (enumerator label) :=
  (binary_facts_aux (Fintype.card V) V rfl H label).1

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Set

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V W : Type} [PartialOrder V] [PartialOrder W] [Fintype V] [Fintype W]

def MarkedIso (label : V ≃ Fin (Fintype.card V)) (label' : W ≃ Fin (Fintype.card W)) : Prop :=
  ∃ e : V ≃o W, ∀ a b : V, a ⋖ b → (label b < label a ↔ label' (e b) < label' (e a))

omit [PartialOrder V] [PartialOrder W] in
private theorem strictMark_eq_iff (label : V ≃ Fin (Fintype.card V))
    (label' : W ≃ Fin (Fintype.card W)) (a b : V) (c d : W) :
    strictMark label a b = strictMark label' c d ↔ (label b < label a ↔ label' d < label' c) := by
  classical
  by_cases h : label b < label a <;> by_cases h' : label' d < label' c <;>
    simp [strictMark,h,h']

omit [Fintype V] [Fintype W] in
private theorem upperMin_image {u : V} {u' : W} (e : Ici u ≃o Ici u') :
    e ⟨u,le_rfl⟩ = ⟨u',le_rfl⟩ := by
  apply le_antisymm
  · rw [← e.apply_symm_apply (⟨u',le_rfl⟩ : Ici u')]
    exact e.monotone (e.symm ⟨u',le_rfl⟩).2
  · exact (e ⟨u,le_rfl⟩).2

omit [Fintype V] in
private theorem child_not_le_root {r c : V} (h : r ⋖ c) (a : Ici c) :
    ¬ a.val ≤ r := fun he => h.lt.not_ge (a.2.trans he)

private theorem glue_marked_orders {r u v : V} {r' u' v' : W}
    [Fintype (Ici u)] [Fintype (Ici v)] [Fintype (Ici u')] [Fintype (Ici v')]
    (hG : (SimpleGraph.hasse V).IsAcyclic) (hG' : (SimpleGraph.hasse W).IsAcyclic)
    (hr : ∀ x, r ≤ x) (hr' : ∀ x, r' ≤ x)
    (hu : r ⋖ u) (hv : r ⋖ v) (hu' : r' ⋖ u') (hv' : r' ⋖ v')
    (hne : u ≠ v) (hne' : u' ≠ v')
    (hchildren : ∀ c, r ⋖ c → c = u ∨ c = v)
    (hchildren' : ∀ c, r' ⋖ c → c = u' ∨ c = v')
    (label : V ≃ Fin (Fintype.card V)) (label' : W ≃ Fin (Fintype.card W))
    (a : Ici u ≃ Fin (Fintype.card (Ici u))) (b : Ici v ≃ Fin (Fintype.card (Ici v)))
    (a' : Ici u' ≃ Fin (Fintype.card (Ici u'))) (b' : Ici v' ≃ Fin (Fintype.card (Ici v')))
    (ha : ∀ x y, a x < a y ↔ label x.1 < label y.1)
    (hb : ∀ x y, b x < b y ↔ label x.1 < label y.1)
    (ha' : ∀ x y, a' x < a' y ↔ label' x.1 < label' y.1)
    (hb' : ∀ x y, b' x < b' y ↔ label' x.1 < label' y.1)
    (hmA : strictMark label r u = strictMark label' r' u')
    (hmB : strictMark label r v = strictMark label' r' v')
    (hisoA : MarkedIso a a') (hisoB : MarkedIso b b') : MarkedIso label label' := by
  classical
  obtain ⟨eA,hA⟩ := hisoA
  obtain ⟨eB,hB⟩ := hisoB
  let p := Equiv.ofBijective (rootBranchMap r u v)
    (rootBranchMap_bijective hG hr hu hv hne hchildren)
  let q := Equiv.ofBijective (rootBranchMap r' u' v')
    (rootBranchMap_bijective hG' hr' hu' hv' hne' hchildren')
  let branchEquiv := Equiv.optionCongr (Equiv.sumCongr eA.toEquiv eB.toEquiv)
  let e := p.symm.trans (branchEquiv.trans q)
  have root_image : e r = r' := by
    change q (branchEquiv (p.symm (p none))) = r'
    rw [p.symm_apply_apply]
    rfl
  have left_image (x : Ici u) : e x.val = (eA x).val := by
    change q (branchEquiv (p.symm (p (some (Sum.inl x))))) = _
    rw [p.symm_apply_apply]
    rfl
  have right_image (x : Ici v) : e x.val = (eB x).val := by
    change q (branchEquiv (p.symm (p (some (Sum.inr x))))) = _
    rw [p.symm_apply_apply]
    rfl
  have respects (x y : V) : e x ≤ e y ↔ x ≤ y := by
    rcases p.surjective x with ⟨x,rfl⟩
    rcases p.surjective y with ⟨y,rfl⟩
    rcases x with _ | (x | x) <;> rcases y with _ | (y | y)
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (root_image.symm ▸ hr' (e y.val)) (hr _)
    · exact iff_of_true (root_image.symm ▸ hr' (e y.val)) (hr _)
    · change e x.val ≤ e r ↔ x.val ≤ r
      rw [left_image,root_image]
      exact iff_of_false (child_not_le_root hu' (eA x)) (child_not_le_root hu x)
    · change e x.val ≤ e y.val ↔ x.val ≤ y.val
      rw [left_image,left_image]
      exact eA.le_iff_le
    · change e x.val ≤ e y.val ↔ x.val ≤ y.val
      rw [left_image,right_image]
      exact iff_of_false (branch_incomparable hG' hu' hv' hne' (eA x) (eB y)).1
        (branch_incomparable hG hu hv hne x y).1
    · change e x.val ≤ e r ↔ x.val ≤ r
      rw [right_image,root_image]
      exact iff_of_false (child_not_le_root hv' (eB x)) (child_not_le_root hv x)
    · change e x.val ≤ e y.val ↔ x.val ≤ y.val
      rw [right_image,left_image]
      exact iff_of_false (branch_incomparable hG' hu' hv' hne' (eA y) (eB x)).2
        (branch_incomparable hG hu hv hne y x).2
    · change e x.val ≤ e y.val ↔ x.val ≤ y.val
      rw [right_image,right_image]
      exact eB.le_iff_le
  refine ⟨⟨e,fun {x y} => respects x y⟩,?_⟩
  intro x y hxy
  change label y < label x ↔ label' (e y) < label' (e x)
  rcases root_branches_cover hr hchildren x with hx | hx | hx
  · rw [hx] at hxy
    rcases hchildren y hxy with hy | hy
    · have image : e u = u' := (left_image ⟨u,le_rfl⟩).trans
        (congrArg Subtype.val (upperMin_image eA))
      rw [hx,hy,root_image,image]
      exact (strictMark_eq_iff label label' r u r' u').mp hmA
    · have image : e v = v' := (right_image ⟨v,le_rfl⟩).trans
        (congrArg Subtype.val (upperMin_image eB))
      rw [hx,hy,root_image,image]
      exact (strictMark_eq_iff label label' r v r' v').mp hmB
  · let x₁ : Ici u := ⟨x,hx⟩
    let y₁ : Ici u := ⟨y,hx.trans hxy.le⟩
    change label y₁.val < label x₁.val ↔ label' (e y₁.val) < label' (e x₁.val)
    rw [left_image,left_image,← ha,← ha']
    exact hA x₁ y₁ (covBy_upper_iff.mpr hxy)
  · let x₁ : Ici v := ⟨x,hx⟩
    let y₁ : Ici v := ⟨y,hx.trans hxy.le⟩
    change label y₁.val < label x₁.val ↔ label' (e y₁.val) < label' (e x₁.val)
    rw [right_image,right_image,← hb,← hb']
    exact hB x₁ y₁ (covBy_upper_iff.mpr hxy)

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Set

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V W : Type} [Fintype V] [Fintype W] [PartialOrder V] [PartialOrder W]

private theorem tree_size_eq_of_enumerator_eq
    (label : V ≃ Fin (Fintype.card V)) (label' : W ≃ Fin (Fintype.card W))
    (h : enumerator label = enumerator label') : Fintype.card V = Fintype.card W := by
  rw [← sizeBound_of_homogeneous (enumerator_nonzero label) (partitionSeries_homogeneous label),
    ← sizeBound_of_homogeneous (enumerator_nonzero label') (partitionSeries_homogeneous label'),h]

private theorem singleton_marked_iso (label : V ≃ Fin (Fintype.card V))
    (label' : W ≃ Fin (Fintype.card W)) (h : Fintype.card V = 1)
    (h' : Fintype.card W = 1) : MarkedIso label label' := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h
  obtain ⟨u'⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h'
  let : Unique V := u
  let : Unique W := u'
  refine ⟨⟨Equiv.ofUnique V W,fun {x y} => ?_⟩,?_⟩
  · exact iff_of_true (Subsingleton.elim _ _).le (Subsingleton.elim _ _).le
  · intro a b hab
    exact False.elim (hab.lt.ne (Subsingleton.elim _ _))

noncomputable def reconstructibleChild {T : Type} [Fintype T] [PartialOrder T]
    (tree : BinaryRooted T) (label : T ≃ Fin (Fintype.card T))
    (strict : Bool) : ReconstructibleChild where
  weakStrict := strict
  series := enumerator label
  size := Fintype.card T
  positive := by
    obtain ⟨r,_⟩ := tree.2.1
    let : Nonempty T := ⟨r⟩
    exact Fintype.card_pos
  homogeneous := partitionSeries_homogeneous label
  irreducible := binary_enumerator_irreducible tree label

private theorem marked_iso_of_equal_aux (n : ℕ) :
    ∀ (P Q : Type) [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q],
      Fintype.card P = n → BinaryRooted P → BinaryRooted Q →
      ∀ (ω : P ≃ Fin (Fintype.card P)) (η : Q ≃ Fin (Fintype.card Q)),
        enumerator ω = enumerator η → MarkedIso ω η := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P Q _ _ _ _ hn HP HQ ω η heq
    have hcard := tree_size_eq_of_enumerator_eq ω η heq
    by_cases hone : Fintype.card P = 1
    · exact singleton_marked_iso ω η hone (hcard.symm.trans hone)
    obtain ⟨r,hrmin,hruniq⟩ := HP.2.1
    obtain ⟨s,hsmin,hsuniq⟩ := HQ.2.1
    have hr := unique_minimum_is_least hrmin hruniq
    have hs := unique_minimum_is_least hsmin hsuniq
    have twoP : Nat.card {x : P // r ⋖ x} = 2 := by
      rcases HP.2.2 r with h | h
      · exact False.elim (hone (Fintype.card_eq_one_iff.mpr ⟨r,isSingleton_if_no_children hr h⟩))
      · exact h
    have twoQ : Nat.card {x : Q // s ⋖ x} = 2 := by
      rcases HQ.2.2 s with h | h
      · exact False.elim (hone (hcard.trans
          (Fintype.card_eq_one_iff.mpr ⟨s,isSingleton_if_no_children hs h⟩)))
      · exact h
    obtain ⟨u,v,hu,hv,huv,hchildren⟩ := two_children_cover_all twoP
    obtain ⟨w,z,hw,hz,hwz,hchildren'⟩ := two_children_cover_all twoQ
    let : Fintype (Ici u) := Fintype.ofFinite _
    let : Fintype (Ici v) := Fintype.ofFinite _
    let : Fintype (Ici w) := Fintype.ofFinite _
    let : Fintype (Ici z) := Fintype.ofFinite _
    obtain ⟨a,ha⟩ := exists_ordered_renumbering (fun x : Ici u => ω x.1)
      (ω.injective.comp Subtype.val_injective)
    obtain ⟨b,hb⟩ := exists_ordered_renumbering (fun x : Ici v => ω x.1)
      (ω.injective.comp Subtype.val_injective)
    obtain ⟨c,hc⟩ := exists_ordered_renumbering (fun x : Ici w => η x.1)
      (η.injective.comp Subtype.val_injective)
    obtain ⟨d,hd⟩ := exists_ordered_renumbering (fun x : Ici z => η x.1)
      (η.injective.comp Subtype.val_injective)
    have hsmallU := (card_upper_less hu.lt).trans_eq hn
    have hsmallV := (card_upper_less hv.lt).trans_eq hn
    let A := reconstructibleChild (HP.upper u) a (strictMark ω r u)
    let B := reconstructibleChild (HP.upper v) b (strictMark ω r v)
    let C := reconstructibleChild (HQ.upper w) c (strictMark η s w)
    let D := reconstructibleChild (HQ.upper z) d (strictMark η s z)
    have hP := firstDifference_of_prepend_eq
      (enumerator_of_root_branches HP.1.isAcyclic hr hu hv huv hchildren ω a b ha hb)
    have hQ := firstDifference_of_prepend_eq
      (enumerator_of_root_branches HQ.1.isAcyclic hs hw hz hwz hchildren' η c d hc hd)
    have hprod : A.factor * B.factor = C.factor * D.factor := by
      rw [← show firstDifference (enumerator ω) = A.factor * B.factor from hP,
        heq]
      exact hQ
    rcases recover_two_marked_factors A B C D hprod with ⟨⟨hAC,hac⟩,hBD,hbd⟩ | ⟨⟨hAD,had⟩,hBC,hbc⟩
    · exact glue_marked_orders HP.1.isAcyclic HQ.1.isAcyclic hr hs
        hu hv hw hz huv hwz hchildren hchildren' ω η a b c d ha hb hc hd hAC hBD
        (ih _ hsmallU (Ici u) (Ici w) rfl (HP.upper u) (HQ.upper w) a c
          (enumerators_eq_of_associated a c hac))
        (ih _ hsmallV (Ici v) (Ici z) rfl (HP.upper v) (HQ.upper z) b d
          (enumerators_eq_of_associated b d hbd))
    · exact glue_marked_orders HP.1.isAcyclic HQ.1.isAcyclic hr hs
        hu hv hz hw huv hwz.symm hchildren (fun x hx => (hchildren' x hx).symm)
        ω η a b d c ha hb hd hc hAD hBC
        (ih _ hsmallU (Ici u) (Ici z) rfl (HP.upper u) (HQ.upper z) a d
          (enumerators_eq_of_associated a d had))
        (ih _ hsmallV (Ici v) (Ici w) rfl (HP.upper v) (HQ.upper w) b c
          (enumerators_eq_of_associated b c hbc))

theorem marked_iso_of_equal (HP : BinaryRooted V) (HQ : BinaryRooted W)
    (ω : V ≃ Fin (Fintype.card V)) (η : W ≃ Fin (Fintype.card W))
    (h : enumerator ω = enumerator η) : MarkedIso ω η :=
  marked_iso_of_equal_aux (Fintype.card V) V W rfl HP HQ ω η h

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
