/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Disjoint rooted choices preserve size and satisfy two child recurrences. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest
import Mathlib.Algebra.Polynomial.Coeff

import Batteries.Tactic.OpenPrivate

namespace D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic

open private depth Child Descendant descendant_depth_le siblings_descendants_disjoint ParentClosed.ancestor_mem
  from D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest

section

/-! ### Counting by disjoint union -/

open Polynomial
open scoped BigOperators

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- Count labeled selections by cardinality. -/
private noncomputable def enumerator (F : Finset (Finset V)) : ℕ[X] :=
  ∑ S ∈ F, X ^ S.card

private theorem enumerator_coeff (F : Finset (Finset V)) (k : ℕ) :
    (enumerator F).coeff k = (F.filter fun S => S.card = k).card := by
  rw [enumerator, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  simp [eq_comm]

private noncomputable def restrict (P : ι → Set V) (S : Finset V) (i : ι) : Finset V := by
  classical
  exact S.filter (· ∈ P i)

@[simp] private theorem mem_restrict (P : ι → Set V) (S : Finset V) (i : ι) (v : V) :
    v ∈ restrict P S i ↔ v ∈ S ∧ v ∈ P i := by
  classical
  simp [restrict]

private def pack (base : Finset V) (choice : ι → Finset V) : Finset V :=
  base ∪ Finset.univ.biUnion choice

@[simp] private theorem mem_pack (base : Finset V) (choice : ι → Finset V) (v : V) :
    v ∈ pack base choice ↔ v ∈ base ∨ ∃ i, v ∈ choice i := by
  simp [pack]

private noncomputable def packedFamily (base : Finset V) (F : ι → Finset (Finset V)) :
    Finset (Finset V) := by
  classical
  exact (Fintype.piFinset F).image (pack base)

private theorem mem_packedFamily {base : Finset V} {F : ι → Finset (Finset V)} {S : Finset V} :
    S ∈ packedFamily base F ↔
      ∃ choice : ι → Finset V, (∀ i, choice i ∈ F i) ∧ pack base choice = S := by
  classical
  simp [packedFamily, Fintype.mem_piFinset]

private theorem restrict_pack {P : ι → Set V} {base : Finset V} {choice : ι → Finset V}
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hbase : ∀ (i : ι) (v : V), v ∈ base → v ∉ P i)
    (hs : ∀ i, (choice i : Set V) ⊆ P i) (i : ι) :
    restrict P (pack base choice) i = choice i := by
  classical
  ext v
  rw [mem_restrict, mem_pack]
  constructor
  · rintro ⟨h | ⟨j, hj⟩, hv⟩
    · exact (hbase i v h hv).elim
    · by_cases he : i = j
      · simpa [he] using hj
      · exact (Set.disjoint_left.mp (hdisj he) hv (hs j hj)).elim
  · intro hv
    exact ⟨Or.inr ⟨i, hv⟩, hs i hv⟩

private theorem pack_restrict {P : ι → Set V} {base S : Finset V}
    (hbase : base ⊆ S) (hcover : ∀ v ∈ S, v ∈ base ∨ ∃ i, v ∈ P i) :
    pack base (restrict P S) = S := by
  classical
  ext v
  rw [mem_pack]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact hbase h
    · exact ((mem_restrict _ _ _ _).mp hi).1
  · intro hv
    rcases hcover v hv with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, (mem_restrict _ _ _ _).mpr ⟨hv, hi⟩⟩

private theorem mem_packedFamily_iff_restrict {P : ι → Set V} {base : Finset V}
    {F : ι → Finset (Finset V)} {S : Finset V}
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hbase : ∀ (i : ι) (v : V), v ∈ base → v ∉ P i)
    (hs : ∀ i T, T ∈ F i → (T : Set V) ⊆ P i) :
    S ∈ packedFamily base F ↔
      base ⊆ S ∧ (∀ v ∈ S, v ∈ base ∨ ∃ i, v ∈ P i) ∧
        ∀ i, restrict P S i ∈ F i := by
  rw [mem_packedFamily]
  constructor
  · rintro ⟨choice, hchoice, rfl⟩
    refine ⟨fun v hv => (mem_pack _ _ _).mpr (Or.inl hv), ?_, ?_⟩
    · intro v hv
      rcases (mem_pack _ _ _).mp hv with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, hs i _ (hchoice i) hi⟩
    · intro i
      rw [restrict_pack hdisj hbase (fun i => hs i _ (hchoice i))]
      exact hchoice i
  · rintro ⟨hb, hc, hmem⟩
    exact ⟨restrict P S, hmem, pack_restrict hb hc⟩

/-- Packing disjoint labelled choices preserves the sum of their cardinalities. -/
private theorem card_pack {P : ι → Set V} {base : Finset V} {choice : ι → Finset V}
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hbase : ∀ (i : ι) (v : V), v ∈ base → v ∉ P i)
    (hs : ∀ i, (choice i : Set V) ⊆ P i) :
    (pack base choice).card = base.card + ∑ i, (choice i).card := by
  classical
  have hb : Disjoint base (Finset.univ.biUnion choice) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv'
    exact hbase i v hv (hs i hi)
  unfold pack
  rw [Finset.card_union_of_disjoint hb, Finset.card_biUnion]
  intro i _ j _ hij
  change Disjoint (choice i) (choice j)
  rw [Finset.disjoint_left]
  exact fun v hi hj => Set.disjoint_left.mp (hdisj hij) (hs i hi) (hs j hj)

private theorem enumerator_packedFamily {P : ι → Set V} {base : Finset V}
    {F : ι → Finset (Finset V)}
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hbase : ∀ (i : ι) (v : V), v ∈ base → v ∉ P i)
    (hs : ∀ i T, T ∈ F i → (T : Set V) ⊆ P i) :
    enumerator (packedFamily base F) = X ^ base.card * ∏ i, enumerator (F i) := by
  classical
  have hsub (choice : ι → Finset V) (h : choice ∈ Fintype.piFinset F) (i : ι) :
      (choice i : Set V) ⊆ P i := hs i _ (Fintype.mem_piFinset.mp h i)
  have hinj : Set.InjOn (pack base) (Fintype.piFinset F : Set (ι → Finset V)) := by
    intro x hx y hy he
    funext i
    have h := congrArg (fun S => restrict P S i) he
    simpa only [restrict_pack hdisj hbase (hsub x hx),
      restrict_pack hdisj hbase (hsub y hy)] using h
  simp only [enumerator, packedFamily]
  rw [Finset.sum_image hinj, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [card_pack hdisj hbase (hsub x hx), pow_add, Finset.prod_pow_eq_pow_sum]

end

section

/-! ### Labelled choices at a rooted vertex -/

open Polynomial
open Relation (ReflTransGen)
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}

/-- Every vertex below w has at most one child. In particular a leaf satisfies this condition. -/
private def UnaryBelow (c : G.Walk a a) (hG : G.Connected) (w : V) : Prop :=
  ∀ ⦃u x y : V⦄, Descendant c hG w u → Child c hG u x → Child c hG u y → x = y

/-- Rooted selected sets, with the forcing restriction at every descendant. -/
private def RootedValid (c : G.Walk a a) (hG : G.Connected) (w : V) (S : Finset V) : Prop :=
  w ∈ S ∧ (∀ v ∈ S, Descendant c hG w v) ∧
  (∀ ⦃u v : V⦄, Descendant c hG w u → Child c hG u v → v ∈ S → u ∈ S) ∧
  ∀ ⦃u x y : V⦄, Descendant c hG w u →
    Child c hG u x → x ∉ S → Child c hG u y → y ∉ S → x = y

private theorem RootedValid.ancestor_mem {w u v : V} {S : Finset V}
    (hS : RootedValid c hG w S) (hwu : Descendant c hG w u)
    (huv : Descendant c hG u v) (hv : v ∈ S) : u ∈ S := by
  induction huv with
  | refl => exact hv
  | tail hpre he ih => exact ih (hS.2.2.1 (hwu.trans hpre) he hv)

private def childCone (w : V) (i : {v : V // Child c hG w v}) : Set V :=
  {v | Descendant c hG i.val v}

noncomputable instance childFintype [Fintype V] (w : V) :
    Fintype {v : V // Child c hG w v} := Fintype.ofFinite _

private theorem childCone_pairwise (hc : UniqueCycle c) (w : V) :
    Pairwise (fun i j => Disjoint (childCone (c := c) (hG := hG) w i) (childCone w j)) := by
  intro i j h
  rw [Set.disjoint_left]
  exact fun _ hx hy => siblings_descendants_disjoint hc i.property j.property
    (fun e => h (Subtype.ext e)) hx hy

private theorem not_mem_own_childCone (w : V) (i : {v : V // Child c hG w v}) :
    w ∉ childCone w i := by
  intro h
  have hd := descendant_depth_le h
  have he := i.property.2
  omega

private theorem childCone_mem_iff {w v : V} :
    Descendant c hG w v ↔ v = w ∨ ∃ i : {x : V // Child c hG w x}, v ∈ childCone w i := by
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with e | ⟨x, hx, h⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨⟨x, hx⟩, h⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ReflTransGen.refl
    · exact ReflTransGen.head i.property hi

private theorem RootedValid.restrict_child {w : V} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : RootedValid c hG w S) (i : {v : V // Child c hG w v}) (hi : i.val ∈ S) :
    RootedValid c hG i.val (restrict (childCone w) S i) := by
  refine ⟨(mem_restrict _ _ _ _).mpr ⟨hi, ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro v hv
    exact ((mem_restrict _ _ _ _).mp hv).2
  · intro u v hu huv hv
    exact (mem_restrict _ _ _ _).mpr
      ⟨hS.2.2.1 (ReflTransGen.head i.property hu) huv ((mem_restrict _ _ _ _).mp hv).1, hu⟩
  · intro u x y hu hx hxW hy hyW
    apply hS.2.2.2 (ReflTransGen.head i.property hu) hx _ hy _
    · exact fun h => hxW ((mem_restrict _ _ _ _).mpr ⟨h, hu.tail hx⟩)
    · exact fun h => hyW ((mem_restrict _ _ _ _).mpr ⟨h, hu.tail hy⟩)

private theorem RootedValid.omitted_child {w : V} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : RootedValid c hG w S) (i : {v : V // Child c hG w v}) (hi : i.val ∉ S) :
    restrict (childCone w) S i = ∅ ∧ UnaryBelow c hG i.val := by
  have hn (v : V) (h : Descendant c hG i.val v) : v ∉ S :=
    fun hv => hi (hS.ancestor_mem (ReflTransGen.single i.property) h hv)
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, ?_⟩
  · intro v hv
    obtain ⟨h, hd⟩ := (mem_restrict _ _ _ _).mp hv
    exact hn v hd h
  · intro u x y hu hx hy
    exact hS.2.2.2 (ReflTransGen.head i.property hu) hx (hn _ (hu.tail hx)) hy (hn _ (hu.tail hy))

/-- The summation indices remember which labeled child is omitted. -/
private def OmitAllowed (w : V) (omitted : Option {v : V // Child c hG w v}) : Prop :=
  match omitted with
  | none => True
  | some i => UnaryBelow c hG i.val

private noncomputable def validFamily [Fintype V] [DecidableEq V] (c : G.Walk a a) (hG : G.Connected)
    (w : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (RootedValid c hG w)

@[simp] private theorem mem_validFamily [Fintype V] [DecidableEq V] {w : V} {S : Finset V} :
    S ∈ validFamily c hG w ↔ RootedValid c hG w S := by
  classical
  simp [validFamily]

/-- Elementary choices at the children for one fixed omitted-child state. -/
private noncomputable def childChoices [Fintype V] [DecidableEq V] (w : V)
    (omitted : Option {v : V // Child c hG w v}) (i : {v : V // Child c hG w v}) :
    Finset (Finset V) := by
  classical
  exact if some i = omitted then {∅} else validFamily c hG i.val

private theorem childChoices_support [Fintype V] [DecidableEq V] {w : V}
    (omitted : Option {v : V // Child c hG w v}) (i : {v : V // Child c hG w v})
    (T : Finset V) (hT : T ∈ childChoices w omitted i) :
    (T : Set V) ⊆ childCone w i := by
  classical
  by_cases ho : some i = omitted
  · simp [childChoices, ho] at hT
    simp [hT]
  · have h : RootedValid c hG i.val T := by simpa [childChoices, ho] using hT
    exact h.2.1

private noncomputable def stateFamily [Fintype V] [DecidableEq V] (w : V)
    (omitted : Option {v : V // Child c hG w v}) : Finset (Finset V) :=
  packedFamily {w} (childChoices w omitted)

private theorem mem_stateFamily_iff [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) {w : V} {omitted : Option {v : V // Child c hG w v}}
    (ho : OmitAllowed w omitted) {S : Finset V} :
    S ∈ stateFamily w omitted ↔ RootedValid c hG w S ∧
      ∀ i : {v : V // Child c hG w v}, i.val ∈ S ↔ some i ≠ omitted := by
  classical
  have hb : ∀ (i : {v : V // Child c hG w v}) (v : V), v ∈ ({w} : Finset V) → v ∉ childCone w i := by
    intro i v hv
    exact (Finset.mem_singleton.mp hv).symm ▸ not_mem_own_childCone w i
  unfold stateFamily
  rw [mem_packedFamily_iff_restrict (childCone_pairwise hc w) hb (childChoices_support omitted)]
  simp only [Finset.singleton_subset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hcover, hchildren⟩
    have members (i : {v : V // Child c hG w v}) : i.val ∈ S ↔ some i ≠ omitted := by
      by_cases he : some i = omitted
      · have hr : restrict (childCone w) S i = ∅ := by simpa [childChoices, he] using hchildren i
        have hn : i.val ∉ S := fun h =>
          Finset.notMem_empty _ (hr ▸ (mem_restrict _ _ _ _).mpr ⟨h, ReflTransGen.refl⟩)
        simp [he, hn]
      · have hV : RootedValid c hG i.val (restrict (childCone w) S i) := by
          simpa [childChoices, he] using hchildren i
        exact iff_of_true ((mem_restrict _ _ _ _).mp hV.1).1 he
    have chosen (i : {v : V // Child c hG w v}) (hi : some i ≠ omitted) :
        RootedValid c hG i.val (restrict (childCone w) S i) := by
      simpa [childChoices, hi] using hchildren i
    have omittedUnary (i : {v : V // Child c hG w v}) (hi : some i = omitted) :
        UnaryBelow c hG i.val := by simpa [← hi, OmitAllowed] using ho
    have omittedEmpty (i : {v : V // Child c hG w v}) (hi : some i = omitted) :
        restrict (childCone w) S i = ∅ := by simpa [childChoices, hi] using hchildren i
    refine ⟨⟨hw, fun v hv => childCone_mem_iff.mpr (hcover v hv), ?_, ?_⟩, members⟩
    · intro u v hu huv hv
      rcases childCone_mem_iff.mp hu with rfl | ⟨i, hi⟩
      · exact hw
      · have hrv : v ∈ restrict (childCone w) S i := (mem_restrict _ _ _ _).mpr ⟨hv, hi.tail huv⟩
        by_cases hio : some i = omitted
        · rw [omittedEmpty i hio] at hrv
          exact (Finset.notMem_empty v hrv).elim
        · exact ((mem_restrict _ _ _ _).mp ((chosen i hio).2.2.1 hi huv hrv)).1
    · intro u x y hu hx hxW hy hyW
      rcases childCone_mem_iff.mp hu with he | ⟨i, hi⟩
      · subst u
        have h₁ : some (⟨x, hx⟩ : {v : V // Child c hG w v}) = omitted :=
          not_not.mp (mt (members ⟨x, hx⟩).mpr hxW)
        have h₂ : some (⟨y, hy⟩ : {v : V // Child c hG w v}) = omitted :=
          not_not.mp (mt (members ⟨y, hy⟩).mpr hyW)
        exact congrArg Subtype.val (Option.some.inj (h₁.trans h₂.symm))
      · by_cases hio : some i = omitted
        · exact omittedUnary i hio hi hx hy
        · exact (chosen i hio).2.2.2 hi hx
            (fun h => hxW ((mem_restrict _ _ _ _).mp h).1) hy
            (fun h => hyW ((mem_restrict _ _ _ _).mp h).1)
  · rintro ⟨hV, hcases⟩
    refine ⟨hV.1, fun v hv => childCone_mem_iff.mp (hV.2.1 v hv), ?_⟩
    intro i
    by_cases he : some i = omitted
    · have hi : i.val ∉ S := fun h => (hcases i).mp h he
      simpa [childChoices, he] using (hV.omitted_child i hi).1
    · simpa [childChoices, he] using hV.restrict_child i ((hcases i).mpr he)

/-- State zero contains every child. State one omits one child with a path underneath it. -/
private noncomputable def rootStateFamily [Fintype V] [DecidableEq V] (c : G.Walk a a)
    (hG : G.Connected) (w : V) (flag : Bool) : Finset (Finset V) := by
  classical
  exact (validFamily c hG w).filter fun S =>
    ((∃ v, Child c hG w v ∧ v ∉ S) ↔ flag = true)

@[simp] private theorem mem_rootStateFamily [Fintype V] [DecidableEq V]
    {w : V} {flag : Bool} {S : Finset V} :
    S ∈ rootStateFamily c hG w flag ↔ RootedValid c hG w S ∧
      ((∃ v, Child c hG w v ∧ v ∉ S) ↔ flag = true) := by
  classical
  simp [rootStateFamily]

private noncomputable def rootStatePolynomial [Fintype V] [DecidableEq V] (c : G.Walk a a)
    (hG : G.Connected) (w : V) (flag : Bool) : ℕ[X] :=
  enumerator (rootStateFamily c hG w flag)

private noncomputable def rootPolynomial [Fintype V] [DecidableEq V] (c : G.Walk a a)
    (hG : G.Connected) (w : V) : ℕ[X] :=
  enumerator (validFamily c hG w)

private theorem rootPolynomial_add [Fintype V] [DecidableEq V] (w : V) :
    rootPolynomial c hG w = rootStatePolynomial c hG w false + rootStatePolynomial c hG w true := by
  classical
  have he : validFamily c hG w = rootStateFamily c hG w false ∪ rootStateFamily c hG w true := by
    ext S
    simp only [Finset.mem_union, mem_validFamily, mem_rootStateFamily, Bool.false_eq_true,
      iff_false, iff_true]
    tauto
  have hd : Disjoint (rootStateFamily c hG w false) (rootStateFamily c hG w true) := by
    rw [Finset.disjoint_left]
    simp only [mem_rootStateFamily, Bool.false_eq_true, iff_false, iff_true]
    intro S h₁ h₂
    exact h₁.2 h₂.2
  simp only [rootPolynomial, rootStatePolynomial, enumerator, he, Finset.sum_union hd]

private theorem rootState_zero [Fintype V] [DecidableEq V] (hc : UniqueCycle c) (w : V) :
    rootStatePolynomial c hG w false =
      X * ∏ i : {v : V // Child c hG w v}, rootPolynomial c hG i.val := by
  classical
  have he : rootStateFamily c hG w false = stateFamily (c := c) (hG := hG) w none := by
    ext S
    rw [mem_rootStateFamily, mem_stateFamily_iff hc (show OmitAllowed (c := c) (hG := hG) w none from trivial)]
    simp only [Bool.false_eq_true, iff_false]
    constructor
    · rintro ⟨hV, h⟩
      refine ⟨hV, fun i => ⟨fun _ => Option.some_ne_none _, fun _ => ?_⟩⟩
      by_contra hn
      exact h ⟨i.val, i.property, hn⟩
    · rintro ⟨hV, h⟩
      refine ⟨hV, ?_⟩
      rintro ⟨v, hv, hv'⟩
      exact hv' ((h ⟨v, hv⟩).mpr (Option.some_ne_none _))
  rw [rootStatePolynomial, he, stateFamily,
    enumerator_packedFamily (childCone_pairwise hc w)
      (fun i v hm => by
        exact (Finset.mem_singleton.mp hm).symm ▸ not_mem_own_childCone w i)
      (childChoices_support (c := c) (hG := hG) none)]
  simp [childChoices, rootPolynomial]

private noncomputable def pathChildren [Fintype V] (w : V) : Finset {v : V // Child c hG w v} := by
  classical
  exact Finset.univ.filter (fun i => UnaryBelow c hG i.val)

private theorem rootState_one [Fintype V] [DecidableEq V] (hc : UniqueCycle c) (w : V) :
    rootStatePolynomial c hG w true =
      X * ∑ i ∈ pathChildren w,
        ∏ j ∈ (Finset.univ.erase i : Finset {v : V // Child c hG w v}),
          rootPolynomial c hG j.val := by
  classical
  have hallowed (i : {v : V // Child c hG w v}) :
      i ∈ pathChildren w ↔ OmitAllowed w (some i) := by simp [pathChildren, OmitAllowed]
  have he : rootStateFamily c hG w true =
      (pathChildren (c := c) (hG := hG) w).biUnion (fun i => stateFamily w (some i)) := by
    ext S
    rw [mem_rootStateFamily, Finset.mem_biUnion]
    simp only [iff_true]
    constructor
    · rintro ⟨hV, v, hv, hvW⟩
      let i : {v : V // Child c hG w v} := ⟨v, hv⟩
      have hi : OmitAllowed w (some i) := (hV.omitted_child i hvW).2
      refine ⟨i, (hallowed i).mpr hi, (mem_stateFamily_iff hc hi).mpr ⟨hV, ?_⟩⟩
      intro j
      constructor
      · intro hj he
        have hej : j.val = v := congrArg Subtype.val (Option.some.inj he)
        exact hvW (hej ▸ hj)
      · intro hne
        by_contra hj
        exact hne (congrArg some (Subtype.ext (hV.2.2.2 ReflTransGen.refl j.property hj hv hvW)))
    · rintro ⟨i, hi, hS⟩
      obtain ⟨hV, h⟩ := (mem_stateFamily_iff hc ((hallowed i).mp hi)).mp hS
      exact ⟨hV, i.val, i.property, fun hm => (h i).mp hm rfl⟩
  have hd : (↑(pathChildren (c := c) (hG := hG) w) : Set {v : V // Child c hG w v}).PairwiseDisjoint
      (fun i => stateFamily w (some i)) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    have h₁ := ((mem_stateFamily_iff hc ((hallowed i).mp hi)).mp hSi).2 i
    have h₂ := ((mem_stateFamily_iff hc ((hallowed j).mp hj)).mp hSj).2 i
    exact (h₁.mp (h₂.mpr (fun e => hne (Option.some.inj e)))) rfl
  rw [rootStatePolynomial, he, enumerator, Finset.sum_biUnion hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  change enumerator (stateFamily w (some i)) = _
  rw [stateFamily, enumerator_packedFamily (childCone_pairwise hc w)
    (fun j v hm => by
      exact (Finset.mem_singleton.mp hm).symm ▸ not_mem_own_childCone w j)
    (childChoices_support (some i))]
  simp only [Finset.card_singleton, pow_one]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hOne : enumerator (childChoices w (some i) i) = 1 := by simp [childChoices, enumerator]
  rw [hOne, mul_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [childChoices, hne, rootPolynomial]

private theorem leaf_states [Fintype V] [DecidableEq V] (hc : UniqueCycle c) (w : V)
    (hw : ∀ v, ¬ Child c hG w v) :
    rootStatePolynomial c hG w false = X ∧ rootStatePolynomial c hG w true = 0 := by
  classical
  let : IsEmpty {v : V // Child c hG w v} := ⟨fun i => hw i.val i.property⟩
  rw [rootState_zero hc, rootState_one hc]
  simp [pathChildren]

end

section

/-! ### Evaluating the child recurrences -/

open SimpleGraph Polynomial
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}
variable [Fintype V] [DecidableEq V]

/-- The two bottom-up rules applied to a family of child polynomials. -/
private noncomputable def rootStep (c : G.Walk a a) (hG : G.Connected) (P : V → ℕ[X]) (w : V) :
    Bool → ℕ[X]
  | false => X * ∏ i : {v : V // Child c hG w v}, P i.val
  | true => X * ∑ i ∈ pathChildren (c := c) (hG := hG) w,
      ∏ j ∈ (Finset.univ.erase i : Finset {v : V // Child c hG w v}), P j.val

private theorem rootStep_congr (w : V) {P Q : V → ℕ[X]}
    (h : ∀ u, Child c hG w u → P u = Q u) (flag : Bool) :
    rootStep c hG P w flag = rootStep c hG Q w flag := by
  cases flag with
  | false =>
    simp only [rootStep]
    apply congrArg (fun p : ℕ[X] => X * p)
    refine Finset.prod_congr rfl ?_
    intro i hi
    exact h i.val i.property
  | true =>
    simp only [rootStep]
    apply congrArg (fun p : ℕ[X] => X * p)
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.prod_congr rfl ?_
    intro j hj
    exact h j.val j.property

private noncomputable def remainingDepth (c : G.Walk a a) (hG : G.Connected) (w : V) : ℕ :=
  Finset.univ.sup (depth c hG) - depth c hG w

private theorem remainingDepth_child {u v : V} (h : Child c hG u v) :
    remainingDepth c hG v < remainingDepth c hG u := by
  have htop : depth c hG v ≤ Finset.univ.sup (depth c hG) :=
    Finset.le_sup (f := depth c hG) (Finset.mem_univ v)
  have hd := h.2
  unfold remainingDepth
  omega

private noncomputable def rootRounds (c : G.Walk a a) (hG : G.Connected) :
    ℕ → V → ℕ[X]
  | 0 => fun _ => 0
  | n+1 => fun w =>
    rootStep c hG (rootRounds c hG n) w false + rootStep c hG (rootRounds c hG n) w true

private theorem rootRounds_eq (hc : UniqueCycle c) (n : ℕ) (w : V)
    (hn : remainingDepth c hG w < n) : rootRounds c hG n w = rootPolynomial c hG w := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    have he (u : V) (hu : Child c hG w u) :
        rootRounds c hG n u = rootPolynomial c hG u := by
      have hr := remainingDepth_child hu
      exact ih u (by omega)
    simp only [rootRounds]
    rw [rootStep_congr w he false, rootStep_congr w he true, rootPolynomial_add w,
      rootState_zero hc, rootState_one hc]
    rfl

/-- The bottom-up value at a vertex, after sufficiently many child-first evaluations. -/
noncomputable def computedRoot (c : G.Walk a a) (hG : G.Connected) (w : V) : ℕ[X] :=
  rootRounds c hG (remainingDepth c hG w + 1) w

noncomputable def computedRootState (c : G.Walk a a) (hG : G.Connected) (w : V)
    (flag : Bool) : ℕ[X] :=
  rootStep c hG (computedRoot c hG) w flag

private theorem computedRoot_eq (hc : UniqueCycle c) (w : V) :
    computedRoot c hG w = rootPolynomial c hG w :=
  rootRounds_eq hc _ _ (by omega)

private theorem computedRootState_eq (hc : UniqueCycle c) (w : V) (flag : Bool) :
    computedRootState c hG w flag = rootStatePolynomial c hG w flag := by
  rw [computedRootState, rootStep_congr w (fun u _ => computedRoot_eq hc u) flag]
  cases flag
  · exact (rootState_zero hc w).symm
  · exact (rootState_one hc w).symm

end

end D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic
