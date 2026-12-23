/- GID: D5/S3/Combinatorics/GroupWords/NathansonProblem10
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupWords/NathansonProblem10
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Binary representation fibers and finite minimal supports for ordered products. -/

import Mathlib.Algebra.Free
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Minimal

/-!
# Ordered product intersections in semigroups

Nathanson, arXiv:2604.04781v3, Problem 10, asks for semigroups with infinite
representation fibers at all sufficiently large lengths and with only the full
positive product intersection spectrum among asymptotically strictly decreasing sequences.
The index `n` in this module represents the positive length `n + 1`.
-/

namespace D5.S3.Combinatorics.GroupWords.NathansonProblem10

open Set

set_option autoImplicit false

variable {S : Type*} [Semigroup S]

/-- Evaluate an ordered tuple of positive length without requiring an identity. -/
def orderedProd (n : ℕ) (v : Fin (n + 1) → S) : S :=
  FreeSemigroup.lift (id : S → S) ⟨v 0, List.ofFn (Fin.tail v)⟩

@[simp] theorem orderedProd_zero (v : Fin 1 → S) : orderedProd 0 v = v 0 := rfl

@[simp] theorem orderedProd_cons (n : ℕ) (a : S) (v : Fin (n + 1) → S) :
    orderedProd (n + 1) (Fin.cons a v) = a * orderedProd n v := by
  simpa [orderedProd, List.ofFn_succ, Fin.tail_def, FreeSemigroup.of] using
    (FreeSemigroup.lift_of_mul (f := id) a
      (⟨v 0, List.ofFn (Fin.tail v)⟩ : FreeSemigroup S))

/-- The ordered tuples of length `n + 1` in `A` with product `x`. -/
def repSet (A : Set S) (n : ℕ) (x : S) : Set (Fin (n + 1) → S) :=
  {v | (∀ i, v i ∈ A) ∧ orderedProd n v = x}

/-- The representation fiber as a type, retaining order and repetitions. -/
abbrev Rep (A : Set S) (n : ℕ) (x : S) :=
  ↥(repSet A n x)

/-- The set of products of exactly `n + 1` factors from `A`. -/
def hfold (A : Set S) (n : ℕ) : Set S :=
  {x | Nonempty (Rep A n x)}

private theorem hfold_mono {A B : Set S} (hAB : A ⊆ B) (n : ℕ) :
    hfold A n ⊆ hfold B n := by
  rintro x ⟨⟨v, hv, hprod⟩⟩
  exact ⟨⟨v, fun i => hAB (hv i), hprod⟩⟩

/-- The fiber of the ambient binary multiplication map over `x`. -/
abbrev BinaryFiber (x : S) := {p : S × S // p.1 * p.2 = x}

private def repTwoEquiv (x : S) : Rep univ 1 x ≃ BinaryFiber x :=
  (finTwoArrowEquiv S).subtypeEquiv fun v => by
    change ((∀ i, v i ∈ (univ : Set S)) ∧ orderedProd 1 v = x) ↔ v 0 * v 1 = x
    conv_lhs => rw [← Fin.cons_self_tail v, orderedProd_cons, orderedProd_zero]
    simp [Fin.tail_def]

/-- Split an ambient representation into its first factor, tail product and tail tuple. -/
def repSuccEquiv (n : ℕ) (x : S) :
    Rep univ (n + 1) x ≃ Σ p : BinaryFiber x, Rep univ n p.val.2 where
  toFun v :=
    ⟨⟨(v.val 0, orderedProd n (Fin.tail v.val)), by
        rw [← orderedProd_cons, Fin.cons_self_tail]
        exact v.property.2⟩,
      ⟨Fin.tail v.val, fun _ => mem_univ _, rfl⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.val.1 p.2.val, fun _ => mem_univ _, by
      rw [orderedProd_cons, p.2.property.2]
      exact p.1.property⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.val)
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨v, hv, hprod⟩⟩
    dsimp only at hprod
    subst b
    have htail : Fin.tail (Fin.cons (α := fun _ => S) a v) = v :=
      Fin.tail_cons (α := fun _ => S) a v
    have hhead : Fin.cons (α := fun _ => S) a v 0 = a := Fin.cons_zero (α := fun _ => S) a v
    apply Sigma.ext
    · apply Subtype.ext
      change (Fin.cons (α := fun _ => S) a v 0,
        orderedProd n (Fin.tail (Fin.cons (α := fun _ => S) a v))) = (a, orderedProd n v)
      rw [hhead, htail]
    · apply (Subtype.heq_iff_coe_eq ?_).mpr htail
      intro w
      change (_ ∧ orderedProd n w = orderedProd n (Fin.tail (Fin.cons (α := fun _ => S) a v))) ↔
        (_ ∧ orderedProd n w = orderedProd n v)
      rw [htail]

private theorem finite_rep_of_finite_binary (h : ∀ x : S, Finite (BinaryFiber x)) :
    ∀ n (x : S), Finite (Rep univ n x) := by
  intro n
  induction n with
  | zero =>
    intro x
    refine Finite.of_injective (fun _ : Rep univ 0 x => ()) ?_
    intro u v _
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact u.property.2.trans v.property.2.symm
  | succ n ih =>
    intro x
    have : Finite (BinaryFiber x) := h x
    have (p : BinaryFiber x) : Finite (Rep univ n p.val.2) := ih p.val.2
    exact Finite.of_equiv _ (repSuccEquiv n x).symm

/-- Any infinite representation fiber forces an infinite ambient binary fiber. -/
private theorem exists_infinite_binaryFiber_of_infinite_rep {A : Set S} {n : ℕ} {x : S}
    (h : Infinite (Rep A n x)) : ∃ y : S, Infinite (BinaryFiber y) := by
  by_contra! hbinary
  have := finite_rep_of_finite_binary hbinary n x
  have : Finite (Rep A n x) :=
    Finite.of_injective
      (fun v : Rep A n x => (⟨v.val, fun _ => mem_univ _, v.property.2⟩ : Rep univ n x))
      (fun _ _ heq => Subtype.ext (congrArg (fun v : Rep univ n x => v.val) heq))
  exact (not_infinite_iff_finite.mpr this) h

private theorem infinite_rep_cons {n : ℕ} {x : S} (a : S) (h : Infinite (Rep univ n x)) :
    Infinite (Rep univ (n + 1) (a * x)) := by
  have := h
  refine Infinite.of_injective
    (fun v : Rep univ n x => (⟨Fin.cons a v.val, fun _ => mem_univ _, by
      rw [orderedProd_cons, v.property.2]⟩ : Rep univ (n + 1) (a * x))) ?_
  intro v w heq
  apply Subtype.ext
  exact Fin.cons_right_injective (α := fun _ => S) a
    (congrArg (fun t : Rep univ (n + 1) (a * x) => t.val) heq)

/-- The eventual infinite-fiber condition is equivalent to one infinite binary fiber.
In that case every length at least two has an infinite fiber. -/
theorem exists_infinite_binaryFiber_iff_eventually :
    (∃ x : S, Infinite (BinaryFiber x)) ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : S, Infinite (Rep univ n x) := by
  constructor
  · rintro ⟨a, ha⟩
    have := ha
    have hinfinite (k : ℕ) : ∃ x : S, Infinite (Rep univ (k + 1) x) := by
      induction k with
      | zero =>
        exact ⟨a, Infinite.of_injective (repTwoEquiv a).symm (repTwoEquiv a).symm.injective⟩
      | succ k ih =>
        obtain ⟨x, hx⟩ := ih
        exact ⟨a * x, infinite_rep_cons a hx⟩
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact hinfinite k
  · rintro ⟨n₀, hn₀⟩
    obtain ⟨x, hx⟩ := hn₀ n₀ le_rfl
    exact exists_infinite_binaryFiber_of_infinite_rep hx

/-- Finite supports minimal under inclusion among those representing `x`. -/
def minimalSupports (n : ℕ) (x : S) : Set (Finset S) :=
  {F | Minimal (fun G : Finset S => x ∈ hfold (G : Set S) n) F}

/-- A set represents `x` if and only if it contains an inclusion-minimal support. -/
theorem mem_hfold_iff_exists_minimalSupport {A : Set S} {n : ℕ} {x : S} :
    x ∈ hfold A n ↔ ∃ F ∈ minimalSupports n x, (F : Set S) ⊆ A := by
  classical
  constructor
  · rintro ⟨⟨v, hv, hprod⟩⟩
    let T := Finset.univ.image v
    have hmem (i : Fin (n + 1)) : v i ∈ T :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨F, hFT, hF⟩ := exists_minimal_le_of_wellFoundedLT
      (fun G : Finset S => x ∈ hfold (G : Set S) n) T ⟨⟨v, hmem, hprod⟩⟩
    refine ⟨F, hF, fun y hy => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hFT hy)
    exact hv i
  · rintro ⟨F, hF, hFA⟩
    exact hfold_mono hFA n hF.1

/-- Every minimal support has at most as many elements as there are factors. -/
theorem minimalSupport_card_le {n : ℕ} {x : S} {F : Finset S}
    (hF : F ∈ minimalSupports n x) : F.card ≤ n + 1 := by
  classical
  obtain ⟨⟨v, hv, hprod⟩⟩ := hF.1
  have hsub : Finset.univ.image v ⊆ F := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hv i
  have hmem : x ∈ hfold ((Finset.univ.image v : Finset S) : Set S) n :=
    ⟨⟨v, fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hprod⟩⟩
  have heq : F = Finset.univ.image v := Finset.Subset.antisymm (hF.2 hmem hsub) hsub
  rw [heq]
  exact Finset.card_image_le.trans_eq (by simp)

/-- Finitely many minimal supports suffice for preservation of a given product membership
along any antitone family indexed by a nonempty directed preorder. -/
theorem mem_hfold_iInter_of_finite_minimalSupports {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {n : ℕ} {x : S} {A : ι → Set S}
    (hA : Antitone A) (hfinite : (minimalSupports n x).Finite) :
    x ∈ hfold (⋂ j, A j) n ↔ ∀ j, x ∈ hfold (A j) n := by
  have := hfinite.to_subtype
  let supports (F : minimalSupports n x) (j : ι) : Set Unit :=
    fun _ => ((F.val : Finset S) : Set S) ⊆ A j
  have hanti (F : minimalSupports n x) : Antitone (supports F) :=
    fun _ _ hle _ hu => hu.trans (hA hle)
  constructor
  · intro hx j
    exact hfold_mono (iInter_subset A j) n hx
  · intro hx
    have hmem : () ∈ ⋂ j, ⋃ F, supports F j := by
      refine mem_iInter.mpr fun j => ?_
      obtain ⟨F, hF, hsub⟩ := mem_hfold_iff_exists_minimalSupport.mp (hx j)
      exact mem_iUnion.mpr ⟨⟨F, hF⟩, hsub⟩
    rw [iInter_iUnion_of_antitone hanti] at hmem
    obtain ⟨F, hF⟩ := mem_iUnion.mp hmem
    exact mem_hfold_iff_exists_minimalSupport.mpr
      ⟨F.val, F.property, fun y hy => mem_iInter.mpr fun j => mem_iInter.mp hF j hy⟩

/-- An infinite family of uniformly bounded finite sets has a sequence with a
common core and pairwise disjoint nonempty petals. -/
private theorem exists_infinite_sunflower {α : Type*} [DecidableEq α]
    {family : Set (Finset α)} {k : ℕ} (hinf : family.Infinite)
    (hcard : ∀ F ∈ family, F.card ≤ k) :
    ∃ (C : Finset α) (F : ℕ → Finset α), (∀ i, F i ∈ family) ∧
      (∀ i, C ⊂ F i) ∧ Pairwise (fun i j => Disjoint (F i \ C) (F j \ C)) := by
  classical
  let common (D : Finset α) : Set (Finset α) := {F | F ∈ family ∧ D ⊆ F}
  let good (m : ℕ) : Prop := ∃ D : Finset α, D.card = m ∧ (common D).Infinite
  have hzero : good 0 := ⟨∅, rfl, by simpa [common] using hinf⟩
  obtain ⟨C, hCcard, hCinf⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le k) hzero
  have hfinite (a : α) (ha : a ∉ C) : (common (insert a C)).Finite := by
    by_contra! hlarge
    have hinsert : (common (insert a C)).Infinite := hlarge
    obtain ⟨F, hF, hsub⟩ := hinsert.nonempty
    have hbound := (Finset.card_le_card hsub).trans (hcard F hF)
    have hgreatest := Nat.le_findGreatest (P := good) hbound ⟨insert a C, rfl, hinsert⟩
    rw [Finset.card_insert_of_notMem ha, hCcard] at hgreatest
    exact Nat.not_succ_le_self _ hgreatest
  have step (s : Finset (Finset α)) :
      ∃ F, (F ∈ common C ∧ F ≠ C) ∧ ∀ B ∈ s, Disjoint (B \ C) (F \ C) := by
    let U := s.biUnion fun B => B \ C
    let forbidden : Set (Finset α) :=
      {C} ∪ ⋃ a ∈ (U : Set α), common (insert a C)
    have hforbidden : forbidden.Finite := by
      refine (finite_singleton C).union (U.finite_toSet.biUnion fun a ha => hfinite a ?_)
      obtain ⟨B, _, haB⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_sdiff.mp haB).2
    obtain ⟨F, hF, hnew⟩ := hCinf.exists_notMem_finite hforbidden
    refine ⟨F, ⟨hF, fun heq => hnew (Or.inl heq)⟩, fun B hBs => ?_⟩
    refine Finset.disjoint_left.mpr fun a haB haF => hnew (Or.inr ?_)
    exact mem_iUnion₂.mpr ⟨a, Finset.mem_biUnion.mpr ⟨B, hBs, haB⟩,
      ⟨hF.1, Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp haF).1, hF.2⟩⟩⟩
  obtain ⟨F, hF, hdisj⟩ := exists_seq_of_forall_finset_exists
    (fun F => F ∈ common C ∧ F ≠ C) (fun B F => Disjoint (B \ C) (F \ C))
    (fun s _ => step s)
  exact ⟨C, F, fun i => (hF i).1.1,
    fun i => Finset.ssubset_iff_subset_ne.mpr ⟨(hF i).1.2, (hF i).2.symm⟩,
    fun {i j} hij => (lt_or_gt_of_ne hij).elim (hdisj i j) (fun h => (hdisj j i h).symm)⟩

/-- Infinitely many minimal supports yield strictly decreasing sets whose product
sets all contain the target, while the product set of their intersection omits it. -/
private theorem exists_strictAnti_of_infinite_minimalSupports {n : ℕ} {x : S}
    (hinf : (minimalSupports n x).Infinite) :
    ∃ A : ℕ → Set S, StrictAnti A ∧ (∀ j, x ∈ hfold (A j) n) ∧
      x ∉ hfold (⋂ j, A j) n := by
  classical
  obtain ⟨C, F, hF, hproper, hdisj⟩ :=
    exists_infinite_sunflower hinf (fun _ h => minimalSupport_card_le h)
  let A (j : ℕ) : Set S := {a | ∃ i ≥ j, a ∈ F i}
  have hinj {i j : ℕ} {a : S} (ha : a ∉ C) (hi : a ∈ F i) (hj : a ∈ F j) : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne)
      (Finset.mem_sdiff.mpr ⟨hi, ha⟩) (Finset.mem_sdiff.mpr ⟨hj, ha⟩)
  have hstrict : StrictAnti A := by
    apply strictAnti_nat_of_succ_lt
    intro j
    refine lt_of_le_not_ge (fun a ⟨i, hi, ha⟩ => ⟨i, (Nat.le_succ j).trans hi, ha⟩) ?_
    intro hsub
    obtain ⟨a, haF, haC⟩ := Finset.exists_of_ssubset (hproper j)
    obtain ⟨i, hi, hai⟩ := hsub (show a ∈ A j from ⟨j, le_rfl, haF⟩)
    exact Nat.not_succ_le_self j (hinj haC hai haF ▸ hi)
  have hcore : (⋂ j, A j) = (C : Set S) := by
    ext a
    constructor
    · intro ha
      by_contra haC
      obtain ⟨i, _, hi⟩ := mem_iInter.mp ha 0
      obtain ⟨j, hj, haj⟩ := mem_iInter.mp ha (i + 1)
      exact Nat.not_succ_le_self i (hinj haC haj hi ▸ hj)
    · intro ha
      exact mem_iInter.mpr fun j => ⟨j, le_rfl, (hproper j).le ha⟩
  have hsubset (j : ℕ) : (F j : Set S) ⊆ A j := fun a ha => ⟨j, le_rfl, ha⟩
  refine ⟨A, hstrict, fun j => hfold_mono (hsubset j) n (hF j).1, ?_⟩
  rw [hcore]
  intro hx
  exact (hproper 0).not_ge ((hF 0).2 hx (hproper 0).le)

/-- Preservation on strictly decreasing sequences already characterizes finiteness
of the minimal supports for a fixed length and target. -/
theorem finite_minimalSupports_iff_preserves_strictAnti (n : ℕ) (x : S) :
    (minimalSupports n x).Finite ↔
      ∀ A : ℕ → Set S, StrictAnti A → (∀ j, x ∈ hfold (A j) n) → x ∈ hfold (⋂ j, A j) n := by
  constructor
  · intro h A hA hx
    exact (mem_hfold_iInter_of_finite_minimalSupports hA.antitone h).mpr hx
  · intro h
    by_contra! hinf
    obtain ⟨A, hA, hx, hmiss⟩ := exists_strictAnti_of_infinite_minimalSupports hinf
    exact hmiss (h A hA hx)

/-- The paper's asymptotically strictly decreasing sequences, indexed from zero. -/
def ASD (A : ℕ → Set S) : Prop :=
  Antitone A ∧ {j | A j ≠ A (j + 1)}.Infinite

omit [Semigroup S] in
private theorem asd_of_strictAnti {A : ℕ → Set S} (hA : StrictAnti A) : ASD A := by
  refine ⟨hA.antitone, ?_⟩
  have heq : {j | A j ≠ A (j + 1)} = univ :=
    eq_univ_of_forall fun j => (hA (Nat.lt_succ_self j)).ne.symm
  rw [heq]
  exact infinite_univ

/-- The product intersection spectrum, with length `n + 1` represented by `n`. -/
def spectrum (A : ℕ → Set S) : Set ℕ :=
  {n | hfold (⋂ j, A j) n = ⋂ j, hfold (A j) n}

/-- The family of spectra of asymptotically strictly decreasing sequences in `S`. -/
def spectrumFamily (S : Type*) [Semigroup S] : Set (Set ℕ) :=
  {H | ∃ A : ℕ → Set S, ASD A ∧ spectrum A = H}

private theorem spectrum_eq_univ_of_finite_minimalSupports
    (h : ∀ n (x : S), (minimalSupports n x).Finite) {A : ℕ → Set S}
    (hA : Antitone A) : spectrum A = univ := by
  refine eq_univ_of_forall fun n => ?_
  show hfold (⋂ j, A j) n = ⋂ j, hfold (A j) n
  ext x
  exact (mem_hfold_iInter_of_finite_minimalSupports hA (h n x)).trans mem_iInter.symm

private theorem exists_strictAnti_of_infinite_binaryFiber {x : S}
    (hx : Infinite (BinaryFiber x)) : ∃ A : ℕ → Set S, StrictAnti A := by
  have hinf : Infinite S := by
    by_contra! h
    have : Finite S := h
    exact (not_infinite_iff_finite.mpr (inferInstance : Finite (BinaryFiber x))) hx
  have := hinf
  let e : ℕ ↪ S := Infinite.natEmbedding S
  let A (j : ℕ) : Set S := {a | ∃ i ≥ j, e i = a}
  refine ⟨A, strictAnti_nat_of_succ_lt fun j => ?_⟩
  refine lt_of_le_not_ge (fun a ⟨i, hi, ha⟩ => ⟨i, (Nat.le_succ j).trans hi, ha⟩) ?_
  intro hsub
  obtain ⟨i, hi, heq⟩ := hsub (show e j ∈ A j from ⟨j, le_rfl, rfl⟩)
  exact Nat.not_succ_le_self j (e.injective heq ▸ hi)

/-- Nathanson's two conditions hold exactly when an ambient binary fiber is
infinite and each length and target has finitely many inclusion-minimal supports. -/
theorem result :
    ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : S, Infinite (Rep univ n x)) ∧
      spectrumFamily S = {univ}) ↔
    (∃ x : S, Infinite (BinaryFiber x)) ∧ ∀ n (x : S), (minimalSupports n x).Finite := by
  constructor
  · rintro ⟨hrep, hfamily⟩
    refine ⟨exists_infinite_binaryFiber_iff_eventually.mpr hrep, fun n x => ?_⟩
    apply (finite_minimalSupports_iff_preserves_strictAnti n x).mpr
    intro A hA hx
    have hspec : spectrum A ∈ spectrumFamily S := ⟨A, asd_of_strictAnti hA, rfl⟩
    have heq : spectrum A = univ := by simpa [hfamily] using hspec
    have hn : n ∈ spectrum A := by simp [heq]
    change hfold (⋂ j, A j) n = ⋂ j, hfold (A j) n at hn
    rw [hn]
    exact mem_iInter.mpr hx
  · rintro ⟨⟨x, hx⟩, hfinite⟩
    refine ⟨exists_infinite_binaryFiber_iff_eventually.mp ⟨x, hx⟩, ?_⟩
    ext H
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact mem_singleton_iff.mpr (spectrum_eq_univ_of_finite_minimalSupports hfinite hA.1)
    · intro hH
      rw [mem_singleton_iff.mp hH]
      obtain ⟨A, hA⟩ := exists_strictAnti_of_infinite_binaryFiber hx
      exact ⟨A, asd_of_strictAnti hA,
        spectrum_eq_univ_of_finite_minimalSupports hfinite hA.antitone⟩

/-- The left-zero operation on the naturals satisfies both conditions in Problem 10. -/
example :
    let : Semigroup ℕ := { mul := fun a _ => a, mul_assoc := fun _ _ _ => rfl }
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : ℕ, Infinite (Rep univ n x)) ∧
      spectrumFamily ℕ = {univ} := by
  let : Semigroup ℕ := { mul := fun a _ => a, mul_assoc := fun _ _ _ => rfl }
  apply result.mpr
  have hprod : ∀ n (v : Fin (n + 1) → ℕ), orderedProd n v = v 0 := by
    intro n v
    cases n with
    | zero => exact orderedProd_zero v
    | succ n =>
      conv_lhs => rw [← Fin.cons_self_tail v, orderedProd_cons]
      rfl
  refine ⟨⟨0, Infinite.of_injective (fun b : ℕ => (⟨(0, b), rfl⟩ : BinaryFiber 0))
    (fun a b heq => congrArg (fun p : BinaryFiber 0 => p.val.2) heq)⟩, fun n x => ?_⟩
  refine (finite_singleton ({x} : Finset ℕ)).subset ?_
  intro F hF
  obtain ⟨⟨v, hv, heq⟩⟩ := hF.1
  have hx : x ∈ F := (hprod n v).symm.trans heq ▸ hv 0
  have hsingle : x ∈ hfold (({x} : Finset ℕ) : Set ℕ) n :=
    ⟨⟨fun _ => x, fun _ => Finset.mem_singleton_self x, hprod n _⟩⟩
  have hsub : {x} ⊆ F := Finset.singleton_subset_iff.mpr hx
  exact mem_singleton_iff.mpr (Finset.Subset.antisymm (hF.2 hsingle hsub) hsub)

end D5.S3.Combinatorics.GroupWords.NathansonProblem10
