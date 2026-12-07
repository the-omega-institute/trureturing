/- GID: D5/S3/Combinatorics/MeshPattern/SeparableHistogram
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/SeparableHistogram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Count marking and permutation fibers by convolution and the least signed cut. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S1.Words.Patterns.Separable.ActualCardinality
import D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Signed histograms for separable mesh distributions

The positive-size convention and the target masks are those of Gao, Kitaev, Li
and Li, arXiv:2610.08865v1. The mask S105 is a uniform application of the
recurrence. Its pointwise identity is in Galehenbek et al., arXiv:2612.02532v2,
Theorem 3.1(iv), and Chen, Kitaev and Zhang, arXiv:2404.18517v1, Theorem 5
gives the separable left-to-right-minimum series.

The marking construction supplies a finite domain at each size, the singleton
vector, the composition law, and the occurrence readout.
-/

namespace D5.S3.Combinatorics.MeshPattern.SeparableHistogram

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ActualCardinality
open D5.S1.Words.Patterns.Separable.EndpointHistoryKernel
open D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation (box IsOccurrence occ)

open scoped BigOperators
set_option autoImplicit false

/-- The data needed to compute the recurrence on finite vector domains. -/
structure VectorSystem (V : Type*) where
  domain : ℕ → Finset V
  leaf : V
  transform : Bool → V → V → V

variable {V : Type*} [DecidableEq V]

/-- Correctness conditions on the marking-vector construction. -/
structure Realization (system : VectorSystem V) where
  profile : {n : ℕ} → Equiv.Perm (Fin n) → V
  mem_domain : ∀ {n} (_ : 0 < n) (π : Avoider n), profile π.val ∈ system.domain n
  leaf_eq : profile (identityAvoider 1).val = system.leaf
  block_eq : ∀ {i j} (_ : 0 < i) (_ : 0 < j) (sign : Bool)
    (α : Avoider i) (β : Avoider j),
    profile (blockSum sign α.val β.val) = system.transform sign (profile α.val) (profile β.val)

def singletonHistogram (system : VectorSystem V) (n : ℕ) (z : V) : ℕ :=
  if n = 1 ∧ z = system.leaf then 1 else 0

/-- False denotes direct sum and true denotes skew sum. -/
def signedHistogram (system : VectorSystem V) (n : ℕ) (sign : Bool) (z : V) : ℕ :=
  ∑ cut : ↥(Finset.Ioo 0 n),
    ∑ u ∈ system.domain cut.val, ∑ v ∈ system.domain (n - cut.val),
      if system.transform sign u v = z then
        (singletonHistogram system cut.val u + signedHistogram system cut.val (!sign) u) *
          (singletonHistogram system (n - cut.val) v +
            signedHistogram system (n - cut.val) false v +
            signedHistogram system (n - cut.val) true v)
      else 0
termination_by n
decreasing_by
  all_goals
    have bounds := Finset.mem_Ioo.mp cut.property
    omega

def histogram (system : VectorSystem V) (n : ℕ) (z : V) : ℕ :=
  singletonHistogram system n z + signedHistogram system n false z +
    signedHistogram system n true z

def coefficient (system : VectorSystem V) (readout : V → ℕ) (n k : ℕ) : ℕ :=
  ∑ z ∈ system.domain n, if readout z = k then histogram system n z else 0

/-- The paper excludes the empty permutation from the coefficient at size zero. -/
noncomputable def literalCoefficient (mask : Finset (ℕ × ℕ)) (n k : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {π : Avoider n // occ mask π.val = k}

private theorem card_by_profile {A : Type*} [Finite A]
    (f : A → V) (domain : Finset V) (mem : ∀ a, f a ∈ domain)
    (p : V → Prop) [DecidablePred p] :
    Nat.card {a : A // p (f a)} =
      ∑ z ∈ domain, if p z then Nat.card {a : A // f a = z} else 0 := by
  classical
  let := Fintype.ofFinite A
  let selected := (Finset.univ : Finset A).filter (fun a => p (f a))
  calc
    Nat.card {a : A // p (f a)} = selected.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ z ∈ domain, (selected.filter (fun a => f a = z)).card :=
      Finset.card_eq_sum_card_fiberwise (fun a _ => mem a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases accepted : p z
      · rw [ite_eq_left accepted, Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext a
        simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun eq => ⟨eq.symm ▸ accepted, eq⟩⟩
      · rw [ite_eq_right accepted, Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact accepted (ha.2 ▸ ha.1)

private theorem card_by_product_profile {A B W : Type*} [Finite A] [Finite B] [DecidableEq W]
    (f : A → V) (g : B → V) (left right : Finset V)
    (memLeft : ∀ a, f a ∈ left) (memRight : ∀ b, g b ∈ right)
    (T : V → V → W) (z : W) :
    Nat.card {ab : A × B // T (f ab.1) (g ab.2) = z} =
      ∑ u ∈ left, ∑ v ∈ right,
        if T u v = z then Nat.card {a : A // f a = u} * Nat.card {b : B // g b = v}
        else 0 := by
  rw [card_by_profile (fun ab : A × B => (f ab.1, g ab.2)) (left ×ˢ right)
    (fun ab => Finset.mem_product.mpr ⟨memLeft ab.1, memRight ab.2⟩)
    (fun uv => T uv.1 uv.2 = z), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases eq : T u v = z
  · simp only [ite_eq_left eq, ← Nat.card_prod]
    let fibers : {ab : A × B // (f ab.1, g ab.2) = (u, v)} ≃
        {a : A // f a = u} × {b : B // g b = v} :=
      (Equiv.subtypeEquivRight (fun _ => by simp only [Prod.mk.injEq])).trans
        Equiv.subtypeProdEquivProd
    exact Nat.card_congr fibers
  · simp only [ite_eq_right eq]

/-- The multiplicities of the states of a finite marking type. -/
noncomputable def stateCounts {A Q : Type*} (state : A → Q) (q : Q) : ℕ :=
  Nat.card {a // state a = q}

/-- A transition is partial because some child allocations use too many marks. -/
def vectorConvolution {Q : Type*} [Fintype Q] [DecidableEq Q]
    (transition : Q → Q → Option Q) (u v : Q → ℕ) (q : Q) : ℕ :=
  ∑ a : Q, ∑ b : Q, if transition a b = some q then u a * v b else 0

/-- Multiplicities multiply along the marking split and add over coincident target states. -/
theorem stateCounts_eq_convolution {A B M Q : Type*}
    [Finite A] [Finite B] [Fintype Q] [DecidableEq Q]
    (left : A → Q) (right : B → Q) (parent : M → Q) (transition : Q → Q → Option Q)
    (split : M ≃ {ab : A × B // (transition (left ab.1) (right ab.2)).isSome})
    (transport : ∀ m, transition (left (split m).val.1) (right (split m).val.2) =
      some (parent m)) :
    stateCounts parent = vectorConvolution transition (stateCounts left) (stateCounts right) := by
  funext q
  let output (ab : A × B) := transition (left ab.1) (right ab.2)
  have preserves (m : M) : parent m = q ↔ output (split m).val = some q := by
    change parent m = q ↔ transition (left (split m).val.1) (right (split m).val.2) = some q
    rw [transport m, Option.some.injEq]
  let forget : {ab : {ab : A × B // (output ab).isSome} // output ab.val = some q} ≃
      {ab : A × B // output ab = some q} :=
    Equiv.subtypeSubtypeEquivSubtype
      (p := fun ab : A × B => (output ab).isSome = true)
      (q := fun ab => output ab = some q) (fun eq => by simp [eq])
  calc
    stateCounts parent q = Nat.card {ab : A × B // output ab = some q} :=
      Nat.card_congr ((split.subtypeEquiv preserves).trans forget)
    _ = vectorConvolution transition (stateCounts left) (stateCounts right) q :=
      card_by_product_profile left right Finset.univ Finset.univ
        (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) transition (some q)

abbrev MarkedPositions (n : ℕ) := {marks : Finset (Fin n) // marks.card ≤ 2}

private def singletonMarks : Bool → MarkedPositions 1
  | false => ⟨∅, by simp⟩
  | true => ⟨{0}, by simp⟩

private theorem singletonMarks_bijective : Function.Bijective singletonMarks := by
  constructor
  · intro first last same
    have sets := congrArg Subtype.val same
    cases first <;> cases last <;> simp [singletonMarks] at sets ⊢
  · intro marks
    by_cases selected : (0 : Fin 1) ∈ marks.val
    · refine ⟨true, Subtype.ext ?_⟩
      ext position
      have equal : position = 0 := Subsingleton.elim _ _
      subst position
      simpa [singletonMarks] using selected
    · refine ⟨false, Subtype.ext ?_⟩
      ext position
      have equal : position = 0 := Subsingleton.elim _ _
      subst position
      simpa [singletonMarks] using selected

/-- The singleton vector counts its empty marking and its one-point marking. -/
def singletonVector {Q : Type*} [DecidableEq Q]
    (state : MarkedPositions 1 → Q) (q : Q) : ℕ :=
  (if state ⟨∅, by simp⟩ = q then 1 else 0) + (if state ⟨{0}, by simp⟩ = q then 1 else 0)

private theorem stateCounts_eq_singletonVector {Q : Type*} [DecidableEq Q]
    (state : MarkedPositions 1 → Q) :
    stateCounts state = singletonVector state := by
  funext q
  let marks := Equiv.ofBijective singletonMarks singletonMarks_bijective
  have fibers : {b : Bool // state (singletonMarks b) = q} ≃
      {m : MarkedPositions 1 // state m = q} :=
    marks.subtypeEquiv (fun _ => Iff.rfl)
  change Nat.card {m : MarkedPositions 1 // state m = q} = _
  rw [← Nat.card_congr fibers, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.univ_bool]
  change _ = (if state (singletonMarks false) = q then 1 else 0) +
    (if state (singletonMarks true) = q then 1 else 0)
  by_cases empty : state (singletonMarks false) = q <;>
    by_cases selected : state (singletonMarks true) = q <;>
      simp [Finset.filter_insert, Finset.filter_singleton, empty, selected]

/-- Restrict the selected positions to the left and right position intervals. -/
def splitMarkings (i j : ℕ) : MarkedPositions (i + j) ≃
    {ab : MarkedPositions i × MarkedPositions j // ab.1.val.card + ab.2.val.card ≤ 2} := by
  let move : Finset (Fin (i + j)) ≃ Finset (Fin i ⊕ Fin j) :=
    finSumFinEquiv.symm.finsetCongr
  let cut := move.trans Finset.sumEquiv.toEquiv
  have sizes (s : Finset (Fin (i + j))) :
      s.card ≤ 2 ↔ (cut s).1.card + (cut s).2.card ≤ 2 := by
    change s.card ≤ 2 ↔ (move s).toLeft.card + (move s).toRight.card ≤ 2
    rw [Finset.card_toLeft_add_card_toRight]
    change s.card ≤ 2 ↔ (s.map finSumFinEquiv.symm.toEmbedding).card ≤ 2
    rw [Finset.card_map]
  refine (cut.subtypeEquiv
    (q := fun ab : Finset (Fin i) × Finset (Fin j) => ab.1.card + ab.2.card ≤ 2) sizes).trans ?_
  exact
    ⟨fun ab =>
      have total := ab.property
      ⟨⟨⟨ab.val.1, by omega⟩, ⟨ab.val.2, by omega⟩⟩, total⟩,
      fun ab => ⟨(ab.val.1.val, ab.val.2.val), ab.property⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- A proved state transition on the two position intervals lifts to their count vectors. -/
theorem block_stateCounts {Q : Type*} [Fintype Q] [DecidableEq Q] {i j : ℕ}
    (left : MarkedPositions i → Q) (right : MarkedPositions j → Q)
    (parent : MarkedPositions (i + j) → Q) (transition : Q → Q → Option Q)
    (admissible : ∀ a b, (transition (left a) (right b)).isSome ↔
      a.val.card + b.val.card ≤ 2)
    (transport : ∀ m, transition (left (splitMarkings i j m).val.1)
      (right (splitMarkings i j m).val.2) = some (parent m)) :
    stateCounts parent = vectorConvolution transition (stateCounts left) (stateCounts right) := by
  let valid := Equiv.subtypeEquivRight (fun ab : MarkedPositions i × MarkedPositions j =>
    (admissible ab.1 ab.2).symm)
  exact stateCounts_eq_convolution left right parent transition
    ((splitMarkings i j).trans valid) transport

/-- Total multiplicity at a given number of marks. -/
def degreeMass {Q : Type*} [Fintype Q] (degree : Q → ℕ) (z : Q → ℕ) (d : ℕ) : ℕ :=
  ∑ q : Q, if degree q = d then z q else 0

/-- The degree totals of a marking vector count the corresponding position subsets. -/
theorem degreeMass_stateCounts {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (degree : Q → ℕ) (state : MarkedPositions n → Q)
    (degree_eq : ∀ m, degree (state m) = m.val.card) (d : ℕ) (hd : d ≤ 2) :
    degreeMass degree (stateCounts state) d = n.choose d := by
  let subsets := (Finset.univ : Finset (Fin n)).powersetCard d
  let selected : {m : MarkedPositions n // degree (state m) = d} ≃ ↥subsets :=
    ⟨fun m => ⟨m.val.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (degree_eq m.val).symm.trans m.property⟩⟩,
      fun m => by
        have size := (Finset.mem_powersetCard.mp m.property).2
        refine ⟨⟨m.val, size.symm ▸ hd⟩, ?_⟩
        exact (degree_eq _).trans size,
      fun _ => rfl, fun _ => rfl⟩
  calc
    degreeMass degree (stateCounts state) d =
        Nat.card {m : MarkedPositions n // degree (state m) = d} :=
      (card_by_profile state Finset.univ (fun _ => Finset.mem_univ _)
        (fun q => degree q = d)).symm
    _ = Nat.card (↥subsets) := Nat.card_congr selected
    _ = n.choose d := by
      simp [subsets, Nat.card_eq_fintype_card]

/-- Finite enumeration of vectors with the prescribed mass at each marking degree. -/
def vectorDomain {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq (Q → ℕ)]
    (degree : Q → ℕ) (n : ℕ) : Finset (Q → ℕ) :=
  ((Finset.univ : Finset ((q : Q) → Fin (n.choose (degree q) + 1))).image
    (fun z q => (z q).val)).filter (fun z => ∀ d : Fin 3, degreeMass degree z d = n.choose d)

private theorem mem_vectorDomain_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq (Q → ℕ)] (degree : Q → ℕ) (degree_le : ∀ q, degree q ≤ 2)
    (n : ℕ) (z : Q → ℕ) :
    z ∈ vectorDomain degree n ↔ ∀ d : Fin 3, degreeMass degree z d = n.choose d := by
  simp only [vectorDomain, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨And.right, fun totals => ⟨?_, totals⟩⟩
  have bounds (q : Q) : z q ≤ n.choose (degree q) := by
    rw [← totals ⟨degree q, Nat.lt_succ_of_le (degree_le q)⟩]
    simpa [degreeMass] using
      (Finset.single_le_sum
        (f := fun a => if degree a = degree q then z a else 0)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ q))
  exact ⟨fun q => ⟨z q, Nat.lt_succ_of_le (bounds q)⟩, rfl⟩

/-- Every actual marking vector belongs to the explicit finite domain. -/
theorem stateCounts_mem_vectorDomain {Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq (Q → ℕ)] {n : ℕ} (degree : Q → ℕ) (degree_le : ∀ q, degree q ≤ 2)
    (state : MarkedPositions n → Q) (degree_eq : ∀ m, degree (state m) = m.val.card) :
    stateCounts state ∈ vectorDomain degree n := by
  apply (mem_vectorDomain_iff degree degree_le n _).mpr
  intro d
  exact degreeMass_stateCounts degree state degree_eq d (by have := d.isLt; omega)

private theorem degreeMass_convolution {Q : Type*} [Fintype Q] [DecidableEq Q]
    (degree : Q → ℕ) (transition : Q → Q → Option Q)
    (degree_law : ∀ a b, (transition a b).map degree =
      if degree a + degree b ≤ 2 then some (degree a + degree b) else none)
    (u v : Q → ℕ) (d : ℕ) (hd : d ≤ 2) :
    degreeMass degree (vectorConvolution transition u v) d =
      ∑ ij ∈ Finset.antidiagonal d, degreeMass degree u ij.1 * degreeMass degree v ij.2 := by
  let outputs := (Finset.univ : Finset Q).filter (fun q => degree q = d)
  have outputSum (a b : Q) :
      (∑ q ∈ outputs, if transition a b = some q then u a * v b else 0) =
        if degree a + degree b = d then u a * v b else 0 := by
    have law := degree_law a b
    cases t : transition a b with
    | none =>
      have different : degree a + degree b ≠ d := by
        intro eq
        simp [t, eq, hd] at law
      simp [different]
    | some q =>
      have eq : degree q = degree a + degree b := by
        by_cases legal : degree a + degree b ≤ 2
        · simpa [t, legal] using law
        · simp [t, legal] at law
      simp [outputs, Finset.sum_ite_eq, eq]
  calc
    degreeMass degree (vectorConvolution transition u v) d =
        ∑ q ∈ outputs, ∑ a : Q, ∑ b : Q, if transition a b = some q then u a * v b else 0 := by
      simp only [degreeMass, vectorConvolution, outputs, Finset.sum_filter]
    _ = ∑ a : Q, ∑ b : Q, ∑ q ∈ outputs, if transition a b = some q then u a * v b else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ ab : Q × Q, if degree ab.1 + degree ab.2 = d then u ab.1 * v ab.2 else 0 := by
      simp_rw [outputSum]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = ∑ ij ∈ Finset.antidiagonal d,
        ∑ ab : Q × Q with (degree ab.1, degree ab.2) = ij, u ab.1 * v ab.2 := by
      rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_filter]
      simp only [Finset.mem_antidiagonal]
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ _
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      unfold degreeMass
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : degree a = i <;> by_cases hb : degree b = j <;> simp [ha, hb]

/-- The convolution preserves the degree constraints even on unrealizable vectors. -/
theorem vectorConvolution_mem_vectorDomain {Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq (Q → ℕ)] (degree : Q → ℕ) (degree_le : ∀ q, degree q ≤ 2)
    (transition : Q → Q → Option Q)
    (degree_law : ∀ a b, (transition a b).map degree =
      if degree a + degree b ≤ 2 then some (degree a + degree b) else none)
    {i j : ℕ} {u v : Q → ℕ} (hu : u ∈ vectorDomain degree i) (hv : v ∈ vectorDomain degree j) :
    vectorConvolution transition u v ∈ vectorDomain degree (i + j) := by
  have left := (mem_vectorDomain_iff degree degree_le i u).mp hu
  have right := (mem_vectorDomain_iff degree degree_le j v).mp hv
  apply (mem_vectorDomain_iff degree degree_le (i + j) _).mpr
  intro d
  have bound : d.val ≤ 2 := by
    have := d.isLt
    omega
  rw [degreeMass_convolution degree transition degree_law _ _ _ bound, Nat.add_choose_eq]
  apply Finset.sum_congr rfl
  intro ij mem
  have total := Finset.mem_antidiagonal.mp mem
  exact congrArg₂ (· * ·)
    (left ⟨ij.1, by omega⟩)
    (right ⟨ij.2, by omega⟩)

def maskReadout {Q : Type*} [Fintype Q] (accept : Q → Bool) (z : Q → ℕ) : ℕ :=
  ∑ q : Q, if accept q then z q else 0

/-- Ordering the two selected positions gives one representative of each accepted marking. -/
theorem maskReadout_eq_occ {Q : Type*} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (mask : Finset (ℕ × ℕ))
    (state : MarkedPositions n → Q) (accept : Q → Bool)
    (accepted : ∀ m, accept (state m) = true ↔
      ∃ ij : Fin n × Fin n, m.val = {ij.1, ij.2} ∧ IsOccurrence mask σ ij.1 ij.2) :
    maskReadout accept (stateCounts state) = occ mask σ := by
  classical
  let forget (p : {ij : Fin n × Fin n // IsOccurrence mask σ ij.1 ij.2}) :
      {m : MarkedPositions n // accept (state m) = true} :=
    ⟨⟨{p.val.1, p.val.2}, Finset.card_le_two⟩, (accepted _).mpr ⟨p.val, rfl, p.property⟩⟩
  have bijective : Function.Bijective forget := by
    constructor
    · intro a b same
      have sets : ({a.val.1, a.val.2} : Finset (Fin n)) = {b.val.1, b.val.2} :=
        congrArg (fun m => m.val.val) same
      have aFirst : a.val.1 ∈ ({b.val.1, b.val.2} : Finset (Fin n)) := by
        rw [← sets]
        simp
      have aLast : a.val.2 ∈ ({b.val.1, b.val.2} : Finset (Fin n)) := by
        rw [← sets]
        simp
      have bFirst : b.val.1 ∈ ({a.val.1, a.val.2} : Finset (Fin n)) := by
        rw [sets]
        simp
      have bLast : b.val.2 ∈ ({a.val.1, a.val.2} : Finset (Fin n)) := by
        rw [sets]
        simp
      have aOrder := a.property.1
      have bOrder := b.property.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at aFirst aLast bFirst bLast
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro m
      obtain ⟨p, same, hp⟩ := (accepted m.val).mp m.property
      exact ⟨⟨p, hp⟩, Subtype.ext (Subtype.ext same.symm)⟩
  calc
    maskReadout accept (stateCounts state) = Nat.card {m // accept (state m) = true} :=
      (card_by_profile state Finset.univ (fun _ => Finset.mem_univ _)
        (fun q => accept q = true)).symm
    _ = Nat.card {p : Fin n × Fin n // IsOccurrence mask σ p.1 p.2} :=
      Nat.card_congr (Equiv.ofBijective forget bijective).symm
    _ = occ mask σ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      unfold occ
      congr 1
      ext p
      simp

variable {system : VectorSystem V} (model : Realization system)

private abbrev signedFiber (n : ℕ) (sign : Bool) (z : V) :=
  {π : ProperSigned sign n // model.profile π.val.val = z}

private abbrev allowedFiber (n : ℕ) (sign : Bool) (z : V) :=
  {π : Indecomposable sign n // model.profile π.val.val = z}

private abbrev allFiber (n : ℕ) (z : V) :=
  {π : Avoider n // model.profile π.val = z}

private theorem signed_card_step (n : ℕ) (sign : Bool) (z : V) :
    Nat.card (signedFiber model n sign z) =
      ∑ cut : ↥(Finset.Ioo 0 n),
        ∑ u ∈ system.domain cut.val, ∑ v ∈ system.domain (n - cut.val),
          if system.transform sign u v = z then
            Nat.card (allowedFiber model cut.val sign u) *
              Nat.card (allFiber model (n - cut.val) v)
          else 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, factorization, _⟩ := actual_schroder_cardinality
  obtain ⟨split, reconstruct⟩ := factorization sign n
  let accepted (pair : Σ cut : ↥(Finset.Ioo 0 n),
      Indecomposable sign cut.val × Avoider (n - cut.val)) : Prop :=
    system.transform sign (model.profile pair.2.1.val.val) (model.profile pair.2.2.val) = z
  have compatible (π : ProperSigned sign n) :
      model.profile π.val.val = z ↔ accepted (split π) := by
    have bounds := Finset.mem_Ioo.mp (split π).1.property
    have reconstruction := (reconstruct π).2
    have cast_profile {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) :
        model.profile (h ▸ σ : Equiv.Perm (Fin b)) = model.profile σ := by
      cases h
      rfl
    unfold accepted
    rw [← model.block_eq bounds.1 (by omega : 0 < n - (split π).1.val),
      ← cast_profile (Nat.add_sub_of_le bounds.2.le), reconstruction]
  let distribute : {pair // accepted pair} ≃
      Σ cut : ↥(Finset.Ioo 0 n),
        {children : Indecomposable sign cut.val × Avoider (n - cut.val) //
          accepted ⟨cut, children⟩} :=
    ⟨fun pair => ⟨pair.val.1, ⟨pair.val.2, pair.property⟩⟩,
      fun pair => ⟨⟨pair.1, pair.2.val⟩, pair.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr ((split.subtypeEquiv compatible).trans distribute), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro cut _
  have bounds := Finset.mem_Ioo.mp cut.property
  exact card_by_product_profile
    (fun α : Indecomposable sign cut.val => model.profile α.val.val)
    (fun β : Avoider (n - cut.val) => model.profile β.val)
    _ _
    (fun α => model.mem_domain bounds.1 α.val)
    (fun β => model.mem_domain (by omega) β)
    (system.transform sign) z

private theorem allowed_card (n : ℕ) (hn : 0 < n) (sign : Bool) (z : V) :
    Nat.card (allowedFiber model n sign z) =
      singletonHistogram system n z + Nat.card (signedFiber model n (!sign) z) := by
  classical
  by_cases one : n = 1
  · subst n
    have noCut (s : Bool) (π : Avoider 1) : ¬ HasProperCut s π.val := by
      rintro ⟨cut, positive, proper, _⟩
      omega
    let : IsEmpty (signedFiber model 1 (!sign) z) :=
      ⟨fun π => noCut (!sign) π.val.val π.val.property⟩
    have all_one (π : Avoider 1) : model.profile π.val = system.leaf := by
      rw [show π = identityAvoider 1 from Subsingleton.elim _ _, model.leaf_eq]
    rw [Nat.card_of_isEmpty (α := signedFiber model 1 (!sign) z), Nat.add_zero]
    by_cases leaf : z = system.leaf
    · subst z
      have sample : allowedFiber model 1 sign system.leaf :=
        ⟨⟨identityAvoider 1, noCut sign _⟩, model.leaf_eq⟩
      simpa [singletonHistogram] using Nat.card_of_subsingleton sample
    · let : IsEmpty (allowedFiber model 1 sign z) :=
        ⟨fun π => leaf (π.property.symm.trans (all_one π.val.val))⟩
      simp [singletonHistogram, leaf]
  · obtain ⟨_, _, _, _, _, _, _, _, signLaw⟩ :=
      endpoint_history_count_kernel (EndpointHistory.stop none n)
    let flip : Indecomposable sign n ≃ ProperSigned (!sign) n :=
      Equiv.subtypeEquivRight (fun π => by
        simpa [Allowed] using signLaw (!sign) (by omega) π)
    simpa [singletonHistogram, one] using
      Nat.card_congr (flip.subtypeEquiv (fun _ => Iff.rfl) :
        allowedFiber model n sign z ≃ signedFiber model n (!sign) z)

private theorem all_card (n : ℕ) (hn : 0 < n) (z : V) :
    Nat.card (allFiber model n z) =
      singletonHistogram system n z + Nat.card (signedFiber model n false z) +
        Nat.card (signedFiber model n true z) := by
  classical
  let cut (π : allFiber model n z) := HasProperCut false π.val.val
  let direct : {π : allFiber model n z // cut π} ≃ signedFiber model n false z :=
    ⟨fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩,
      fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  let indecomp : {π : allFiber model n z // ¬cut π} ≃ allowedFiber model n false z :=
    ⟨fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩,
      fun π => ⟨⟨π.val.val, π.property⟩, π.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl cut), Nat.card_sum, Nat.card_congr direct,
    Nat.card_congr indecomp, allowed_card model n hn false z]
  simp only [Bool.not_false]
  ac_rfl

/-- Every signed histogram entry counts the actual signed avoiders with that vector. -/
theorem signedHistogram_eq_card (n : ℕ) (sign : Bool) (z : V) :
    signedHistogram system n sign z =
      Nat.card {π : ProperSigned sign n // model.profile π.val.val = z} := by
  change signedHistogram system n sign z = Nat.card (signedFiber model n sign z)
  induction n using Nat.strong_induction_on generalizing sign z with
  | h n ih =>
    rw [signedHistogram.eq_def, signed_card_step model]
    apply Finset.sum_congr rfl
    intro cut _
    have bounds := Finset.mem_Ioo.mp cut.property
    have rightPositive : 0 < n - cut.val := by omega
    have rightSmaller : n - cut.val < n := by omega
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [allowed_card model _ bounds.1, all_card model _ rightPositive,
      ih _ bounds.2 (!sign) u, ih _ rightSmaller false v, ih _ rightSmaller true v]

/-- At positive sizes the total histogram counts all actual avoiders in its fiber. -/
theorem histogram_eq_card (n : ℕ) (hn : 0 < n) (z : V) :
    histogram system n z = Nat.card {π : Avoider n // model.profile π.val = z} := by
  change histogram system n z = Nat.card (allFiber model n z)
  rw [histogram, all_card model n hn, signedHistogram_eq_card model n false z,
    signedHistogram_eq_card model n true z]

private theorem signedHistogram_small (n : ℕ) (small : n ≤ 1) (sign : Bool) (z : V) :
    signedHistogram system n sign z = 0 := by
  rw [signedHistogram.eq_def]
  let : IsEmpty (↥(Finset.Ioo 0 n)) := ⟨fun cut => by
    have bounds := Finset.mem_Ioo.mp cut.property
    omega⟩
  exact Fintype.sum_empty _

/-- The degree-zero histogram has zero mass, even though the raw carrier contains the empty
permutation. -/
theorem histogram_zero (z : V) : histogram system 0 z = 0 := by
  simp [histogram, singletonHistogram, signedHistogram_small 0 (by decide : 0 ≤ 1)]

/-- An exact increasing-mesh readout on the marking vector gives the literal occurrence
count distribution, with zero mass at degree zero. -/
theorem coefficient_eq_literal (mask : Finset (ℕ × ℕ)) (readout : V → ℕ)
    (readout_eq : ∀ {n} (_ : 0 < n) (π : Avoider n),
      readout (model.profile π.val) = occ mask π.val)
    (n k : ℕ) :
    coefficient system readout n k = literalCoefficient mask n k := by
  by_cases zero : n = 0
  · subst n
    simp [coefficient, literalCoefficient, histogram_zero]
  have hn : 0 < n := Nat.pos_of_ne_zero zero
  calc
    coefficient system readout n k =
        ∑ z ∈ system.domain n, if readout z = k then Nat.card (allFiber model n z) else 0 := by
      unfold coefficient
      apply Finset.sum_congr rfl
      intro z _
      rw [histogram_eq_card model n hn]
    _ = Nat.card {π : Avoider n // readout (model.profile π.val) = k} :=
      (card_by_profile (fun π : Avoider n => model.profile π.val) _ (model.mem_domain hn)
        (fun z => readout z = k)).symm
    _ = literalCoefficient mask n k := by
      rw [literalCoefficient, ite_eq_right zero]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun π => by rw [readout_eq hn π]))

/-- Occupied boxes of the nonselected points, in the coordinates used by `occ`. -/
def pairBoxes {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : Finset (ℕ × ℕ) :=
  ((Finset.univ.erase i).erase j).image (box π i j)

private theorem occurrence_iff_disjoint {n : ℕ} (π : Equiv.Perm (Fin n))
    (mask : Finset (ℕ × ℕ)) (i j : Fin n) :
    IsOccurrence mask π i j ↔ i < j ∧ π i < π j ∧ Disjoint (pairBoxes π i j) mask := by
  rw [IsOccurrence, Finset.disjoint_left]
  constructor
  · rintro ⟨positions, values, empty⟩
    refine ⟨positions, values, ?_⟩
    intro c occupied shaded
    obtain ⟨r, h, rfl⟩ := Finset.mem_image.mp occupied
    have others : r ≠ j ∧ r ≠ i := by simpa using h
    exact empty r others.2 others.1 shaded
  · rintro ⟨positions, values, empty⟩
    refine ⟨positions, values, ?_⟩
    intro r first last
    exact empty (Finset.mem_image.mpr ⟨r, by simp [first, last], rfl⟩)

def meshAccept {Q : Type*} (increasingPair : Q → Bool)
    (occupied : Q → Finset (ℕ × ℕ)) (mask : Finset (ℕ × ℕ)) (q : Q) : Bool :=
  increasingPair q && decide (Disjoint (occupied q) mask)

/-- Combining the readout and least-cut transport gives all coefficients for every mask
from one state model with the exact increasing-pair tag and occupied boxes. -/
theorem coefficient_eq_literal_of_markings {Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq (Q → ℕ)] {vectors : VectorSystem (Q → ℕ)} (realization : Realization vectors)
    (state : {n : ℕ} → Equiv.Perm (Fin n) → MarkedPositions n → Q)
    (profile_eq : ∀ {n} (π : Avoider n), realization.profile π.val = stateCounts (state π.val))
    (increasingPair : Q → Bool) (occupied : Q → Finset (ℕ × ℕ))
    (tag_eq : ∀ {n} (_ : 0 < n) (π : Avoider n) (m : MarkedPositions n),
      increasingPair (state π.val m) = true ↔
        ∃ ij : Fin n × Fin n, m.val = {ij.1, ij.2} ∧ ij.1 < ij.2 ∧ π.val ij.1 < π.val ij.2)
    (boxes_eq : ∀ {n} (_ : 0 < n) (π : Avoider n) (m : MarkedPositions n)
      (i j : Fin n), i < j → m.val = {i, j} → occupied (state π.val m) = pairBoxes π.val i j)
    (mask : Finset (ℕ × ℕ)) (n k : ℕ) :
    coefficient vectors (maskReadout (meshAccept increasingPair occupied mask)) n k =
      literalCoefficient mask n k := by
  apply coefficient_eq_literal realization mask
  intro size positive π
  rw [profile_eq π]
  apply maskReadout_eq_occ
  intro m
  simp only [meshAccept, Bool.and_eq_true, decide_eq_true_eq, tag_eq positive π m]
  constructor
  · rintro ⟨⟨ij, marks, positions, values⟩, empty⟩
    refine ⟨ij, marks, (occurrence_iff_disjoint π.val mask ij.1 ij.2).mpr ⟨positions, values, ?_⟩⟩
    rwa [boxes_eq positive π m ij.1 ij.2 positions marks] at empty
  · rintro ⟨ij, marks, occurrence⟩
    obtain ⟨positions, values, empty⟩ :=
      (occurrence_iff_disjoint π.val mask ij.1 ij.2).mp occurrence
    exact ⟨⟨ij, marks, positions, values⟩,
      (boxes_eq positive π m ij.1 ij.2 positions marks).symm ▸ empty⟩

/-- The registered recurrence uses the degree-mass domains and the partial-state convolution. -/
def markingVectorSystem {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq (Q → ℕ)]
    (degree : Q → ℕ) (leaf : Q → ℕ) (transition : Bool → Q → Q → Option Q) :
    VectorSystem (Q → ℕ) where
  domain := vectorDomain degree
  leaf := leaf
  transform sign := vectorConvolution (transition sign)

/-- The coefficient recurrence specialized to a proved system of marking states. -/
theorem coefficient_eq_literal_of_transitions {Q : Type*} [Fintype Q] [DecidableEq Q]
    [DecidableEq (Q → ℕ)] (degree : Q → ℕ) (degree_le : ∀ q, degree q ≤ 2)
    (transition : Bool → Q → Q → Option Q)
    (state : {n : ℕ} → Equiv.Perm (Fin n) → MarkedPositions n → Q)
    (degree_eq : ∀ {n} (π : Equiv.Perm (Fin n)) (m : MarkedPositions n),
      degree (state π m) = m.val.card)
    (defined : ∀ sign a b, (transition sign a b).isSome ↔ degree a + degree b ≤ 2)
    (transport : ∀ {i j} (_ : 0 < i) (_ : 0 < j) (sign : Bool) (α : Avoider i) (β : Avoider j)
      (m : MarkedPositions (i + j)),
        transition sign (state α.val (splitMarkings i j m).val.1)
          (state β.val (splitMarkings i j m).val.2) = some (state (blockSum sign α.val β.val) m))
    (increasingPair : Q → Bool) (occupied : Q → Finset (ℕ × ℕ))
    (tag_eq : ∀ {n} (_ : 0 < n) (π : Avoider n) (m : MarkedPositions n),
      increasingPair (state π.val m) = true ↔
        ∃ ij : Fin n × Fin n, m.val = {ij.1, ij.2} ∧ ij.1 < ij.2 ∧ π.val ij.1 < π.val ij.2)
    (boxes_eq : ∀ {n} (_ : 0 < n) (π : Avoider n) (m : MarkedPositions n)
      (i j : Fin n), i < j → m.val = {i, j} → occupied (state π.val m) = pairBoxes π.val i j)
    (mask : Finset (ℕ × ℕ)) (n k : ℕ) :
    coefficient (markingVectorSystem degree (singletonVector (state (identityAvoider 1).val)) transition)
      (maskReadout (meshAccept increasingPair occupied mask)) n k = literalCoefficient mask n k := by
  let realization : Realization (markingVectorSystem degree (singletonVector (state (identityAvoider 1).val)) transition) :=
    { profile := fun π => stateCounts (state π)
      mem_domain := fun _ π =>
        stateCounts_mem_vectorDomain degree degree_le (state π.val) (degree_eq π.val)
      leaf_eq := stateCounts_eq_singletonVector _
      block_eq := by
        intro i j hi hj sign α β
        apply block_stateCounts (state α.val) (state β.val) (state (blockSum sign α.val β.val))
          (transition sign) _ (transport hi hj sign α β)
        intro a b
        rw [defined, degree_eq, degree_eq] }
  exact coefficient_eq_literal_of_markings realization state (fun _ => rfl)
    increasingPair occupied tag_eq boxes_eq mask n k

end D5.S3.Combinatorics.MeshPattern.SeparableHistogram
