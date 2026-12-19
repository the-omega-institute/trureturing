/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Realization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simple subdivisions of the listed tricyclic cores. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Lengths
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.CoreSupport
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.DartQuadratic
import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.SourceMetric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- The branch vertices have consecutive labels in every listed row. -/
abbrev Branch (c : Core) := {v : Fin 4 // v.val < (endpoints c).size - 2}

/-- Interior vertices carry their own edge label, even for loops and parallel edges. -/
abbrev RealizedVertex (c : Core) (x : Edge c → ℕ) :=
  Branch c ⊕ (Σ e : Edge c, Fin (x e - 1))

private theorem ends_bounds (c : Core) (e : Edge c) :
    (ends c e).1.val < (endpoints c).size - 2 ∧
      (ends c e).2.val < (endpoints c).size - 2 ∧ (ends c e).1 ≤ (ends c e).2 := by
  revert e
  fin_cases c <;> decide +kernel

def leftBranch (c : Core) (e : Edge c) : Branch c := ⟨_, (ends_bounds c e).1⟩

def rightBranch (c : Core) (e : Edge c) : Branch c := ⟨_, (ends_bounds c e).2.1⟩

variable {c : Core} {x : Edge c → ℕ}

/-- Position zero and position `x e` are endpoints. The intervening positions are
distinct vertices in the edge's private interior. -/
def strandVertex (c : Core) (x : Edge c → ℕ) (e : Edge c) (k : ℕ) :
    RealizedVertex c x :=
  if hk : k = 0 then .inl (leftBranch c e)
  else if h : k < x e then .inr ⟨e, ⟨k - 1, by omega⟩⟩
  else .inl (rightBranch c e)

private theorem point_zero (e : Edge c) :
    strandVertex c x e 0 = .inl (leftBranch c e) := by simp [strandVertex]

private theorem point_last (e : Edge c) (h : 0 < x e) :
    strandVertex c x e (x e) = .inl (rightBranch c e) := by
  simp [strandVertex, h.ne']

private theorem point_internal (e : Edge c) {k : ℕ} (hk : 0 < k) (hl : k < x e) :
    strandVertex c x e k = .inr ⟨e, ⟨k - 1, by omega⟩⟩ := by
  simp [strandVertex, hk.ne', hl]

private theorem point_internal_eq {e f : Edge c} {k l : ℕ}
    (hk : 0 < k) (hk' : k < x e)
    (h : strandVertex c x e k = strandVertex c x f l) :
    e = f ∧ k = l := by
  rw [point_internal e hk hk'] at h
  by_cases hl : l = 0
  · simp [strandVertex, hl] at h
  by_cases hl' : l < x f
  · rw [point_internal f (Nat.pos_of_ne_zero hl) hl'] at h
    have he : e = f := congrArg Sigma.fst (Sum.inr.inj h)
    subst f
    have heq : k - 1 = l - 1 := by
      have hs := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
      exact congrArg Fin.val (eq_of_heq hs)
    refine ⟨rfl, ?_⟩
    have hlpos := Nat.pos_of_ne_zero hl
    omega
  · simp [strandVertex, hl, hl'] at h

private theorem point_eq_boundary {e f : Edge c} {k l : ℕ}
    (hk : k ≤ x e) (hl : l ≤ x f)
    (h : strandVertex c x e k = strandVertex c x f l) :
    (k = 0 ∨ k = x e) ∧ (l = 0 ∨ l = x f) ∨ e = f ∧ k = l := by
  by_cases hi : 0 < k ∧ k < x e
  · exact Or.inr (point_internal_eq hi.1 hi.2 h)
  by_cases hj : 0 < l ∧ l < x f
  · obtain ⟨he, heq⟩ := point_internal_eq hj.1 hj.2 h.symm
    exact Or.inr ⟨he.symm, heq.symm⟩
  exact Or.inl ⟨by omega, by omega⟩

private theorem unit_nonloop (hx : AdmissibleLengths c x) {e : Edge c} (h : x e ≤ 2) :
    leftBranch c e ≠ rightBranch c e := by
  intro he
  have := hx.2.1 e (congrArg Subtype.val he)
  omega

private theorem unit_unique (hx : AdmissibleLengths c x) {e f : Edge c}
    (he : x e = 1) (hf : x f = 1)
    (h₀ : leftBranch c e = leftBranch c f) (h₁ : rightBranch c e = rightBranch c f) :
    e = f :=
  hx.2.2 e f (Prod.ext (congrArg Subtype.val h₀) (congrArg Subtype.val h₁)) he hf

private theorem segments_injective (hx : AdmissibleLengths c x) {e f : Edge c}
    {k l : ℕ} (hk : k < x e) (hl : l < x f)
    (h₀ : strandVertex c x e k = strandVertex c x f l)
    (h₁ : strandVertex c x e (k+1) = strandVertex c x f (l+1)) :
    e = f ∧ k = l := by
  rcases point_eq_boundary hk.le hl.le h₀ with h | h
  · have hk₀ : k = 0 := by omega
    have hl₀ : l = 0 := by omega
    rcases point_eq_boundary (by omega : k+1 ≤ x e) (by omega : l+1 ≤ x f) h₁ with h' | h'
    · have he : x e = 1 := by omega
      have hf : x f = 1 := by omega
      subst k l
      rw [point_zero, point_zero] at h₀
      have h₁e : strandVertex c x e (0+1) = .inl (rightBranch c e) := by
        simpa only [he] using (point_last (x := x) e hk)
      have h₁f : strandVertex c x f (0+1) = .inl (rightBranch c f) := by
        simpa only [hf] using (point_last (x := x) f hl)
      rw [h₁e, h₁f] at h₁
      exact ⟨unit_unique hx he hf (Sum.inl.inj h₀) (Sum.inl.inj h₁), rfl⟩
    · exact ⟨h'.1, by omega⟩
  · exact h

private theorem segments_not_reverse (hx : AdmissibleLengths c x) {e f : Edge c}
    {k l : ℕ} (hk : k < x e) (hl : l < x f)
    (h₀ : strandVertex c x e k = strandVertex c x f (l+1))
    (h₁ : strandVertex c x e (k+1) = strandVertex c x f l) : False := by
  rcases point_eq_boundary hk.le (by omega : l+1 ≤ x f) h₀ with h | h
  · have hk₀ : k = 0 := by omega
    have hf₁ : l+1 = x f := by omega
    rcases point_eq_boundary (by omega : k+1 ≤ x e) hl.le h₁ with h' | h'
    · have he : x e = 1 := by omega
      have hf : x f = 1 := by omega
      have hl₀ : l = 0 := by omega
      subst k l
      have h₁e : strandVertex c x e (0+1) = .inl (rightBranch c e) := by
        simpa only [he] using (point_last (x := x) e hk)
      have h₁f : strandVertex c x f (0+1) = .inl (rightBranch c f) := by
        simpa only [hf] using (point_last (x := x) f hl)
      rw [point_zero, h₁f] at h₀
      rw [h₁e, point_zero] at h₁
      have hleft := congrArg Subtype.val (Sum.inl.inj h₀)
      have hright := congrArg Subtype.val (Sum.inl.inj h₁)
      change (ends c e).1 = (ends c f).2 at hleft
      change (ends c e).2 = (ends c f).1 at hright
      have horder := (ends_bounds c e).2.2
      have horder' := (ends_bounds c f).2.2
      have heq : (ends c e).1 = (ends c e).2 := le_antisymm horder (by rwa [hright, hleft])
      have := hx.2.1 e heq
      omega
    · obtain ⟨rfl, heq⟩ := h'
      have hlen : x e = 2 := by omega
      rw [hk₀, point_zero, hf₁, point_last e (by omega)] at h₀
      exact unit_nonloop hx (by omega : x e ≤ 2) (Sum.inl.inj h₀)
  · obtain ⟨rfl, heq⟩ := h
    rcases point_eq_boundary (by omega : k+1 ≤ x e) hl.le h₁ with h' | h'
    · have he : x e = k+1 := by omega
      have hl₀ : l = 0 := by omega
      have hlen : x e = 2 := by omega
      rw [← he, point_last e (by omega), hl₀, point_zero] at h₁
      exact unit_nonloop hx (by omega : x e ≤ 2) (Sum.inl.inj h₁).symm
    · omega

/-- Adjacency means consecutive positions on one of the strands, in either direction. -/
def realization (c : Core) (x : Edge c → ℕ) (hx : AdmissibleLengths c x) :
    SimpleGraph (RealizedVertex c x) where
  Adj u v := ∃ (e : Edge c) (k : Fin (x e)),
    (u = strandVertex c x e k ∧ v = strandVertex c x e (k.val + 1)) ∨
    (v = strandVertex c x e k ∧ u = strandVertex c x e (k.val + 1))
  symm := by
    constructor
    rintro u v ⟨e, k, h | h⟩
    · exact ⟨e, k, Or.inr h⟩
    · exact ⟨e, k, Or.inl h⟩
  loopless := by
    constructor
    rintro u ⟨e, k, h | h⟩
    · exact segments_not_reverse hx k.isLt k.isLt (h.1.symm.trans h.2) (h.2.symm.trans h.1)
    · exact segments_not_reverse hx k.isLt k.isLt (h.1.symm.trans h.2) (h.2.symm.trans h.1)

instance (hx : AdmissibleLengths c x) : DecidableRel (realization c x hx).Adj := by
  intro u v
  unfold realization
  infer_instance


private theorem edge_of_dart (e : Edge c) (o : Fin 2) :
    dartEdge c (dart c e o) = e :=
  congrArg Prod.fst ((dartEquiv c).left_inv (e, o))

private theorem orientation_of_dart (e : Edge c) (o : Fin 2) :
    orientation c (dart c e o) = o :=
  congrArg Prod.snd ((dartEquiv c).left_inv (e, o))

private theorem dart_eta (a : Dart c) :
    dart c (dartEdge c a) (orientation c a) = a :=
  (dartEquiv c).right_inv a

private theorem reverse_orientation (a : Dart c) :
    orientation c (reverse c a) = 1 - orientation c a := by
  unfold reverse
  rw [orientation_of_dart]

private theorem orientation_reverse_zero (a : Dart c) :
    orientation c (reverse c a) = 0 ↔ orientation c a ≠ 0 := by
  rw [reverse_orientation]
  generalize orientation c a = o
  fin_cases o <;> decide

/-- The vertex at the entry of a directed strand. -/
def tailBranch (c : Core) (a : Dart c) : Branch c :=
  if orientation c a = 0 then leftBranch c (dartEdge c a) else rightBranch c (dartEdge c a)

@[simp] theorem tailBranch_val (a : Dart c) : (tailBranch c a).val = tail c a := by
  simp [tailBranch, tail, leftBranch, rightBranch]
  split <;> rfl

/-- The direction-sensitive position on an unoriented subdivided edge. -/
def directedVertex (c : Core) (x : Edge c → ℕ) (a : Dart c) (k : ℕ) :
    RealizedVertex c x :=
  if orientation c a = 0 then strandVertex c x (dartEdge c a) k
  else strandVertex c x (dartEdge c a) (dartLength c x a - k)

abbrev RealizedState (c : Core) (x : Edge c → ℕ) :=
  ExpandedChain.State (dartLength c x)

private theorem directed_zero (hx : AdmissibleLengths c x) (a : Dart c) :
    directedVertex c x a 0 = .inl (tailBranch c a) := by
  have hp : 0 < dartLength c x a := hx.1 _
  by_cases h : orientation c a = 0
  · simp [directedVertex, tailBranch, h, point_zero]
  · simp only [directedVertex, h, ite_false, Nat.sub_zero, tailBranch]
    exact point_last _ hp

private theorem directed_reverse (a : Dart c) {k : ℕ} (hk : k ≤ dartLength c x a) :
    directedVertex c x (reverse c a) (dartLength c x a - k) =
      directedVertex c x a k := by
  have he := (reverse_spec c a).2.2.1
  have hl : dartLength c x (reverse c a) = dartLength c x a := by simp [dartLength, he]
  simp only [directedVertex, orientation_reverse_zero, he, hl]
  by_cases h : orientation c a = 0
  · simp [h, show dartLength c x a - (dartLength c x a - k) = k by omega]
  · simp [h]

private theorem directed_last (hx : AdmissibleLengths c x) (a : Dart c) :
    directedVertex c x a (dartLength c x a) = .inl (tailBranch c (reverse c a)) := by
  simpa [directed_zero hx] using (directed_reverse (x := x) a (k := dartLength c x a) le_rfl).symm

private theorem directed_internal (a : Dart c) {k : ℕ}
    (hk : 0 < k) (hl : k < dartLength c x a) :
    ∃ i : Fin (x (dartEdge c a) - 1),
      directedVertex c x a k = .inr ⟨dartEdge c a, i⟩ := by
  by_cases h : orientation c a = 0
  · exact ⟨_, by simp only [directedVertex, h, ite_true]; exact point_internal _ hk hl⟩
  · have h₀ : 0 < dartLength c x a - k := by omega
    have h₁ : dartLength c x a - k < dartLength c x a := by omega
    exact ⟨_, by simp only [directedVertex, h, ite_false]; exact point_internal _ h₀ h₁⟩

private def stateAt (e : Edge c) (o : Fin 2) (k : Fin (x e)) : RealizedState c x :=
  ⟨dart c e o, ⟨k.val, by simp [dartLength, edge_of_dart]⟩⟩

private theorem stateAt_eta (a : RealizedState c x) :
    stateAt (dartEdge c a.1) (orientation c a.1) a.2 = a := by
  rcases a with ⟨a, k⟩
  unfold stateAt
  apply Sigma.ext
  · exact dart_eta a
  · exact (Fin.heq_ext_iff (congrArg (dartLength c x) (dart_eta a))).mpr rfl

private theorem stateAt_cases (a : RealizedState c x) :
    ∃ e o k, stateAt e o k = a :=
  ⟨dartEdge c a.1, orientation c a.1, a.2, stateAt_eta a⟩

private theorem pair_of_stateAt_zero (e : Edge c) (k : Fin (x e)) :
    (directedVertex c x (stateAt e 0 k).1 (stateAt e 0 k).2.val,
      directedVertex c x (stateAt e 0 k).1 ((stateAt e 0 k).2.val+1)) =
      (strandVertex c x e k, strandVertex c x e (k.val+1)) := by
  simp [stateAt, directedVertex, edge_of_dart, orientation_of_dart]

private theorem pair_of_stateAt_one (e : Edge c) (k : Fin (x e)) :
    (directedVertex c x (stateAt e 1 k).1 (stateAt e 1 k).2.val,
      directedVertex c x (stateAt e 1 k).1 ((stateAt e 1 k).2.val+1)) =
      (strandVertex c x e (x e - (k.val+1) + 1),
        strandVertex c x e (x e - (k.val+1))) := by
  simp only [stateAt, directedVertex, edge_of_dart, orientation_of_dart,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, dartLength]
  rw [show x e - k.val = x e - (k.val+1) + 1 by have := k.isLt; omega]

private def directedPair (a : RealizedState c x) : RealizedVertex c x × RealizedVertex c x :=
  (directedVertex c x a.1 a.2.val, directedVertex c x a.1 (a.2.val+1))

private theorem directedPair_injective (hx : AdmissibleLengths c x) :
    Function.Injective (directedPair (c := c) (x := x)) := by
  intro a b hab
  obtain ⟨e, o, k, rfl⟩ := stateAt_cases a
  obtain ⟨f, p, l, rfl⟩ := stateAt_cases b
  -- The pair equations distinguish the two directions, including cycles at a loop.
  fin_cases o <;> fin_cases p
  · change directedPair (stateAt e 0 k) = directedPair (stateAt f 0 l) at hab
    rw [show directedPair (stateAt e 0 k) = _ from pair_of_stateAt_zero e k,
      show directedPair (stateAt f 0 l) = _ from pair_of_stateAt_zero f l] at hab
    obtain ⟨rfl, hk⟩ := segments_injective hx k.isLt l.isLt
      (congrArg Prod.fst hab) (congrArg Prod.snd hab)
    have : k = l := Fin.ext hk
    subst l
    rfl
  · change directedPair (stateAt e 0 k) = directedPair (stateAt f 1 l) at hab
    rw [show directedPair (stateAt e 0 k) = _ from pair_of_stateAt_zero e k,
      show directedPair (stateAt f 1 l) = _ from pair_of_stateAt_one f l] at hab
    exact (segments_not_reverse hx k.isLt (by have := l.isLt; omega)
      (congrArg Prod.fst hab) (congrArg Prod.snd hab)).elim
  · change directedPair (stateAt e 1 k) = directedPair (stateAt f 0 l) at hab
    rw [show directedPair (stateAt e 1 k) = _ from pair_of_stateAt_one e k,
      show directedPair (stateAt f 0 l) = _ from pair_of_stateAt_zero f l] at hab
    exact (segments_not_reverse hx l.isLt (by have := k.isLt; omega)
      (congrArg Prod.fst hab.symm) (congrArg Prod.snd hab.symm)).elim
  · change directedPair (stateAt e 1 k) = directedPair (stateAt f 1 l) at hab
    rw [show directedPair (stateAt e 1 k) = _ from pair_of_stateAt_one e k,
      show directedPair (stateAt f 1 l) = _ from pair_of_stateAt_one f l] at hab
    obtain ⟨rfl, hk⟩ := segments_injective hx
      (by have := k.isLt; omega) (by have := l.isLt; omega)
      (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    have : k = l := Fin.ext (by have := k.isLt; have := l.isLt; omega)
    subst l
    rfl

private theorem directedPair_adj (hx : AdmissibleLengths c x) (a : RealizedState c x) :
    (realization c x hx).Adj (directedPair a).1 (directedPair a).2 := by
  obtain ⟨e, o, k, rfl⟩ := stateAt_cases a
  fin_cases o
  · change (realization c x hx).Adj (directedPair (stateAt e 0 k)).1 (directedPair (stateAt e 0 k)).2
    rw [show directedPair (stateAt e 0 k) = _ from pair_of_stateAt_zero e k]
    exact ⟨e, k, Or.inl ⟨rfl, rfl⟩⟩
  · change (realization c x hx).Adj (directedPair (stateAt e 1 k)).1 (directedPair (stateAt e 1 k)).2
    rw [show directedPair (stateAt e 1 k) = _ from pair_of_stateAt_one e k]
    exact ⟨e, ⟨x e - (k.val+1), by have := k.isLt; omega⟩, Or.inr ⟨rfl, rfl⟩⟩

private def labelFun (hx : AdmissibleLengths c x) (a : RealizedState c x) :
    (realization c x hx).Dart := ⟨directedPair a, directedPair_adj hx a⟩

/-- Each directed segment occurs exactly once, giving the full graph dart space. -/
noncomputable def strandLabel (hx : AdmissibleLengths c x) :
    RealizedState c x ≃ (realization c x hx).Dart :=
  Equiv.ofBijective (labelFun hx) ⟨
    fun _ _ h => directedPair_injective hx (congrArg SimpleGraph.Dart.toProd h), by
      intro d
      obtain ⟨e, k, h | h⟩ := d.adj
      · refine ⟨stateAt e 0 k, SimpleGraph.Dart.ext _ _ ?_⟩
        change directedPair (stateAt e 0 k) = d.toProd
        rw [show directedPair (stateAt e 0 k) = _ from pair_of_stateAt_zero e k]
        exact Prod.ext h.1.symm h.2.symm
      · have hk := k.isLt
        let l : Fin (x e) := ⟨x e - (k.val+1), by omega⟩
        refine ⟨stateAt e 1 l, SimpleGraph.Dart.ext _ _ ?_⟩
        change directedPair (stateAt e 1 l) = d.toProd
        rw [show directedPair (stateAt e 1 l) = _ from pair_of_stateAt_one e l]
        have hl : x e - (l.val+1) = k.val := by dsimp [l]; omega
        rw [hl]
        exact Prod.ext h.2.symm h.1.symm⟩

@[simp] theorem strandLabel_fst (hx : AdmissibleLengths c x) (a : RealizedState c x) :
    (strandLabel hx a).fst = directedVertex c x a.1 a.2.val := rfl

@[simp] theorem strandLabel_snd (hx : AdmissibleLengths c x) (a : RealizedState c x) :
    (strandLabel hx a).snd = directedVertex c x a.1 (a.2.val+1) := rfl


/-- A directed strand starts at its core endpoint. -/
theorem strand_entry (hx : AdmissibleLengths c x) (a : RealizedState c x)
    (ha : a.2.val = 0) :
    (strandLabel hx a).fst = .inl (tailBranch c a.1) := by
  rw [strandLabel_fst, ha, directed_zero hx]

/-- The terminal segment arrives at the other core endpoint. -/
theorem strand_exit (hx : AdmissibleLengths c x) (a : RealizedState c x)
    (ha : ¬ a.2.val + 1 < dartLength c x a.1) :
    (strandLabel hx a).snd = .inl (tailBranch c (reverse c a.1)) := by
  have hl := a.2.isLt
  rw [strandLabel_snd, show a.2.val+1 = dartLength c x a.1 by omega, directed_last hx]

/-- All other starts lie in the strand's private interior. -/
theorem strand_interior_start (hx : AdmissibleLengths c x) (a : RealizedState c x)
    (ha : a.2.val ≠ 0) :
    ∃ i : Fin (x (dartEdge c a.1)-1), (strandLabel hx a).fst = .inr ⟨dartEdge c a.1, i⟩ :=
  directed_internal a.1 (Nat.pos_of_ne_zero ha) a.2.isLt

/-- Reversing a segment exchanges both dart direction and its position. -/
theorem strand_reversal (hx : AdmissibleLengths c x) (a : RealizedState c x) :
    let b : RealizedState c x :=
      ⟨reverse c a.1, ⟨dartLength c x a.1 - (a.2.val+1), by
        have h := a.2.isLt
        have he := (reverse_spec c a.1).2.2.1
        simp only [dartLength, he] at *
        omega⟩⟩
    (strandLabel hx a).symm = strandLabel hx b := by
  dsimp only
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · change directedVertex c x a.1 (a.2.val+1) =
      directedVertex c x (reverse c a.1) (dartLength c x a.1 - (a.2.val+1))
    exact (directed_reverse a.1 (by have := a.2.isLt; omega)).symm
  · change directedVertex c x a.1 a.2.val =
      directedVertex c x (reverse c a.1) (dartLength c x a.1 - (a.2.val+1) + 1)
    rw [show dartLength c x a.1 - (a.2.val+1) + 1 = dartLength c x a.1 - a.2.val by
      have := a.2.isLt
      omega, directed_reverse a.1 a.2.isLt.le]

private theorem degree_eq_fiber_card (hx : AdmissibleLengths c x)
    (v : RealizedVertex c x) :
    (realization c x hx).degree v =
      Fintype.card {a : RealizedState c x // (strandLabel hx a).fst = v} := by
  classical
  rw [← (realization c x hx).dart_fst_fiber_card_eq_degree v, ← Fintype.card_subtype]
  exact Fintype.card_congr ((strandLabel hx).subtypeEquiv (fun _ => Iff.rfl)).symm

/-- The degree of a branch vertex is its full core dart-incidence count. -/
theorem branch_degree (hx : AdmissibleLengths c x) (v : Branch c) :
    (realization c x hx).degree (.inl v) = degree c v.val := by
  classical
  rw [degree_eq_fiber_card hx]
  unfold degree
  rw [← Fintype.card_subtype]
  let f : {a : RealizedState c x // (strandLabel hx a).fst = .inl v} →
      {a : Dart c // tail c a = v.val} := fun a => ⟨a.val.1, by
        by_cases ha : a.val.2.val = 0
        · have h := (strand_entry hx a.val ha).symm.trans a.property
          simpa using congrArg Subtype.val (Sum.inl.inj h)
        · obtain ⟨i, hi⟩ := strand_interior_start hx a.val ha
          have h := a.property.symm.trans hi
          cases h⟩
  apply Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b h
    have hzero (a : {a : RealizedState c x // (strandLabel hx a).fst = .inl v}) :
        a.val.2.val = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := strand_interior_start hx a.val hn
      have h := a.property.symm.trans hi
      cases h
    have hab : a.val.1 = b.val.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply Sigma.ext hab
    exact (Fin.heq_ext_iff (congrArg (dartLength c x) hab)).mpr ((hzero a).trans (hzero b).symm)
  · intro a
    have hp : 0 < dartLength c x a.val := hx.1 _
    let b : RealizedState c x := ⟨a.val, ⟨0, hp⟩⟩
    have hb : (strandLabel hx b).fst = .inl v := by
      rw [strand_entry hx b rfl]
      apply congrArg Sum.inl
      apply Subtype.ext
      simpa [b] using a.property
    exact ⟨⟨b, hb⟩, Subtype.ext rfl⟩

/-- Interior vertices have precisely the two outgoing directions on their own strand. -/
theorem interior_degree (hx : AdmissibleLengths c x) (e : Edge c) (i : Fin (x e-1)) :
    (realization c x hx).degree (.inr ⟨e, i⟩) = 2 := by
  classical
  rw [degree_eq_fiber_card hx]
  have hi := i.isLt
  let pos (o : Fin 2) : Fin (x e) :=
    ⟨if o = 0 then i.val+1 else x e - (i.val+1), by split <;> omega⟩
  have hpoint : strandVertex c x e (i.val+1) = .inr ⟨e, i⟩ := by
    rw [point_internal e (by omega) (by omega)]
    congr 2
  let f : Fin 2 → {a : RealizedState c x // (strandLabel hx a).fst = .inr ⟨e, i⟩} :=
    fun o => ⟨stateAt e o (pos o), by
      fin_cases o
      · change directedVertex c x (dart c e 0) (pos 0).val = _
        simpa [directedVertex, edge_of_dart, orientation_of_dart, pos] using hpoint
      · change directedVertex c x (dart c e 1) (pos 1).val = _
        simp only [directedVertex, edge_of_dart, orientation_of_dart,
          show (1 : Fin 2) ≠ 0 by decide, ite_false, dartLength, pos]
        rw [show x e - (x e - (i.val+1)) = i.val+1 by omega, hpoint]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro o p h
      have hd : dart c e o = dart c e p := congrArg (fun a => a.val.1) h
      simpa [orientation_of_dart] using congrArg (orientation c) hd
    · intro a
      obtain ⟨b, ha⟩ := a
      obtain ⟨g, o, k, rfl⟩ := stateAt_cases b
      fin_cases o
      · change directedVertex c x (dart c g 0) k.val = _ at ha
        simp only [directedVertex, edge_of_dart, orientation_of_dart, ite_true] at ha
        obtain ⟨rfl, hk⟩ := point_internal_eq (e := e) (k := i.val+1)
          (by omega) (by omega) (hpoint.trans ha.symm)
        refine ⟨0, Subtype.ext ?_⟩
        change stateAt e 0 (pos 0) = stateAt e 0 k
        congr 1
        exact Fin.ext (by simpa [pos] using hk)
      · change directedVertex c x (dart c g 1) k.val = _ at ha
        simp only [directedVertex, edge_of_dart, orientation_of_dart,
          show (1 : Fin 2) ≠ 0 by decide, ite_false, dartLength] at ha
        obtain ⟨rfl, hk⟩ := point_internal_eq (e := e) (k := i.val+1)
          (by omega) (by omega) (hpoint.trans ha.symm)
        refine ⟨1, Subtype.ext ?_⟩
        change stateAt e 1 (pos 1) = stateAt e 1 k
        congr 1
        apply Fin.ext
        simp only [pos, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        have := k.isLt
        omega
  exact (Fintype.card_congr (Equiv.ofBijective f hbij)).symm.trans (Fintype.card_fin 2)


/-- A path step arriving at an interior vertex can continue along the same strand. -/
theorem strand_step (hx : AdmissibleLengths c x) (a : RealizedState c x)
    (ha : a.2.val + 1 < dartLength c x a.1) :
    let b : RealizedState c x := ⟨a.1, ⟨a.2.val+1, ha⟩⟩
    (realization c x hx).degree (strandLabel hx a).snd = 2 ∧
      (strandLabel hx a).snd = (strandLabel hx b).fst ∧
      strandLabel hx b ≠ (strandLabel hx a).symm := by
  dsimp only
  obtain ⟨i, hi⟩ := directed_internal (x := x) a.1 (k := a.2.val+1) (by omega) ha
  refine ⟨?_, rfl, ?_⟩
  · rw [strandLabel_snd, hi, interior_degree hx]
  · intro h
    rw [strand_reversal hx a] at h
    exact (reverse_spec c a.1).2.1
      ((congrArg Sigma.fst ((strandLabel hx).injective h)).symm)

/-- Inside a strand there is exactly one legal successor, advancing one position. -/
theorem strand_internal_legal (hx : AdmissibleLengths c x) (a b : RealizedState c x)
    (ha : a.2.val + 1 < dartLength c x a.1) :
    ((strandLabel hx a).snd = (strandLabel hx b).fst ∧
      strandLabel hx b ≠ (strandLabel hx a).symm) ↔
      b = ⟨a.1, ⟨a.2.val+1, ha⟩⟩ := by
  classical
  let G := realization c x hx
  let next : RealizedState c x := ⟨a.1, ⟨a.2.val+1, ha⟩⟩
  obtain ⟨hdeg, hnext⟩ := strand_step hx a ha
  let out : Finset G.Dart := {z | z.fst = (strandLabel hx a).snd}
  have hcard : out.card = 2 :=
    (G.dart_fst_fiber_card_eq_degree (strandLabel hx a).snd).trans hdeg
  have hrev : (strandLabel hx a).symm ∈ out :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hle : (out.erase (strandLabel hx a).symm).card ≤ 1 := by
    have h := Finset.card_erase_add_one hrev
    omega
  constructor
  · intro hb
    apply (strandLabel hx).injective
    have hbmem : strandLabel hx b ∈ out.erase (strandLabel hx a).symm :=
      Finset.mem_erase.mpr ⟨hb.2, by simp [out, hb.1]⟩
    have hnmem : strandLabel hx next ∈ out.erase (strandLabel hx a).symm :=
      Finset.mem_erase.mpr ⟨hnext.2, by simp [out, hnext.1, next]⟩
    exact Finset.card_le_one_iff.mp hle hbmem hnmem
  · intro hb
    subst b
    exact hnext

/-- At the branch endpoint the allowed successors are exactly the core's legal darts. -/
theorem strand_terminal_legal (hx : AdmissibleLengths c x) (a b : RealizedState c x)
    (ha : ¬ a.2.val + 1 < dartLength c x a.1) :
    ((strandLabel hx a).snd = (strandLabel hx b).fst ∧
      strandLabel hx b ≠ (strandLabel hx a).symm) ↔
      b.2.val = 0 ∧ head c a.1 = tail c b.1 ∧ b.1 ≠ reverse c a.1 := by
  have hlen : dartLength c x a.1 - (a.2.val+1) = 0 := by omega
  by_cases hb : b.2.val = 0
  · have hrev : strandLabel hx b ≠ (strandLabel hx a).symm ↔ b.1 ≠ reverse c a.1 := by
      rw [strand_reversal hx a]
      constructor
      · intro h he
        apply h
        apply congrArg (strandLabel hx)
        apply Sigma.ext he
        exact (Fin.heq_ext_iff (congrArg (dartLength c x) he)).mpr (hb.trans hlen.symm)
      · intro h he
        exact h (congrArg Sigma.fst ((strandLabel hx).injective he))
    rw [strand_exit hx a ha, strand_entry hx b hb, hrev]
    simp only [hb, true_and, Sum.inl.injEq, Subtype.ext_iff, tailBranch_val, head]
  · obtain ⟨i, hi⟩ := strand_interior_start hx b hb
    rw [strand_exit hx a ha, hi]
    simp [hb]

private theorem branch_card (c : Core) :
    Fintype.card (Branch c) = (endpoints c).size - 2 := by
  fin_cases c <;> decide +kernel

private theorem branch_min_degree (c : Core) (v : Branch c) :
    3 ≤ degree c v.val := by
  revert v
  fin_cases c <;> decide +kernel

private theorem branch_has_dart (c : Core) (v : Branch c) : ∃ a : Dart c, tailBranch c a = v := by
  revert v
  fin_cases c <;> decide +kernel

/-- The graph has `m - 2` vertices when the strand lengths sum to `m`. -/
theorem realization_vertex_count (hx : AdmissibleLengths c x) :
    Fintype.card (RealizedVertex c x) + 2 = total c x := by
  rw [Fintype.card_sum, Fintype.card_sigma, branch_card]
  simp only [Fintype.card_fin]
  have hsum : (∑ e : Edge c, (x e - 1)) + (endpoints c).size = total c x := by
    have hs : (∑ _ : Edge c, (1 : ℕ)) = (endpoints c).size := by simp
    calc
      _ = (∑ e : Edge c, (x e - 1)) + ∑ _ : Edge c, (1 : ℕ) :=
        congrArg (fun t => (∑ e : Edge c, (x e - 1)) + t) hs.symm
      _ = total c x := by
        rw [total, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hx.1 e)
  have hcore : 2 ≤ (endpoints c).size := by fin_cases c <;> decide
  omega

/-- The directed-strand equivalence counts every edge twice. -/
theorem realization_edge_count (hx : AdmissibleLengths c x) :
    (realization c x hx).edgeFinset.card = total c x := by
  have h := Fintype.card_congr (strandLabel hx)
  rw [Fintype.card_sigma, (realization c x hx).dart_card_eq_twice_card_edges] at h
  simp only [Fintype.card_fin] at h
  rw [sum_dartLength] at h
  unfold total
  omega

/-- Every vertex has degree at least two. The branch vertices have degree at least three. -/
theorem realization_min_degree (hx : AdmissibleLengths c x) (v : RealizedVertex c x) :
    2 ≤ (realization c x hx).degree v := by
  rcases v with v | ⟨e, i⟩
  · rw [branch_degree hx]
    exact (by decide : 2 ≤ 3).trans (branch_min_degree c v)
  · rw [interior_degree hx]

private theorem reachable_along (hx : AdmissibleLengths c x) (e : Edge c) (k : ℕ)
    (hk : k ≤ x e) :
    (realization c x hx).Reachable (.inl (leftBranch c e)) (strandVertex c x e k) := by
  induction k with
  | zero => rw [point_zero]
  | succ k ih =>
    apply (ih (by omega)).trans
    apply SimpleGraph.Adj.reachable
    exact ⟨e, ⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem branch_reaches_head (hx : AdmissibleLengths c x) (a : Dart c) :
    (realization c x hx).Reachable (.inl (tailBranch c a)) (.inl (tailBranch c (reverse c a))) := by
  have h := reachable_along hx (dartEdge c a) (x (dartEdge c a)) le_rfl
  rw [point_last _ (hx.1 _)] at h
  simp only [tailBranch, orientation_reverse_zero, (reverse_spec c a).2.2.1]
  by_cases ha : orientation c a = 0
  · simpa [ha] using h
  · simpa [ha] using h.symm

private theorem branch_reaches_branch (hx : AdmissibleLengths c x) (a b : Dart c) :
    (realization c x hx).Reachable (.inl (tailBranch c a)) (.inl (tailBranch c b)) := by
  have h := transitionReal_reaches c a b
  induction h with
  | refl => exact .rfl
  | @tail j k hpath hjk ih =>
    apply ih.trans
    have he : head c j = tail c k := by
      by_contra hn
      have hz : transition c j k = 0 := by simp [transition, hn]
      change 0 < ((transition c j k : ℚ) : ℝ) at hjk
      rw [hz, Rat.cast_zero] at hjk
      exact (lt_irrefl 0) hjk
    have hh : tailBranch c (reverse c j) = tailBranch c k := by
      apply Subtype.ext
      simpa [head] using he
    rw [← hh]
    exact branch_reaches_head hx j

/-- The graph is connected, since every strand joins core endpoints and the core
dart support reaches every branch. -/
theorem realization_connected (hx : AdmissibleLengths c x) :
    (realization c x hx).Connected := by
  have hbranch (u v : Branch c) :
      (realization c x hx).Reachable (.inl u) (.inl v) := by
    obtain ⟨a, rfl⟩ := branch_has_dart c u
    obtain ⟨b, rfl⟩ := branch_has_dart c v
    exact branch_reaches_branch hx a b
  have hreach (v : RealizedVertex c x) : ∃ u : Branch c,
      (realization c x hx).Reachable (.inl u) v := by
    rcases v with u | ⟨e, i⟩
    · exact ⟨u, .rfl⟩
    · have hi := i.isLt
      refine ⟨leftBranch c e, ?_⟩
      have h := reachable_along hx e (i.val+1) (by omega)
      rw [point_internal e (by omega) (by omega)] at h
      simpa using h
  let v : Branch c := ⟨0, by fin_cases c <;> decide⟩
  have : Nonempty (RealizedVertex c x) := ⟨.inl v⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, hu⟩ := hreach a
  obtain ⟨w, hw⟩ := hreach b
  exact hu.symm.trans ((hbranch u w).trans hw)


private theorem core_interaction_cast (c : Core) (a b : Dart c) :
    ExpandedChain.interaction (transitionReal c) a b =
      (resistance (inverseWitness c) a b : ℚ) := by
  have hZ : ExpandedChain.fundamental (transitionReal c) =
      (inverseWitness c).map (Rat.castHom ℝ) := by
    rw [inverseWitness_cast_eq, fundamental_cast]
    rfl
  rw [ExpandedChain.interaction, hZ]
  push_cast [resistance]
  rfl

/-- The generic expanded-chain coefficients coincide with the certified core table. -/
theorem core_edge_quadratic (c : Core) (x : Edge c → ℕ) :
    ExpandedChain.edgeQuadratic (transitionReal c) (dartEquiv c) (fun e => x e) =
      (lengthValue c x : ℝ) := by
  have hs (e : Edge c) : ExpandedChain.edgeSquare (transitionReal c) (dartEquiv c) e =
      (A c e : ℝ) := by
    rw [ExpandedChain.edgeSquare, core_interaction_cast, diagonal_resistance]
    push_cast
    rfl
  have hp (e f : Edge c) (hne : e ≠ f) :
      ExpandedChain.edgePair (transitionReal c) (dartEquiv c) e f = (B c e f : ℝ) := by
    unfold ExpandedChain.edgePair
    simp_rw [core_interaction_cast]
    rw [offDiagonal_resistance c e f hne]
    push_cast
    rfl
  unfold ExpandedChain.edgeQuadratic lengthValue W
  push_cast
  apply congrArg (fun t : ℝ => t / 2)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  by_cases h : e = f
  · simp [h, coefficient, hs]
  · simp [h, coefficient, hp e f h]

/-- The directed-edge Kemeny constant of the actual simple subdivision is the
certified rational quadratic divided by twice its edge count, minus one half. -/
theorem realization_kemeny (hx : AdmissibleLengths c x) :
    ExpandedChain.dartKemeny (realization c x hx) + 1/2 =
      (lengthValue c x : ℝ) / (2 * (total c x : ℝ)) := by
  have : Nonempty (Dart c) := ⟨⟨0, by fin_cases c <;> decide⟩⟩
  obtain ⟨hr, hc⟩ := transitionReal_stochastic c
  have hhead (a : Dart c) : (tailBranch c (reverse c a)).val = head c a := by simp [head]
  have hQ (i j : Dart c) : transitionReal c i j =
      if (Sum.inl (tailBranch c (reverse c i)) : RealizedVertex c x) =
          .inl (tailBranch c j) ∧ j ≠ reverse c i then
        1 / (((realization c x hx).degree (.inl (tailBranch c (reverse c i))) : ℝ) - 1)
      else 0 := by
    rw [branch_degree hx, hhead]
    have he : (Sum.inl (tailBranch c (reverse c i)) : RealizedVertex c x) = .inl (tailBranch c j)
        ↔ head c i = tail c j := by simp [Subtype.ext_iff, head]
    simp only [he]
    change ((transition c i j : ℚ) : ℝ) = _
    by_cases hh : head c i = tail c j ∧ j ≠ reverse c i
    · simp [transition, hh]
    · simp [transition, hh]
  have hsep (a b : RealizedState c x) (_ : ¬ a.2.val+1 < dartLength c x a.1)
      (hb : b.2.val ≠ 0) :
      (Sum.inl (tailBranch c (reverse c a.1)) : RealizedVertex c x) ≠ (strandLabel hx b).fst := by
    obtain ⟨k, hk⟩ := strand_interior_start hx b hb
    rw [hk]
    simp
  have hrev (a : RealizedState c x) (ha : ¬ a.2.val+1 < dartLength c x a.1) :
      (strandLabel hx a).symm = strandLabel hx ⟨reverse c a.1, ⟨0, hx.1 _⟩⟩ := by
    rw [strand_reversal hx a]
    apply congrArg (strandLabel hx)
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      change dartLength c x a.1 - (a.2.val+1) = 0
      omega
  have h := ExpandedChain.dart_kemeny_of_strands (realization c x hx) (dartEquiv c) x
    hx.1 hr hc (transitionReal_reaches c)
    (fun a => Sum.inl (tailBranch c (reverse c a))) (fun a => Sum.inl (tailBranch c a))
    (reverse c) hQ (strandLabel hx)
    (strand_step hx) (strand_entry hx) (strand_exit hx) hsep hrev
  rw [core_edge_quadratic, realization_edge_count hx] at h
  exact h.2

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
