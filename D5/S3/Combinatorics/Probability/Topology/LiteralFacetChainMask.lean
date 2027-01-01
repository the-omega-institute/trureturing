/- GID: D5/S3/Combinatorics/Probability/Topology/LiteralFacetChainMask
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/LiteralFacetChainMask
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Complete literal codimension-one marginal zero rows force full chains on nonnegative tables, and actual positive-horizon singleton observations transfer the exact support restriction. -/
import D5.S3.Combinatorics.Probability.ControlledMeetObservation
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.ControlledMeetObservation
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {X : Fin n → Type*}

/-- A full joint cell has exactly one label from each dimension color. -/
abbrev Cell (X : Fin n → Type*) := ∀ i, X i

/-- Actual codimension-one marginal alphabet: all tuples except color j. -/
abbrev Facet (X : Fin n → Type*) (j : Fin n) := ∀ i : {i : Fin n // i ≠ j}, X i.1

def delete (j : Fin n) (x : Cell X) : Facet X j := fun i => x i.1

/-- Complete compatibility chain (for the barycentric carrier take R from strict face inclusion). -/
def Chain (R : ∀ i k : Fin n, X i → X k → Prop) (x : Cell X) : Prop :=
  ∀ i k : Fin n, i < k → R i k (x i) (x k)

/-- Permitted facet cells are literal lower-dimensional chains. -/
def FacetChain (R : ∀ i k : Fin n, X i → X k → Prop) (j : Fin n) (y : Facet X j) : Prop :=
  ∀ i k : {i : Fin n // i ≠ j}, i.1 < k.1 → R i.1 k.1 (y i) (y k)

private theorem third (hn : 3 ≤ n) (i k : Fin n) : ∃ j : Fin n, j ≠ i ∧ j ≠ k := by
  classical
  by_contra h
  push Not at h
  have hs : Finset.univ (α := Fin n) ⊆ ({i, k} : Finset (Fin n)) := by
    intro j _
    specialize h j
    by_cases hj : j = i
    · simp [hj]
    · have := h hj
      simp [this]
  have hc := Finset.card_le_card hs
  have h2 : ({i,k} : Finset (Fin n)).card ≤ 2 := by
    calc
      _ ≤ ({k} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  simp at hc
  omega

theorem chain_implies_facets (R : ∀ i k : Fin n, X i → X k → Prop) (x : Cell X) :
    Chain R x → ∀ j, FacetChain R j (delete j x) := by
  intro h j i k hik
  exact h i.1 k.1 hik

theorem facets_imply_chain (hn : 3 ≤ n) (R : ∀ i k : Fin n, X i → X k → Prop) (x : Cell X) :
    (∀ j, FacetChain R j (delete j x)) → Chain R x := by
  intro h i k hik
  obtain ⟨j, hji, hjk⟩ := third hn i k
  exact h j ⟨i, Ne.symm hji⟩ ⟨k, Ne.symm hjk⟩ hik

theorem chain_iff_facets (hn : 3 ≤ n) (R : ∀ i k : Fin n, X i → X k → Prop) (x : Cell X) :
    Chain R x ↔ ∀ j, FacetChain R j (delete j x) :=
  ⟨chain_implies_facets R x, facets_imply_chain hn R x⟩

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The literal complete deleted-coordinate sum, not a declared sparse support. -/
def marginal (w : Cell X → ℝ) (j : Fin n) (y : Facet X j) : ℝ :=
  ∑ x : Cell X, if delete j x = y then w x else 0

theorem marginal_eq_actual_push (w : Cell X → ℝ) (j : Fin n) (y : Facet X j) :
    marginal w j y =
      push (fun x : Cell X => ({delete j x} : Finset (Facet X j))) w {y} := by
  simp only [marginal, push, Finset.singleton_inj]

theorem weight_le_marginal (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) (j : Fin n) (x : Cell X) :
    w x ≤ marginal w j (delete j x) := by
  classical
  unfold marginal
  have h : (if delete j x = delete j x then w x else 0) ≤
      ∑ x' : Cell X, if delete j x' = delete j x then w x' else 0 := by
    exact Finset.single_le_sum (f := fun x' : Cell X =>
      if delete j x' = delete j x then w x' else 0)
      (s := Finset.univ) (fun u _ => by split <;> simp [hw]) (Finset.mem_univ x)
  simpa using h

/-- Every full nonnegative table is forced onto the actual complete-flag support
by literal zero marginal rows, in both directions. -/
theorem zero_mask_iff_chain_support (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop) (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∀ j y, ¬ FacetChain R j y → marginal w j y = 0) ↔
      ∀ x, ¬ Chain R x → w x = 0 := by
  constructor
  · intro h x hx
    by_contra hne
    have hpos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hne)
    have hf : ∀ j, FacetChain R j (delete j x) := by
      intro j
      by_contra hj
      have hz := h j (delete j x) hj
      have hl := weight_le_marginal w hw j x
      rw [hz] at hl
      linarith
    exact hx ((chain_iff_facets hn R x).2 hf)
  · intro h j y hy
    unfold marginal
    apply Finset.sum_eq_zero
    intro x _
    by_cases he : delete j x = y
    · simp only [ite_eq_left he]
      apply h x
      intro hx
      apply hy
      rw [← he]
      exact chain_implies_facets R x hx j
    · simp [he]

theorem literal_observation_preserves_marginals (w v : Cell X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (k : ℕ) (hk : 0 < k)
    (h : ∀ j : Fin n,
      observation (fun x : Cell X => ({delete j x} : Finset (Facet X j))) w k =
      observation (fun x : Cell X => ({delete j x} : Finset (Facet X j))) v k) :
    ∀ j y, marginal w j y = marginal v j y := by
  intro j y
  rw [marginal_eq_actual_push, marginal_eq_actual_push]
  exact congrFun ((actual_observation_eq_iff_push _ w v hw hv k hk).1 (h j)) {y}

theorem literal_observation_forces_chain_support (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (w v : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (k : ℕ) (hk : 0 < k)
    (h : ∀ j : Fin n,
      observation (fun x : Cell X => ({delete j x} : Finset (Facet X j))) w k =
      observation (fun x : Cell X => ({delete j x} : Finset (Facet X j))) v k)
    (hs : ∀ x, ¬ Chain R x → v x = 0) :
    ∀ x, ¬ Chain R x → w x = 0 := by
  apply (zero_mask_iff_chain_support hn R w hw).1
  intro j y hy
  rw [literal_observation_preserves_marginals w v hw hv k hk h]
  exact (zero_mask_iff_chain_support hn R v hv).2 hs j y hy

/-- Actual top cells, not supplied as an assumed independent linear support. -/
abbrev TopCell (R : ∀ i k : Fin n, X i → X k → Prop) :=
  {x : Cell X // Chain R x}

noncomputable instance topCellFintype (R : ∀ i k : Fin n, X i → X k → Prop) :
    Fintype (TopCell R) := Fintype.ofFinite _

/-- The literal incidence set of a deleted face consists of exactly the
top cells projecting to that face. -/
def supportedRow (R : ∀ i k : Fin n, X i → X k → Prop) (j : Fin n)
    (y : Facet X j) : Finset (TopCell R) :=
  Finset.univ.filter fun x => delete j x.val = y

theorem marginal_eq_supported_incidence (R : ∀ i k : Fin n, X i → X k → Prop)
    (w : Cell X → ℝ) (hs : ∀ x, ¬ Chain R x → w x = 0)
    (j : Fin n) (y : Facet X j) :
    marginal w j y = ∑ x ∈ supportedRow R j y, w x.val := by
  classical
  unfold marginal supportedRow
  rw [Finset.sum_filter]
  let f : Cell X → ℝ := fun x => if delete j x = y then w x else 0
  change (∑ x : Cell X, f x) = ∑ x : TopCell R, f x.val
  rw [← Finset.sum_subtype (Finset.univ.filter (Chain R)) (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  have hh : ¬ Chain R x := by simpa using hx
  simp [f, hs x hh]

/-- Zero marginal observations force the compressed incidence carrier with
its exact row sums, using no hidden assumption of a sparse table. -/
theorem zero_mask_incidence_transfer (hn : 3 ≤ n)
    (R : ∀ i k : Fin n, X i → X k → Prop)
    (w : Cell X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ j y, ¬ FacetChain R j y → marginal w j y = 0) :
    ∀ j y, marginal w j y = ∑ x ∈ supportedRow R j y, w x.val :=
  marginal_eq_supported_incidence R w ((zero_mask_iff_chain_support hn R w hw).1 h)

/-- Extend a genuine top-cell weight function by zero on every unretained
full cell; this is the inverse of restricting a zero-mask-supported table. -/
noncomputable def extendSupported (R : ∀ i k : Fin n, X i → X k → Prop)
    (q : TopCell R → ℝ) (x : Cell X) : ℝ := by
  classical
  exact if h : Chain R x then q ⟨x,h⟩ else 0

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem extend_supported_at (R : ∀ i k : Fin n, X i → X k → Prop)
    (q : TopCell R → ℝ) (x : TopCell R) :
    extendSupported R q x.val = q x := by
  simp [extendSupported,x.property]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem extend_supported_zero (R : ∀ i k : Fin n, X i → X k → Prop)
    (q : TopCell R → ℝ) (x : Cell X) (h : ¬ Chain R x) :
    extendSupported R q x = 0 := by
  simp [extendSupported,h]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem extend_supported_nonneg (R : ∀ i k : Fin n, X i → X k → Prop)
    (q : TopCell R → ℝ) (hq : ∀ x, 0 ≤ q x) :
    ∀ x, 0 ≤ extendSupported R q x := by
  intro x
  unfold extendSupported
  split <;> simp [hq]

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem extend_supported_inverse (R : ∀ i k : Fin n, X i → X k → Prop)
    (w : Cell X → ℝ) (h : ∀ x, ¬ Chain R x → w x = 0) :
    extendSupported R (fun (x : TopCell R) => w x.val) = w := by
  funext x
  by_cases hx : Chain R x <;> simp [extendSupported,hx,h]

theorem extend_supported_marginal (R : ∀ i k : Fin n, X i → X k → Prop)
    (q : TopCell R → ℝ) (j : Fin n) (y : Facet X j) :
    marginal (extendSupported R q) j y = ∑ x ∈ supportedRow R j y, q x := by
  rw [marginal_eq_supported_incidence R _ (extend_supported_zero R q)]
  apply Finset.sum_congr rfl
  intro x _
  exact extend_supported_at R q x

section ActualFaces
variable {A : Type*} [Fintype A] [DecidableEq A]
/-- The original finite complex K supplies its literal rank-i face alphabet.
Only original faces in K, with exactly i+1 vertices, are legal labels. -/
abbrev ColoredFace (K : Finset (Finset A)) (i : Fin n) :=
  {F : Finset A // F ∈ K ∧ F.card = i.val+1}

/-- Barycentric comparability is the actual subset relation of original faces. -/
def faceInclusion (K : Finset (Finset A)) (i k : Fin n)
    (F : ColoredFace K i) (G : ColoredFace K k) : Prop := F.val ⊆ G.val

omit [Fintype A] [DecidableEq A] in
/-- In distinct increasing colors, inclusion of the original faces is strict. -/
theorem faceInclusion_strict (K : Finset (Finset A)) {i k : Fin n}
    (hik : i < k) (F : ColoredFace K i) (G : ColoredFace K k) :
    faceInclusion K i k F G → F.val ⊂ G.val := by
  intro hf
  apply lt_of_le_of_ne hf
  intro he
  have hc : F.val.card = G.val.card := congrArg Finset.card he
  rw [F.property.2,G.property.2] at hc
  omega

/-- Specialization to the full finite original face complex. No declaration
of allowed top cells: every literal nonnegative table must itself respect flags
if and only if all forbidden literal deleted-face marginals vanish. -/
theorem barycentric_zero_mask_iff (hn : 3 ≤ n) (K : Finset (Finset A))
    (w : Cell (ColoredFace (n := n) K) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∀ j (y : Facet (ColoredFace (n := n) K) j),
      ¬ FacetChain (faceInclusion (n := n) K) j y → marginal w j y = 0) ↔
      ∀ x, ¬ Chain (faceInclusion (n := n) K) x → w x = 0 := by
  exact zero_mask_iff_chain_support hn (faceInclusion (n := n) K) w hw

end ActualFaces
end
