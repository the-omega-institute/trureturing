/- GID: D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Gluing/WeightedRunningIntersection
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/Algebra/Refinement/FiniteTransport]
   utility: none
   digest: Finitely supported weighted tables and full-overlap joint construction. -/

module

public import D5.S3.ConceptDynamics.Observation.HistoryPayloadFactorization
public import D5.S3.Algebra.Refinement.FiniteTransport
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.List.FinRange

/-! Finitely supported weighted relations and the running-intersection
construction of Atserias and Kolaitis, Consistency of Relations over Monoids,
arXiv:2312.02023v1, Theorem 3. Attribute domains need not be inhabited or finite. -/

@[expose] public section

namespace D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection

open scoped BigOperators
open D5.S3.ConceptDynamics.Observation.HistoryPayloadFactorization
open Omega.Refinement

universe u v k

variable {Var : Type u} (Value : Var → Type v) {K : Type k} [AddCommMonoid K]

/-- A relation with finite support on the original dependent assignment carrier. -/
abbrev Table (X : Set Var) := Assignment Value X →₀ K

/-- The full marginal, summing every supported assignment in each restriction fiber. -/
noncomputable def marginal {X Y : Set Var} (h : X ⊆ Y) (R : Table Value (K := K) Y) :
    Table Value X := Finsupp.mapDomain (restrictAssignment Value h) R

@[simp] theorem marginal_single {X Y : Set Var} (h : X ⊆ Y)
    (a : Assignment Value Y) (c : K) :
    marginal Value h (Finsupp.single a c) = Finsupp.single (restrictAssignment Value h a) c :=
  Finsupp.mapDomain_single

@[simp] theorem marginal_refl {X : Set Var} (R : Table Value (K := K) X) :
    marginal Value (Set.Subset.refl X) R = R := by
  change Finsupp.mapDomain id R = R
  exact Finsupp.mapDomain_id

 theorem marginal_comp {X Y Z : Set Var} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (R : Table Value (K := K) Z) :
    marginal Value hXY (marginal Value hYZ R) = marginal Value (hXY.trans hYZ) R := by
  exact Finsupp.mapDomain_comp.symm

/-- Two specified relations have one joint, rather than merely equal observations. -/
def Joint {X Y : Set Var} (R : Table Value (K := K) X) (S : Table Value Y) : Prop :=
  ∃ T : Table Value (X ∪ Y), marginal Value Set.subset_union_left T = R ∧
    marginal Value Set.subset_union_right T = S

/-- Joint existence always implies equality of the complete overlap marginals. -/
theorem Joint.overlap {X Y : Set Var} {R : Table Value (K := K) X} {S : Table Value Y}
    (h : Joint Value R S) :
    marginal Value Set.inter_subset_left R = marginal Value Set.inter_subset_right S := by
  obtain ⟨T, rfl, rfl⟩ := h
  rw [marginal_comp, marginal_comp]

private theorem component_assignment_glue {Node : Type} (S : Node → Set Var) (A : Set Node) :
    ∀ (a : Assignment Value (componentScope S A))
      (b : Assignment Value (componentScope S Aᶜ)),
    restrictAssignment Value Set.inter_subset_left a =
      restrictAssignment Value Set.inter_subset_right b →
    ∃ c : Assignment Value (componentScope S Set.univ),
      restrictAssignment Value (fun _ ⟨n, _, hx⟩ => ⟨n, Set.mem_univ n, hx⟩) c = a ∧
      restrictAssignment Value (fun _ ⟨n, _, hx⟩ => ⟨n, Set.mem_univ n, hx⟩) c = b := by
  intro a b h
  let Γ : (n : Node) → Set (Assignment Value (S n)) := fun _ => Set.univ
  let ar : rawJoin Value S Γ A := ⟨a, fun _ _ => Set.mem_univ _⟩
  let br : rawJoin Value S Γ Aᶜ := ⟨b, fun _ _ => Set.mem_univ _⟩
  obtain ⟨c, _, ha, hb⟩ := compatible_union_restrictions Value S Γ A ar br h.symm
  exact ⟨c.val, congrArg Subtype.val ha, congrArg Subtype.val hb⟩

private theorem assignment_glue {X Y : Set Var}
    (a : Assignment Value X) (b : Assignment Value Y)
    (h : restrictAssignment Value Set.inter_subset_left a =
      restrictAssignment Value Set.inter_subset_right b) :
    ∃ c : Assignment Value (X ∪ Y),
      restrictAssignment Value Set.subset_union_left c = a ∧
      restrictAssignment Value Set.subset_union_right c = b := by
  let S : Bool → Set Var := fun b => if b then Y else X
  have hx : componentScope S {false} = X := by ext x; simp [componentScope, S]
  have hy : componentScope S ({false} : Set Bool)ᶜ = Y := by
    ext x
    simp [componentScope, S, Bool.exists_bool]
  have hu : componentScope S Set.univ = X ∪ Y := by
    ext x
    simp [componentScope, S, Bool.exists_bool, or_comm]
  have hg := component_assignment_glue Value S {false}
  rw [hx, hy, hu] at hg
  exact hg a b h

/-- Equality of full overlap marginals suffices for a joint on arbitrary scopes. -/
def OverlapGluing (K : Type k) [AddCommMonoid K] : Prop :=
  ∀ (Var : Type u) (Value : Var → Type v) (X Y : Set Var)
    (R : Table Value (K := K) X) (S : Table Value Y),
    marginal Value Set.inter_subset_left R = marginal Value Set.inter_subset_right S →
    Joint Value R S

private theorem table_fiber_sum {X Z : Set Var} (hXZ : Z ⊆ X)
    (R : Table Value (K := K) X) (z : Assignment Value Z) :
    (∑ a : ↥R.support, if restrictAssignment Value hXZ a.val = z then R a.val else 0) =
      marginal Value hXZ R z := by
  classical
  rw [marginal, Finsupp.mapDomain_apply, Finsupp.sum]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finsupp.single_apply]

/-- The original finite-fiber transport matrix is assembled into one joint table. -/
theorem overlap_gluing (hc : Conical K) (hr : BinaryRefinement K) :
    OverlapGluing.{u,v,k} K := by
  classical
  intro Var Value X Y R S hRS
  let f : ↥R.support → Assignment Value (X ∩ Y) :=
    fun a => restrictAssignment Value Set.inter_subset_left a.val
  let g : ↥S.support → Assignment Value (X ∩ Y) :=
    fun b => restrictAssignment Value Set.inter_subset_right b.val
  obtain ⟨m, hmzero, hmrow, hmcol⟩ := finite_fiber_transport hc hr
    ↥R.support ↥S.support (Assignment Value (X ∩ Y)) f g
    (fun a => R a.val) (fun b => S b.val) (by
      intro z
      rw [table_fiber_sum, table_fiber_sum, hRS])
  have glue (a : ↥R.support) (b : ↥S.support) (h : f a = g b) :=
    assignment_glue Value a.val b.val h
  let term (a : ↥R.support) (b : ↥S.support) : Table Value (K := K) (X ∪ Y) :=
    if h : f a = g b then Finsupp.single (glue a b h).choose (m a b) else 0
  have left (a : ↥R.support) (b : ↥S.support) :
      marginal Value Set.subset_union_left (term a b) = Finsupp.single a.val (m a b) := by
    dsimp [term]
    split_ifs with h
    · rw [marginal_single, (glue a b h).choose_spec.1]
    · simp [marginal, hmzero a b h]
  have right (a : ↥R.support) (b : ↥S.support) :
      marginal Value Set.subset_union_right (term a b) = Finsupp.single b.val (m a b) := by
    dsimp [term]
    split_ifs with h
    · rw [marginal_single, (glue a b h).choose_spec.2]
    · simp [marginal, hmzero a b h]
  refine ⟨∑ a, ∑ b, term a b, ?_, ?_⟩
  · simp only [marginal, Finsupp.mapDomain_finsetSum]
    change (∑ a, ∑ b, marginal Value Set.subset_union_left (term a b)) = R
    simp only [left]
    have hs (a : ↥R.support) : (∑ b, Finsupp.single a.val (m a b)) =
        Finsupp.single a.val (R a.val) := by
      rw [← map_sum (Finsupp.singleAddHom a.val), hmrow]
    simp only [hs]
    rw [Finset.sum_coe_sort]
    exact R.sum_single
  · simp only [marginal, Finsupp.mapDomain_finsetSum]
    change (∑ a, ∑ b, marginal Value Set.subset_union_right (term a b)) = S
    simp only [right]
    rw [Finset.sum_comm]
    have hs (b : ↥S.support) : (∑ a, Finsupp.single b.val (m a b)) =
        Finsupp.single b.val (S b.val) := by
      rw [← map_sum (Finsupp.singleAddHom b.val), hmcol]
    simp only [hs]
    rw [Finset.sum_coe_sort]
    exact S.sum_single

end D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection
