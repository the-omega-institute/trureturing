/- GID: D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Gluing/WeightedRunningIntersection
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finsupp.Basic]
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
    Table Value (K := K) X := Finsupp.mapDomain (restrictAssignment Value h) R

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
def Joint {X Y : Set Var} (R : Table Value (K := K) X) (S : Table Value (K := K) Y) : Prop :=
  ∃ T : Table Value (K := K) (X ∪ Y), marginal Value Set.subset_union_left T = R ∧
    marginal Value Set.subset_union_right T = S

/-- Joint existence always implies equality of the complete overlap marginals. -/
theorem Joint.overlap {X Y : Set Var} {R : Table Value (K := K) X} {S : Table Value Y}
    (h : Joint Value R S) :
    marginal Value Set.inter_subset_left R = marginal Value Set.inter_subset_right S := by
  obtain ⟨T, rfl, rfl⟩ := h
  rw [marginal_comp, marginal_comp]

private theorem component_assignment_glue {Node : Type} (S : Node → Set Var) (A : Set Node)
    (hA : componentScope S A ⊆ componentScope S Set.univ)
    (hB : componentScope S Aᶜ ⊆ componentScope S Set.univ) :
    ∀ (a : Assignment Value (componentScope S A))
      (b : Assignment Value (componentScope S Aᶜ)),
    restrictAssignment Value Set.inter_subset_left a =
      restrictAssignment Value Set.inter_subset_right b →
    ∃ c : Assignment Value (componentScope S Set.univ),
      restrictAssignment Value hA c = a ∧
      restrictAssignment Value hB c = b := by
  intro a b h
  let Γ : (n : Node) → Set (Assignment Value (S n)) := fun _ => Set.univ
  let ar : ↥(rawJoin Value S Γ A) := ⟨a, fun _ _ => Set.mem_univ _⟩
  let br : ↥(rawJoin Value S Γ Aᶜ) := ⟨b, fun _ _ => Set.mem_univ _⟩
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
    simp [componentScope, S]
  have hu : componentScope S Set.univ = X ∪ Y := by
    ext x
    simp [componentScope, S, Bool.exists_bool]
  have hg := component_assignment_glue Value S {false}
  rw [hx, hy, hu] at hg
  exact hg Set.subset_union_left Set.subset_union_right a b h

/-- Equality of full overlap marginals suffices for a joint on arbitrary scopes. -/
def OverlapGluing (K : Type k) [AddCommMonoid K] : Prop :=
  ∀ (Var : Type u) (Value : Var → Type v) (X Y : Set Var)
    (R : Table Value (K := K) X) (S : Table Value (K := K) Y),
    marginal Value Set.inter_subset_left R = marginal Value Set.inter_subset_right S →
    Joint Value R S

private theorem table_fiber_sum {X Z : Set Var} (hXZ : Z ⊆ X)
    (R : Table Value (K := K) X) (z : Assignment Value Z) :
    letI := Classical.decEq (Assignment Value Z)
    (∑ a : ↥R.support, if restrictAssignment Value hXZ a.val = z then R a.val else 0) =
      marginal Value hXZ R z := by
  classical
  rw [marginal, Finsupp.mapDomain_apply, Finsupp.sum]
  rw [Finset.sum_coe_sort (s := R.support)
    (f := fun a => if restrictAssignment Value hXZ a = z then R a else 0)]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finsupp.single_apply]

/-- The original finite-fiber transport matrix is assembled into one joint table. -/
theorem overlap_gluing (hc : Conical K) (hr : BinaryRefinement K) :
    OverlapGluing.{u, v, k} K := by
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
      exact (map_sum (Finsupp.singleAddHom a.val) (fun b => m a b) Finset.univ).symm.trans
        (congrArg _ (hmrow a))
    simp only [hs]
    exact (Finset.sum_coe_sort (s := R.support)
      (f := fun a => Finsupp.single a (R a))).trans R.sum_single
  · simp only [marginal, Finsupp.mapDomain_finsetSum]
    change (∑ a, ∑ b, marginal Value Set.subset_union_right (term a b)) = S
    simp only [right]
    rw [Finset.sum_comm]
    have hs (b : ↥S.support) : (∑ a, Finsupp.single b.val (m a b)) =
        Finsupp.single b.val (S b.val) := by
      exact (map_sum (Finsupp.singleAddHom b.val) (fun a => m a b) Finset.univ).symm.trans
        (congrArg _ (hmcol b))
    simp only [hs]
    exact (Finset.sum_coe_sort (s := S.support)
      (f := fun b => Finsupp.single b (S b))).trans S.sum_single

/-- The union of the scopes in a finite ordered family. -/
def scopeUnion {n : ℕ} (S : Fin n → Set Var) : Set Var := {x | ∃ i, x ∈ S i}

/-- Each noninitial scope meets its prefix inside one earlier scope. -/
def ListRunningIntersection {n : ℕ} (S : Fin n → Set Var) : Prop :=
  ∀ i : Fin n, 0 < i.val → ∃ j : Fin n, j.val < i.val ∧
    ∀ x, x ∈ S i → (∃ k : Fin n, k.val < i.val ∧ x ∈ S k) → x ∈ S j

/-- Every local table is a marginal of a single table on the whole union. -/
def GlobalJoint {n : ℕ} (S : Fin n → Set Var)
    (R : (i : Fin n) → Table Value (K := K) (S i)) : Prop :=
  ∃ T : Table Value (K := K) (scopeUnion S),
    ∀ i (hi : S i ⊆ scopeUnion S), marginal Value hi T = R i

/-- Pairwise extension is a joint-existence premise for each actual pair. -/
def PairwiseJoint {n : ℕ} {S : Fin n → Set Var}
    (R : (i : Fin n) → Table Value (K := K) (S i)) : Prop :=
  ∀ i j, Joint Value (R i) (R j)

/-- The running-intersection joint property, for all finite ordered families. -/
def RunningIntersectionGluing (K : Type k) [AddCommMonoid K] : Prop :=
  ∀ (Var : Type u) (Value : Var → Type v) (n : ℕ) (S : Fin n → Set Var),
    ListRunningIntersection S →
    ∀ R : (i : Fin n) → Table Value (K := K) (S i),
      PairwiseJoint Value R → GlobalJoint Value S R

/-- A pair's joint can be restricted to any common subscope. -/
private theorem Joint.common {X Y Z : Set Var} {R : Table Value (K := K) X}
    {S : Table Value (K := K) Y} (h : Joint Value R S) (hx : Z ⊆ X) (hy : Z ⊆ Y) :
    marginal Value hx R = marginal Value hy S := by
  have hz : Z ⊆ X ∩ Y := fun x h => ⟨hx h, hy h⟩
  have he := congrArg (marginal Value hz) (Joint.overlap Value h)
  simpa only [marginal_comp] using he

/-- Simultaneous finite construction: the final joint retains every local marginal. -/
theorem running_intersection_gluing (hg : OverlapGluing.{u, v, k} K) :
    RunningIntersectionGluing.{u, v, k} K := by
  intro Var Value n
  induction n with
  | zero =>
      intro S _ R _
      exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
      intro S hRI R hpair
      by_cases hn : n = 0
      · subst n
        have he : scopeUnion S = S 0 := by
          ext x
          simp only [scopeUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hi⟩
            have hi0 : i = 0 := Fin.ext (by omega)
            simpa [hi0] using hi
          · exact fun hx => ⟨0, hx⟩
        unfold GlobalJoint
        generalize hE : scopeUnion S = E
        have hES : E = S 0 := hE.symm.trans he
        clear hE
        subst E
        exact ⟨R 0, fun i _ => by
          have hi : i = 0 := Fin.ext (by omega)
          subst i
          exact marginal_refl Value (R 0)⟩
      · let S' : Fin n → Set Var := fun i => S i.castSucc
        let R' : (i : Fin n) → Table Value (K := K) (S' i) := fun i => R i.castSucc
        have hRI' : ListRunningIntersection S' := by
          intro i hi
          obtain ⟨j, hji, hj⟩ := hRI i.castSucc hi
          have hjn : j.val < n := lt_trans hji i.isLt
          refine ⟨⟨j.val, hjn⟩, hji, ?_⟩
          intro x hx ⟨k, hk, hxk⟩
          exact hj x hx ⟨k.castSucc, hk, hxk⟩
        obtain ⟨P, hP⟩ := ih S' hRI' R' (fun i j => hpair i.castSucc j.castSucc)
        let U := scopeUnion S'
        let X := S (Fin.last n)
        obtain ⟨j, hj, hsep⟩ := hRI (Fin.last n) (Nat.pos_of_ne_zero hn)
        let j' : Fin n := ⟨j.val, hj⟩
        have hsep' : U ∩ X ⊆ S j := by
          intro x hx
          obtain ⟨i, hi⟩ := hx.1
          exact hsep x hx.2 ⟨i.castSucc, i.isLt, hi⟩
        have hpj : marginal Value (X := S j) (Y := U) (fun _ hx => ⟨j', hx⟩) P =
            R j := hP j' (fun _ hx => ⟨j', hx⟩)
        have hover : marginal Value Set.inter_subset_left P =
            marginal Value Set.inter_subset_right (R (Fin.last n)) := by
          calc
            marginal Value Set.inter_subset_left P =
                marginal Value hsep' (R j) := by
              exact (marginal_comp Value hsep'
                (show S j ⊆ U from fun _ hx => ⟨j', hx⟩) P).symm.trans
                  (congrArg (marginal Value hsep') hpj)
            _ = _ := Joint.common Value (hpair j (Fin.last n)) hsep' Set.inter_subset_right
        obtain ⟨T, hleft, hright⟩ := hg Var Value U X P (R (Fin.last n)) hover
        have he : scopeUnion S = U ∪ X := by
          ext x
          constructor
          · rintro ⟨i, hi⟩
            refine Fin.lastCases (motive := fun i => x ∈ S i → x ∈ U ∪ X)
              (fun hx => Or.inr hx) (fun k hx => Or.inl ⟨k, hx⟩) i hi
          · rintro (⟨i, hi⟩ | hi)
            · exact ⟨i.castSucc, hi⟩
            · exact ⟨Fin.last n, hi⟩
        unfold GlobalJoint
        generalize hE : scopeUnion S = E
        have hEU : E = U ∪ X := hE.symm.trans he
        clear hE
        subst E
        refine ⟨T, ?_⟩
        intro i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · intro _
          exact hright
        · intro _
          calc
            marginal Value _ T = marginal Value (X := S k.castSucc) (Y := U) (fun _ hx => ⟨k, hx⟩)
                (marginal Value Set.subset_union_left T) := (marginal_comp Value _ _ T).symm
            _ = R k.castSucc := by rw [hleft]; exact hP k (fun _ hx => ⟨k, hx⟩)


end D5.S3.ConceptDynamics.Gluing.WeightedRunningIntersection
