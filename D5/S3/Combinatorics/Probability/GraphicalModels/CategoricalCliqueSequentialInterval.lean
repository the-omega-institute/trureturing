/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/CategoricalCliqueSequentialInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/CategoricalCliqueSequentialInterval
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The Chen-Dinwoodie-Sullivant sequential-interval theorem on literal maximal-clique marginals of actual finite graphs with running-intersection clique order. -/
import D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Actual graph forms of the sequential-interval theorem. The maximal-clique
running-intersection hypothesis is the usual decomposable presentation;
the theorem does not assert a separate graph recognition theorem. -/
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
noncomputable section
variable {V : Type} [DecidableEq V] (A : V → Type)
variable [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

private abbrev Assignment (F : Finset V) := (v : {a // a ∈ F}) → A v.val

private def restrict (F G : Finset V) (x : Assignment A F) : Assignment A G :=
  fun v => if h : v.val ∈ F then x ⟨v.val,h⟩ else Classical.choice inferInstance

private theorem restrict_inside {F G : Finset V} (h : G ⊆ F)
    (x : Assignment A F) (v : {a // a ∈ G}) :
    restrict A F G x v = x ⟨v.val,h v.property⟩ := by
  simp [restrict,h v.property]

private theorem restrict_same (F : Finset V) (x : Assignment A F) :
    restrict A F F x = x := by
  funext v
  simp [restrict,v.property]

private theorem restrict_trans {F G H : Finset V} (hFG : G ⊆ F) (hGH : H ⊆ G)
    (x : Assignment A F) :
    restrict A G H (restrict A F G x) = restrict A F H x := by
  funext v
  simp [restrict,hGH v.property,hFG (hGH v.property)]

/-- Exact bijection of literal finite assignments into old and new coordinates. -/
private def splitAssign (F G : Finset V) :
    Assignment A (F ∪ G) ≃ Assignment A F × Assignment A (G \ F) where
  toFun x := ⟨restrict A (F ∪ G) F x, restrict A (F ∪ G) (G \ F) x⟩
  invFun x := fun v => if h : v.val ∈ F then x.1 ⟨v.val,h⟩
    else x.2 ⟨v.val,by
      apply Finset.mem_sdiff.mpr
      exact ⟨(Finset.mem_union.mp v.property).resolve_left h,h⟩⟩
  left_inv x := by
    funext v
    by_cases h : v.val ∈ F
    · simp [restrict,h,v.property]
    · simp [restrict,h,v.property]
  right_inv x := by
    apply Prod.ext
    · funext v
      simp [restrict,v.property]
    · funext v
      have hv := Finset.mem_sdiff.mp v.property
      simp [restrict,hv.1,hv.2]

/-- Equality of a facet assignment is equivalent to equality of its actual
separator and new-coordinate assignments. -/
private theorem facet_split_eq (F G : Finset V) (x y : Assignment A (F ∪ G)) :
    restrict A (F ∪ G) G x = restrict A (F ∪ G) G y ↔
      restrict A (F ∪ G) (F ∩ G) x = restrict A (F ∪ G) (F ∩ G) y ∧
      restrict A (F ∪ G) (G \ F) x = restrict A (F ∪ G) (G \ F) y := by
  constructor
  · intro h
    constructor
    · have H := congrArg (restrict A G (F ∩ G)) h
      rw [restrict_trans A (by intro i hi; simp [hi]) Finset.inter_subset_right,
          restrict_trans A (by intro i hi; simp [hi]) Finset.inter_subset_right] at H
      exact H
    · have H := congrArg (restrict A G (G \ F)) h
      rw [restrict_trans A (by intro i hi; simp [hi]) Finset.sdiff_subset,
          restrict_trans A (by intro i hi; simp [hi]) Finset.sdiff_subset] at H
      exact H
  · rintro ⟨hs,hn⟩
    funext v
    have hv : v.val ∈ F ∪ G := Finset.mem_union.mpr (Or.inr v.property)
    by_cases h : v.val ∈ F
    · have H := congrFun hs ⟨v.val,Finset.mem_inter.mpr ⟨h,v.property⟩⟩
      simpa [restrict,hv] using H
    · have H := congrFun hn ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,h⟩⟩
      simpa [restrict,hv] using H

end
end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
noncomputable section
variable {I T S : Type} [Fintype I] [DecidableEq T] [DecidableEq S]

private def samePush (f : I → T) (x y : I → ℕ) : Prop :=
  ∀ t, marginal f (fun i => (x i : ℤ)) t =
    marginal f (fun i => (y i : ℤ)) t

/-- Equality of categorical pushforwards depends exactly on their fibres,
including values not attained by the label map. -/
private theorem samePush_of_sameFibres (f : I → T) (g : I → S)
    (hf : ∀ i j, f i = f j ↔ g i = g j) (x y : I → ℕ) :
    samePush f x y ↔ samePush g x y := by
  classical
  have imp (f : I → T) (g : I → S)
      (hf : ∀ i j, f i = f j ↔ g i = g j) (hh : samePush f x y) :
      samePush g x y := by
    intro s
    by_cases h : ∃ i, g i = s
    · obtain ⟨i,rfl⟩ := h
      have H := hh (f i)
      unfold marginal at *
      simp_rw [hf _ i] at H
      exact H
    · push_neg at h
      simp [marginal,h]
  constructor
  · exact imp f g hf
  · intro hh t
    by_cases h : ∃ i, f i = t
    · obtain ⟨i,rfl⟩ := h
      have H := hh (g i)
      unfold marginal at *
      simp_rw [← hf _ i] at H
      exact H
    · push_neg at h
      simp [marginal,h]

/-- A separator readout constant on the actual earlier facet fibres factors
through that earlier label, with arbitrary defaults off the image. -/
private theorem exists_factor [Nonempty S] (f : I → T) (g : I → S)
    (h : ∀ i j, f i = f j → g i = g j) :
    ∃ q : T → S, ∀ i, q (f i) = g i := by
  classical
  let q (t : T) : S := if ht : ∃ i, f i = t then
    g (Classical.choose ht) else Classical.choice inferInstance
  refine ⟨q,?_⟩
  intro i
  have hi : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [q,dif_pos hi]
  exact h _ _ (Classical.choose_spec hi)

variable {I' : Type} [Fintype I']
private theorem samePush_equiv (e : I ≃ I') (f : I' → T) (x y : I' → ℕ) :
    samePush f x y ↔ samePush (f ∘ e) (x ∘ e) (y ∘ e) := by
  have he (x : I' → ℕ) (t : T) :
      marginal (f ∘ e) (fun i => (x (e i) : ℤ)) t =
      marginal f (fun i => (x i : ℤ)) t := by
    unfold marginal
    exact Fintype.sum_equiv e _ _ (fun i => rfl)
  constructor <;> intro h t
  · change marginal (f ∘ e) (fun i => (x (e i) : ℤ)) t = marginal (f ∘ e) (fun i => (y (e i) : ℤ)) t
    rw [he,he]
    exact h t
  · have H := h t
    change marginal (f ∘ e) (fun i => (x (e i) : ℤ)) t = marginal (f ∘ e) (fun i => (y (e i) : ℤ)) t at H
    rw [he,he] at H
    exact H

end
end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
noncomputable section
variable {V : Type} [DecidableEq V] (A : V → Type)
variable [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- An ordered facet list, recording its union and requiring every new
intersection with that union to lie in one earlier facet. -/
inductive RunningFacets : Finset V → List (Finset V) → Prop
  | base (F : Finset V) : RunningFacets F [F]
  | attach {F : Finset V} {L : List (Finset V)} (h : RunningFacets F L)
      (G C : Finset V) (hc : C ∈ L) (hs : F ∩ G ⊆ C) :
      RunningFacets (F ∪ G) (L ++ [G])

private theorem facet_subset {F : Finset V} {L : List (Finset V)}
    (h : RunningFacets F L) : ∀ C ∈ L, C ⊆ F := by
  induction h with
  | base F =>
    intro C hC; have he : C = F := by simpa using hC
    subst C; exact Finset.Subset.refl _
  | @attach F L h G C hC hs ih =>
    intro D hd
    rcases List.mem_append.mp hd with hd | hd
    · exact (ih D hd).trans Finset.subset_union_left
    · have he : D = G := by simpa using hd
      subst D; exact Finset.subset_union_right

private def ReadsFacet {F : Finset V} (M : Model) (e : Assignment A F ≃ M.I)
    (k : M.K) (C : Finset V) : Prop :=
  ∀ x y, M.lab k (e x) = M.lab k (e y) ↔ restrict A F C x = restrict A F C y

/-- The literal state carrier and every facet readout are represented by the
recursive categorical model, and conversely every recursive readout is a
literal facet of the supplied list. -/
private def Presents (F : Finset V) (L : List (Finset V)) : Prop :=
  ∃ (M : Model), Running M ∧ ∃ e : Assignment A F ≃ M.I,
    (∀ C ∈ L, ∃ k, ReadsFacet A M e k C) ∧
    (∀ k, ∃ C ∈ L, ReadsFacet A M e k C)

private theorem preserve_old_facet {F G C : Finset V} (hCF : C ⊆ F)
    {M : Model} (e : Assignment A F ≃ M.I) (k : M.K)
    (h : ReadsFacet A M e k C) (x y : Assignment A (F ∪ G)) :
    M.lab k (e (restrict A (F ∪ G) F x)) =
      M.lab k (e (restrict A (F ∪ G) F y)) ↔
    restrict A (F ∪ G) C x = restrict A (F ∪ G) C y := by
  rw [h,restrict_trans A Finset.subset_union_left hCF,
    restrict_trans A Finset.subset_union_left hCF]

private theorem actual_facet_presentation {F : Finset V} {L : List (Finset V)}
    (h : RunningFacets F L) : Presents A F L := by
  classical
  induction h with
  | base F =>
    let I := Assignment A F
    letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
    let M := Model.base I
    let e : Assignment A F ≃ M.I := Equiv.refl I
    refine ⟨M,Running.base I,e,?_,?_⟩
    · intro C hC
      have he : C = F := by simpa using hC
      subst C
      refine ⟨(),?_⟩
      intro x y
      change x = y ↔ _
      rw [restrict_same A F x,restrict_same A F y]
    · intro k
      refine ⟨F,by simp,?_⟩
      intro x y
      change x = y ↔ _
      rw [restrict_same A F x,restrict_same A F y]
  | @attach F L h G C hc hs ih =>
    obtain ⟨M,hM,e,hcov,hall⟩ := ih
    let S := Assignment A (F ∩ G)
    let J := Assignment A (G \ F)
    letI : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
    letI : Fintype M.I := M.iFin
    letI : DecidableEq M.T := M.tDec
    obtain ⟨k,hk⟩ := hcov C hc
    have hCF : C ⊆ F := facet_subset h C hc
    let f : M.I → M.T := M.lab k
    let r : M.I → S := fun i => restrict A F (F ∩ G) (e.symm i)
    have hf : ∀ i j, f i = f j → r i = r j := by
      intro i j hij
      have H : M.lab k (e (e.symm i)) = M.lab k (e (e.symm j)) := by simpa [f] using hij
      have hh := (hk _ _).mp H
      have H' := congrArg (restrict A C (F ∩ G)) hh
      rw [restrict_trans A hCF hs,restrict_trans A hCF hs] at H'
      exact H'
    obtain ⟨g,hg⟩ := exists_factor f r hf
    let M' := M.attach J S k g
    let e' : Assignment A (F ∪ G) ≃ M'.I :=
      (splitAssign A F G).trans ((e.prodCongr (Equiv.refl J)).trans toLex)
    have hold (k' : M.K) (D : Finset V) (hd : D ∈ L)
        (hr : ReadsFacet A M e k' D) : ReadsFacet A M' e' (.inl k') D := by
      intro x y
      change Sum.inl (M.lab k' (e (restrict A (F ∪ G) F x))) =
        Sum.inl (M.lab k' (e (restrict A (F ∪ G) F y))) ↔ _
      rw [Sum.inl.injEq]
      exact preserve_old_facet A (facet_subset h D hd) e k' hr x y
    have hnew : ReadsFacet A M' e' (.inr ()) G := by
      intro x y
      change Sum.inr (g (M.lab k (e (restrict A (F ∪ G) F x))),
          restrict A (F ∪ G) (G \ F) x) =
        Sum.inr (g (M.lab k (e (restrict A (F ∪ G) F y))),
          restrict A (F ∪ G) (G \ F) y) ↔ _
      have hx (z : Assignment A (F ∪ G)) :
          g (M.lab k (e (restrict A (F ∪ G) F z))) =
            restrict A (F ∪ G) (F ∩ G) z := by
        have H := hg (e (restrict A (F ∪ G) F z))
        change g (M.lab k (e (restrict A (F ∪ G) F z))) =
          restrict A F (F ∩ G) (e.symm (e (restrict A (F ∪ G) F z))) at H
        rw [e.symm_apply_apply,restrict_trans A Finset.subset_union_left
          Finset.inter_subset_left] at H
        exact H
      rw [hx,hx,Sum.inr.injEq,Prod.mk.injEq]
      exact (facet_split_eq A F G x y).symm
    refine ⟨M',Running.attach hM J S k g,e',?_,?_⟩
    · intro D hD
      rcases List.mem_append.mp hD with hd | hd
      · obtain ⟨k',hk'⟩ := hcov D hd
        exact ⟨.inl k',hold k' D hd hk'⟩
      · have he : D = G := by simpa using hd
        subst D; exact ⟨.inr (),hnew⟩
    · intro k'
      change M.K ⊕ Unit at k'
      cases k' with
      | inl k' =>
        obtain ⟨D,hd,hr⟩ := hall k'
        exact ⟨D,List.mem_append_left _ hd,hold k' D hd hr⟩
      | inr u =>
        cases u
        exact ⟨G,by simp,hnew⟩

end
end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
noncomputable section
variable {V : Type} [DecidableEq V] (A : V → Type)
variable [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- Equality of all literal facet marginals on a nonnegative integer table. -/
private def FacetMargins (F : Finset V) (L : List (Finset V))
    (x y : Assignment A F → ℕ) : Prop := by
  classical
  exact ∀ C ∈ L, samePush (restrict A F C) x y

/-- All feasible integer values of the next cell form an interval for the
given order on literal full Cartesian assignments. -/
private def LiteralSequentialInterval (F : Finset V) (L : List (Finset V))
    (o : LinearOrder (Assignment A F)) : Prop := by
  letI := o
  exact ∀ (x y : Assignment A F → ℕ), FacetMargins A F L x y →
    ∀ c, (∀ i < c, x i = y i) → ∀ m, x c ≤ m → m ≤ y c →
      ∃ z, FacetMargins A F L x z ∧ (∀ i < c, z i = x i) ∧ z c = m

private theorem actual_margin_bridge {F : Finset V} {L : List (Finset V)}
    (M : Model) (e : Assignment A F ≃ M.I)
    (hcov : ∀ C ∈ L, ∃ k, ReadsFacet A M e k C)
    (hall : ∀ k, ∃ C ∈ L, ReadsFacet A M e k C)
    (x y : Assignment A F → ℕ) :
    FacetMargins A F L x y ↔ @sameMargins M.I M.K M.T M.iFin M.tDec M.lab
      (x ∘ e.symm) (y ∘ e.symm) := by
  classical
  letI := M.iFin
  letI := M.tDec
  have hp (k : M.K) (C : Finset V) (h : ReadsFacet A M e k C) :
      samePush (restrict A F C) x y ↔ samePush (M.lab k) (x ∘ e.symm) (y ∘ e.symm) := by
    have hf : ∀ i j, (M.lab k ∘ e) i = (M.lab k ∘ e) j ↔
        restrict A F C i = restrict A F C j := h
    have H := samePush_of_sameFibres (M.lab k ∘ e) (restrict A F C) hf x y
    have H' := samePush_equiv e.symm (M.lab k ∘ e) x y
    have he : (M.lab k ∘ e) ∘ e.symm = M.lab k := by
      funext i; simp
    rw [he] at H'
    exact H.symm.trans H'
  constructor
  · intro h k t
    obtain ⟨C,hC,hk⟩ := hall k
    exact (hp k C hk).mp (h C hC) t
  · intro h C hC
    obtain ⟨k,hk⟩ := hcov C hC
    exact (hp k C hk).mpr (h k)

private theorem actual_literal_running_facet_interval {F : Finset V} {L : List (Finset V)}
    (h : RunningFacets F L) :
    ∃ o : LinearOrder (Assignment A F), LiteralSequentialInterval A F L o := by
  classical
  obtain ⟨M,hM,e,hcov,hall⟩ := actual_facet_presentation A h
  letI := M.iFin
  letI := M.iOrder
  letI := M.tDec
  let o : LinearOrder (Assignment A F) := LinearOrder.lift' e e.injective
  refine ⟨o,?_⟩
  letI := o
  intro x y hxy c hp m hxm hmy
  have hseq := actual_running_sequential_interval hM
  have hm := (actual_margin_bridge A M e hcov hall x y).mp hxy
  have hp' : ∀ i : M.I, i < e c → (x ∘ e.symm) i = (y ∘ e.symm) i := by
    intro i hi
    apply hp
    change e (e.symm i) < e c
    simpa using hi
  have hx' : (x ∘ e.symm) (e c) ≤ m := by simpa using hxm
  have hy' : m ≤ (y ∘ e.symm) (e c) := by simpa using hmy
  obtain ⟨z,hz,hzp,hzm⟩ := hseq (x ∘ e.symm) (y ∘ e.symm) hm (e c) hp' m hx' hy'
  refine ⟨z ∘ e,?_,?_,?_⟩
  · apply (actual_margin_bridge A M e hcov hall x (z ∘ e)).mpr
    have he : (z ∘ e) ∘ e.symm = z := by funext i; simp
    rw [he]
    exact hz
  · intro i hi
    have H := hzp (e i) (show e i < e c from hi)
    simpa using H
  · exact hzm

end
end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
open scoped BigOperators
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → Type)
variable [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- Decomposability in the clique running-intersection presentation: the
listed facets are exactly all maximal cliques, and their sequence has the
running-intersection property on actual vertices. -/
def CliqueRunning (G : SimpleGraph V) : Prop :=
  ∃ L : List (Finset V), RunningFacets Finset.univ L ∧
    ∀ C : Finset V, C ∈ L ↔ Maximal G.IsClique (C : Set V)

abbrev FullAssignment := (v : V) → A v

private def fullEquiv : FullAssignment A ≃ Assignment A (Finset.univ : Finset V) where
  toFun x v := x v.val
  invFun x v := x ⟨v,Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv x := by funext v; rfl

/-- The literal table constraints of a graph: every maximal-clique
categorical marginal of the full vertex assignment agrees. -/
def GraphMargins (G : SimpleGraph V) (x y : FullAssignment A → ℕ) : Prop := by
  classical
  exact ∀ C : Finset V, Maximal G.IsClique (C : Set V) →
    samePush (fun p : FullAssignment A => fun v : {a // a ∈ C} => p v.val) x y

def GraphSequentialInterval (G : SimpleGraph V) (o : LinearOrder (FullAssignment A)) : Prop := by
  letI := o
  exact ∀ x y : FullAssignment A → ℕ, GraphMargins A G x y →
    ∀ c, (∀ i < c, x i = y i) → ∀ m, x c ≤ m → m ≤ y c →
      ∃ z, GraphMargins A G x z ∧ (∀ i < c, z i = x i) ∧ z c = m

private theorem graph_margins_iff (G : SimpleGraph V) (L : List (Finset V))
    (h : ∀ C : Finset V, C ∈ L ↔ Maximal G.IsClique (C : Set V))
    (x y : FullAssignment A → ℕ) :
    GraphMargins A G x y ↔ FacetMargins A Finset.univ L
      (x ∘ (fullEquiv A).symm) (y ∘ (fullEquiv A).symm) := by
  classical
  have hp (C : Finset V) :
      samePush (fun p : FullAssignment A => fun v : {a // a ∈ C} => p v.val) x y ↔
      samePush (restrict A Finset.univ C)
        (x ∘ (fullEquiv A).symm) (y ∘ (fullEquiv A).symm) := by
    have H := samePush_equiv (fullEquiv A).symm
      (fun p : FullAssignment A => fun v : {a // a ∈ C} => p v.val) x y
    have he :
      (fun p : FullAssignment A => fun v : {a // a ∈ C} => p v.val) ∘ (fullEquiv A).symm =
        restrict A Finset.univ C := by
      funext p v
      simp [fullEquiv,restrict]
    rwa [he] at H
  constructor
  · intro hm C hC
    exact (hp C).mp (hm C ((h C).mp hC))
  · intro hm C hC
    exact (hp C).mpr (hm C ((h C).mpr hC))

/-- Chen–Dinwoodie–Sullivant sequential-interval statement on actual finite
simple graph clique marginals: a clique running-intersection presentation
suffices. The carrier is the full dependent product of vertex alphabets;
no surrogate presentation remains in the conclusion. -/
theorem actual_decomposable_graph_sequential_interval
    (G : SimpleGraph V) (h : CliqueRunning G) :
    ∃ o : LinearOrder (FullAssignment A), GraphSequentialInterval A G o := by
  classical
  obtain ⟨L,hL,hC⟩ := h
  obtain ⟨o,ho⟩ := actual_literal_running_facet_interval A hL
  letI := o
  let o' : LinearOrder (FullAssignment A) := LinearOrder.lift' (fullEquiv A) (fullEquiv A).injective
  refine ⟨o',?_⟩
  letI := o'
  intro x y hm c hp m hxm hmy
  let e := fullEquiv A
  have hxy := (graph_margins_iff A G L hC x y).mp hm
  have hp' : ∀ i : Assignment A (Finset.univ : Finset V), i < e c →
      (x ∘ e.symm) i = (y ∘ e.symm) i := by
    intro i hi
    apply hp
    change e (e.symm i) < e c
    simpa using hi
  have hx' : (x ∘ e.symm) (e c) ≤ m := by simpa using hxm
  have hy' : m ≤ (y ∘ e.symm) (e c) := by simpa using hmy
  obtain ⟨z,hz,hzp,hzm⟩ := ho (x ∘ e.symm) (y ∘ e.symm) hxy (e c) hp' m hx' hy'
  refine ⟨z ∘ e,?_,?_,?_⟩
  · apply (graph_margins_iff A G L hC x (z ∘ e)).mpr
    have he : (z ∘ e) ∘ e.symm = z := by funext i; simp
    rw [he]
    exact hz
  · intro i hi
    have H := hzp (e i) (show e i < e c from hi)
    simpa using H
  · exact hzm

end
end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval
#print axioms D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalCliqueSequentialInterval.actual_decomposable_graph_sequential_interval
