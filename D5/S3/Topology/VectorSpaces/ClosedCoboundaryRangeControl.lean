module
import D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
import Mathlib.Topology.Instances.Bool
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Set
open D5.S3.Topology.VectorSpaces.ClosedCoboundaryRange
universe u v w

example {G : Type u} {X : Type v} {V : Type w} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (α : G →* Homeomorph X X) [Countable α.range] :
    IsClosed (Set.range (coboundary (V := V) α)) ↔
      Subsingleton V ∨ ∃ J : Subgroup α.range, Finite J ∧
        ∀ g : G, ∀ x : X, ∃ j : J, α g x = j.val.val x :=
  closed_range_coboundary_iff α

private def permAction : Equiv.Perm Bool →* Homeomorph Bool Bool where
  toFun p := p.toHomeomorphOfDiscrete
  map_one' := by ext x; rfl
  map_mul' p q := by ext x; rfl

private def bigAction : (Multiplicative ℝ × Equiv.Perm Bool) →* Homeomorph Bool Bool :=
  permAction.comp (MonoidHom.snd _ _)

private instance : Finite bigAction.range := Finite.of_surjective
  (fun p : Equiv.Perm Bool => (⟨permAction p, ⟨(1,p), rfl⟩⟩ : bigAction.range)) (by
    rintro ⟨a, ⟨r,p⟩, rfl⟩
    exact ⟨p, rfl⟩)

example : IsClosed (Set.range (coboundary (V := ℝ) bigAction)) := by
  apply (closed_range_coboundary_iff bigAction).mpr
  exact Or.inr ⟨⊤, inferInstance, fun g x => ⟨⟨bigAction.rangeRestrict g, by trivial⟩, rfl⟩⟩

example : IsClosed (Set.range (coboundary (V := C(Set.Icc (0 : ℝ) 1, ℝ)) bigAction)) := by
  apply (closed_range_coboundary_iff bigAction).mpr
  exact Or.inr ⟨⊤, inferInstance, fun g x => ⟨⟨bigAction.rangeRestrict g, by trivial⟩, rfl⟩⟩

example {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (α : G →* Homeomorph X X) [Countable α.range] :
    IsClosed (Set.range (coboundary (V := Fin 0 → ℝ) α)) :=
  (closed_range_coboundary_iff α).mpr (Or.inl inferInstance)

example {G : Type u} [Group G] (α : G →* Homeomorph Empty Empty) :
    IsClosed (Set.range (coboundary (V := ℝ) α)) := by
  apply (closed_range_coboundary_iff α).mpr
  exact Or.inr ⟨⊥, inferInstance, fun g x => nomatch x⟩

example : ∃ f : C(Bool, ℝ),
    coboundary permAction f (Equiv.swap false true) false = 1 := by
  let f : C(Bool, ℝ) := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
  refine ⟨f, ?_⟩
  simp [coboundary, permAction, f]
