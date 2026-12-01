import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning

/-! Graph witnesses shared by the Lin–Pierson spanning registrations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.Support.LinPiersonSpanning.Witnesses

open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup (fiberSizes)
open LinPiersonClone

/-- Every order has at least the empty graph's isomorphism class. -/
theorem graph_count_positive (n : ℕ) : 0 < graphCount n :=
  Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⊥⟩, inferInstance⟩

/-- For an edgeless target the rows in degree two cannot span both partition coordinates. -/
theorem empty_target_does_not_span_two {W : Type*} :
    ¬ Spans (⊥ : SimpleGraph W) 2 := by
  classical
  let H : SimpleGraph W := ⊥
  let row : Nat.Partition 2 → ℚ := homRow H (⊥ : SimpleGraph (Fin 2)) 2
  have hs : Submodule.span ℚ (Set.range (fun G : SimpleGraph (Fin 2) => homRow H G 2)) ≤
      ℚ ∙ row := by
    apply Submodule.span_le.mpr
    rintro _ ⟨G, rfl⟩
    by_cases hg : G = ⊥
    · subst G
      exact Submodule.mem_span_singleton_self row
    · obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
        by_contra! hn
        exact hg (by ext x y; exact ⟨fun he => (hn x y he).elim, False.elim⟩)
      have he : homRow H G 2 = 0 := by
        funext p
        have hempty : IsEmpty {f : Fin 2 → W //
            G ≤ H.comap f ∧
              fiberSizes f =
                p.parts} :=
          ⟨fun f => f.property.1 hxy⟩
        change (Nat.card _ : ℚ) = 0
        rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero]
      change homRow H G 2 ∈ ℚ ∙ row
      rw [he]
      exact Submodule.zero_mem _
  let p : Nat.Partition 2 := ⟨{2}, by simp, by decide⟩
  let q : Nat.Partition 2 := ⟨{1, 1}, by simp, by decide⟩
  have hpq : p ≠ q := by
    intro he
    have hc := congrArg (fun part : Nat.Partition 2 => part.parts.card) he
    exact (by decide : (1 : ℕ) ≠ 2) hc
  intro hspan
  change Submodule.span ℚ (Set.range (fun G : SimpleGraph (Fin 2) => homRow H G 2)) = ⊤ at hspan
  rw [hspan] at hs
  have hmem (s : Nat.Partition 2) : ∃ r : ℚ, r • row = Pi.single s 1 :=
    Submodule.mem_span_singleton.mp (hs (Submodule.mem_top (x := Pi.single s 1)))
  by_cases hz : row p = 0
  · obtain ⟨r, hr⟩ := hmem p
    have he := congrFun hr p
    simp [hz] at he
  · obtain ⟨r, hr⟩ := hmem q
    have he := congrFun hr p
    simp [Pi.single_eq_of_ne hpq, hz] at he
    have hq := congrFun hr q
    simp [he] at hq

/-- A vertex belongs to every other neighborhood of a complete graph. -/
theorem complete_neighborSet_injective (V : Type*) :
    Function.Injective (⊤ : SimpleGraph V).neighborSet := by
  intro x y he
  by_contra hne
  have hy : x ∈ (⊤ : SimpleGraph V).neighborSet y := fun hy => hne hy.symm
  rw [← he] at hy
  exact (⊤ : SimpleGraph V).irrefl hy

end Reg.Support.LinPiersonSpanning.Witnesses
