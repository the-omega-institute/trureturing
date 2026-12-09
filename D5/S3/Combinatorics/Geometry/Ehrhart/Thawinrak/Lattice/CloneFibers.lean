/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/CloneFibers
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Clone Fibers for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Lattice.WeightedHall

/-! Squarefree labeled Hall demands have ordinary binomial fibers under aggregation. -/

set_option autoImplicit false

open Finset MatrixEhrhartZeta

namespace ThawinrakLatticeCount

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Squarefree weak compositions record subsets of labeled slots. -/
private def squarefreeCompositionEquiv (slots total : ℕ) :
    {b : Fin slots → ℕ // (∑ k, b k = total) ∧ ∀ k, b k ≤ 1} ≃
      ↥((univ : Finset (Fin slots)).powersetCard total) := by
  classical
  refine
    { toFun := fun b => ⟨univ.filter (fun k => b.1 k = 1), ?_⟩
      invFun := fun S => ⟨fun k => if k ∈ S.1 then 1 else 0, ?_⟩
      left_inv := fun b => Subtype.ext (funext fun k => ?_)
      right_inv := fun S => Subtype.ext (by ext k; simp) }
  · apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    have hcard :
        (∑ k : Fin slots, (if b.1 k = 1 then 1 else 0 : ℕ)) =
          (univ.filter (fun k => b.1 k = 1)).card := by
      simp only [sum_boole, Nat.cast_id]
    rw [← hcard]
    refine (sum_congr rfl fun k _ => ?_).trans b.2.1
    have h := b.2.2 k
    split <;> omega
  · exact ⟨by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
      exact (mem_powersetCard.mp S.2).2,
      fun k => by dsimp only; split <;> omega⟩
  · simp only [mem_filter, mem_univ, true_and]
    have h := b.2.2 k
    split <;> omega

/-- The aggregate Hall index for squarefree demands of prescribed total. -/
def TotalHall (r : L → R → Prop) (total : ℕ) :=
  {a : HallDemands (fun j i => r i j) // ∑ i, a.1 i = total}

@[instance_reducible] noncomputable def fintypeTotalHall (r : L → R → Prop) (total : ℕ) :
    Fintype (TotalHall r total) := by
  letI := fintypeHallDemands (fun j i => r i j)
  classical
  unfold TotalHall
  infer_instance

/-- The parts of a squarefree cloned demand sum to the original demand, with
each fiber retaining exactly the chosen copy subset for each label. -/
noncomputable def squarefreeHallEquivSubsets (r : L → R → Prop) (y : L → ℕ) (total : ℕ) :
    {b : HallDemands (fun j c => cloneRel r y c j) // (∑ c, b.1 c = total) ∧ ∀ c, b.1 c ≤ 1} ≃
      Σ a : TotalHall r total, ∀ i, ↥((univ : Finset (Fin (y i))).powersetCard (a.1.1 i)) := by
  let A := TotalHall r total
  let B := {b : HallDemands (fun j c => cloneRel r y c j) //
    (∑ c, b.1 c = total) ∧ ∀ c, b.1 c ≤ 1}
  let f (b : B) : A := ⟨⟨aggregate y b.1.1,
    (cloneHall_iff_aggregateHall r y b.1.1).mp b.1.2⟩, by
      change (∑ i, aggregate y b.1.1 i) = total
      exact (Fintype.sum_sigma _).symm.trans b.2.1⟩
  refine (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun a => ?_)
  let e (i : L) := squarefreeCompositionEquiv (y i) (a.1.1 i)
  refine
    { toFun := fun b i => e i ⟨fun k => b.1.1.1 ⟨i, k⟩,
        congrFun (congrArg (fun a : A => a.1.1) b.2) i,
        fun k => b.1.2.2 ⟨i, k⟩⟩
      invFun := fun s => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let b (c : Copies y) := ((e c.1).symm (s c.1)).1 c.2
    have hs (i : L) := ((e i).symm (s i)).2
    have hb : aggregate y b = a.1.1 := funext fun i => (hs i).1
    refine ⟨⟨⟨b, (cloneHall_iff_aggregateHall r y b).mpr (hb.symm ▸ a.1.2)⟩, ?_⟩, ?_⟩
    · constructor
      · rw [Fintype.sum_sigma]
        exact (congrArg (fun z : L → ℕ => ∑ i, z i) hb).trans a.2
      · exact fun c => (hs c.1).2 c.2
    · exact Subtype.ext (Subtype.ext hb)
  · rintro ⟨b, hb⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext c
    exact congrFun (congrArg Subtype.val ((e c.1).symm_apply_apply _)) c.2
  · intro s
    funext i
    exact (e i).apply_symm_apply (s i)

/-- Counting squarefree fibers gives ordinary binomial coefficients,
also for empty copy groups and prescribed total zero. -/
theorem squarefreeHall_card (r : L → R → Prop) (y : L → ℕ) (total : ℕ) :
    letI := fintypeTotalHall r total
    Nat.card {b : HallDemands (fun j c => cloneRel r y c j) //
      (∑ c, b.1 c = total) ∧ ∀ c, b.1 c ≤ 1} =
      ∑ a : TotalHall r total, ∏ i, Nat.choose (y i) (a.1.1 i) := by
  let := fintypeTotalHall r total
  rw [Nat.card_congr (squarefreeHallEquivSubsets r y total), Nat.card_sigma]
  simp only [Nat.card_pi, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

end ThawinrakLatticeCount

