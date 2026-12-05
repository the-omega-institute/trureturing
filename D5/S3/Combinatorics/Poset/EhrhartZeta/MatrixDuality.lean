/- GID: D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/EhrhartZeta/MatrixDuality
   mirror-E: none(waiver:symbolic-finite-preorder-transportation-proof)
   anchors: []
   utility: none
   digest: The Ehrhart-zeta matrix of a finite preorder transposes under order duality. -/

import D5.S3.Combinatorics.Poset.EhrhartZeta.RootedTransportation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical
open SimpleGraph MatrixEhrhartZeta

namespace MatrixTransportation

variable {L R : Type*} {r : L → R → Prop}

private abbrev transpose (r : L → R → Prop) : R → L → Prop := fun v u => r u v

private def edgeSwap (r : L → R → Prop) : Edge r ≃ Edge (transpose r) where
  toFun e := ⟨e.val.swap, e.property⟩
  invFun e := ⟨e.val.swap, e.property⟩
  left_inv := by rintro ⟨⟨u, v⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨v, u⟩, h⟩; rfl

private def swapEdges (P : Edge r → Prop) : Edge (transpose r) → Prop :=
  P ∘ (edgeSwap r).symm

private def swapFlow (f : Flow r) : Flow (transpose r) :=
  f ∘ (edgeSwap r).symm

private def graphSwap (P : Edge r → Prop) : graph P ≃g graph (swapEdges P) where
  toEquiv := Equiv.sumComm L R
  map_rel_iff' := by rintro (u | v) (u' | v') <;> rfl

variable [Fintype L] [Fintype R]

private theorem swapFlow_row (f : Flow r) (v : R) :
    row (swapFlow f) v = col f v := by
  rw [row_eq_sum, col_eq_sum]
  refine Fintype.sum_equiv (edgeSwap r).symm _ _ fun e => ?_
  rfl

private theorem swapFlow_col (f : Flow r) (u : L) :
    col (swapFlow f) u = row f u := by
  rw [col_eq_sum, row_eq_sum]
  refine Fintype.sum_equiv (edgeSwap r).symm _ _ fun e => ?_
  rfl

private theorem swapFlow_cycle {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) :
    swapFlow (fundamentalCycle hT e) =
      fundamentalCycle ((graphSwap P).isTree_iff.mp hT) (edgeSwap r e) := by
  let hT' := (graphSwap P).isTree_iff.mp hT
  let f := swapFlow (fundamentalCycle hT e)
  let g := fundamentalCycle hT' (edgeSwap r e)
  have hsub : f - g = 0 := by
    apply eq_zero_of_forest_balance hT'.isAcyclic
    · intro d hd
      have hd' : ¬P ((edgeSwap r).symm d) := hd
      change f d - g d = 0
      unfold f g swapFlow Function.comp
      rw [fundamentalCycle_at_outside hT _ _ hd', fundamentalCycle_at_outside hT' _ _ hd]
      simp [(edgeSwap r).symm_apply_eq]
    · intro v
      rw [balance_sub, fundamentalCycle_balance]
      rcases v with v | u
      · change row f v - 0 = 0
        simp [f, swapFlow_row, col, fundamentalCycle_balance]
      · have hu : col f u = 0 := by
          simp [f, swapFlow_col, row, fundamentalCycle_balance]
        simpa [col] using hu
  exact sub_eq_zero.mp hsub


variable [LinearOrder (Edge r)]

private abbrev transposeOrder (r : L → R → Prop) [LinearOrder (Edge r)] :
    LinearOrder (Edge (transpose r)) :=
  LinearOrder.lift' (edgeSwap r).symm (edgeSwap r).symm.injective

omit [Fintype L] [Fintype R] in
private theorem swapFlow_lex (f g : Flow r) :
    letI := transposeOrder r
    LexLT (swapFlow f) (swapFlow g) ↔ LexLT f g := by
  let := transposeOrder r
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨(edgeSwap r).symm i, fun j hj => ?_, hlt⟩
    have hj' : edgeSwap r j < i := by
      change (edgeSwap r).symm (edgeSwap r j) < (edgeSwap r).symm i
      simpa only [Equiv.symm_apply_apply] using hj
    simpa only [swapFlow, Function.comp_apply, Equiv.symm_apply_apply, Pi.toLex_apply] using hi _ hj'
  · rintro ⟨i, hi, hlt⟩
    refine ⟨edgeSwap r i, fun j hj => ?_, ?_⟩
    · change (edgeSwap r).symm j < (edgeSwap r).symm (edgeSwap r i) at hj
      exact hi _ (by simpa only [Equiv.symm_apply_apply] using hj)
    · change swapFlow f (edgeSwap r i) < swapFlow g (edgeSwap r i)
      simpa only [swapFlow, Function.comp_apply, Equiv.symm_apply_apply, Pi.toLex_apply] using hlt

private theorem transpose_cycleTest {P : Edge r → Prop} (hT : (graph P).IsTree) :
    letI := transposeOrder r
    PassesCycleTest ((graphSwap P).isTree_iff.mp hT) ↔ PassesCycleTest hT := by
  let := transposeOrder r
  have atEdge (e : Edge r) :
      LexLT 0 (fundamentalCycle ((graphSwap P).isTree_iff.mp hT) (edgeSwap r e)) ↔
        LexLT 0 (fundamentalCycle hT e) := by
    rw [← swapFlow_cycle hT e]
    exact swapFlow_lex 0 _
  constructor
  · intro h e he
    have hn : ¬swapEdges P (edgeSwap r e) := by simpa [swapEdges] using he
    exact (atEdge e).mp (h (edgeSwap r e) hn)
  · intro h d hd
    obtain ⟨e, rfl⟩ := (edgeSwap r).surjective d
    apply (atEdge e).mpr
    apply h e
    simpa [swapEdges] using hd

private theorem admissible_swap_iff (P : Edge r → Prop) :
    letI := transposeOrder r
    (∃ hT : (graph (swapEdges P)).IsTree, PassesCycleTest hT) ↔
      ∃ hT : (graph P).IsTree, PassesCycleTest hT := by
  let := transposeOrder r
  constructor
  · rintro ⟨hT', h⟩
    let hT := (graphSwap P).isTree_iff.mpr hT'
    exact ⟨hT, (transpose_cycleTest hT).mp h⟩
  · rintro ⟨hT, h⟩
    exact ⟨(graphSwap P).isTree_iff.mp hT, (transpose_cycleTest hT).mpr h⟩

/-- Transposing a tree preserves admissibility when the same edge order is used. -/
private noncomputable def admissibleTreesEquivTranspose :
    letI := transposeOrder r
    AdmissibleTrees r ≃ AdmissibleTrees (transpose r) := by
  letI := transposeOrder r
  refine
    { toFun := fun T => ⟨swapEdges T.val, (admissible_swap_iff T.val).mpr T.property⟩
      invFun := fun U => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let P := U.val ∘ edgeSwap r
    have hP : swapEdges P = U.val := by
      funext d
      simp [swapEdges, P]
    exact ⟨P, (admissible_swap_iff P).mp (hP.symm ▸ U.property)⟩
  · intro T
    apply Subtype.ext
    funext e
    simp [swapEdges]
  · intro U
    apply Subtype.ext
    funext d
    simp [swapEdges]

/-- Read the left demands off the same admissible trees as the right demands. -/
noncomputable def admissibleTreesEquivLeft (r : L → R → Prop) [LinearOrder (Edge r)]
    [Nonempty L] (root : R) : AdmissibleTrees r ≃ StrictHallDemands (fun v u => r u v) := by
  letI := transposeOrder r
  exact admissibleTreesEquivTranspose.trans (admissibleTreesEquivStrictHall (transpose r) root)

/-- The common admissible trees pair the right and left degree-minus-one vectors. -/
noncomputable def strictHallEquivTranspose (r : L → R → Prop) (rootL : L) (rootR : R) :
    StrictHallDemands r ≃ StrictHallDemands (fun v u => r u v) := by
  letI : Nonempty L := ⟨rootL⟩
  letI : Nonempty R := ⟨rootR⟩
  letI : LinearOrder (Edge r) :=
    LinearOrder.lift' (Finite.equivFin (Edge r)) (Finite.equivFin (Edge r)).injective
  exact (admissibleTreesEquivStrictHall r rootL).symm.trans (admissibleTreesEquivLeft r rootR)

end MatrixTransportation

namespace MatrixEhrhartZeta

/-- Athanasiadis–Chapoton Conjecture 4.2, including the empty ground set and zero indices. -/
theorem matrix_duality {E : Type*} [Fintype E] [Preorder E] (k l : ℕ) :
    Nat.card (Chains (E := E) k l) = Nat.card (Chains (E := Eᵒᵈ) l k) := by
  rw [card_chains_eq_card_strictHallDemands, card_dualChains_eq_card_transposeStrictHallDemands]
  exact Nat.card_congr (MatrixTransportation.strictHallEquivTranspose _ none none)

end MatrixEhrhartZeta
