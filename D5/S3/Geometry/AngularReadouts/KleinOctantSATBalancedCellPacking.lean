/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCellPacking
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCellPacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every half split of the cells of an n-square matrix contains at least floor(n/8) row- and column-disjoint two-by-two blocks with opposite-colored diagonal positions. -/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCellPacking
set_option autoImplicit false

open Finset
abbrev Cell (n : ℕ) := Fin n × Fin n
variable {n g : ℕ}

/-- First and second members of each pair lie on opposite sides of the cut. -/
structure Packing (red : Finset (Cell n)) (g : ℕ) where
  row : (Fin g × Bool) ↪ Fin n
  col : (Fin g × Bool) ↪ Fin n
  first : ∀ i,(row (i,false),col (i,false))∈red
  second : ∀ i,(row (i,true),col (i,true))∉red

private theorem avoid (H : Finset (Cell n)) (r c : Finset (Fin n))
    (large : (r.card+c.card)*n<H.card) : ∃ x∈H,x.1∉r ∧ x.2∉c := by
  by_contra! bad
  have sub : H⊆(r ×ˢ univ) ∪ (univ ×ˢ c) := by
    intro x hx
    by_cases h : x.1∈r
    · exact mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,bad x hx h⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  simp only [card_product,card_univ,Fintype.card_fin] at le
  rw [add_mul] at large
  rw [Nat.mul_comm n c.card] at le
  omega

private def push (e : (Fin g × Bool) ↪ Fin n) (a b : Fin n) (ne : a≠b)
    (freshA : ∀ t,e t≠a) (freshB : ∀ t,e t≠b) : (Fin (g+1) × Bool) ↪ Fin n where
  toFun t := Fin.cases (fun j => if j then b else a) (fun i j => e (i,j)) t.1 t.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · cases x <;> cases y <;> simp [ne,Ne.symm ne]
    · cases x <;> simp [Ne.symm (freshA _),Ne.symm (freshB _)]
    · cases y <;> simp [freshA _,freshB _]
    · simp

theorem pack (red : Finset (Cell n)) (hr : n*n/2≤red.card) (hb : n*n/2≤redᶜ.card)
    (g : ℕ) (budget : 8*g≤n) : Nonempty (Packing red g) := by
  classical
  induction g with
  | zero =>
    let emp : (Fin 0 × Bool) ↪ Fin n := ⟨fun x => x.1.elim0,fun x => x.1.elim0⟩
    exact ⟨⟨emp,emp,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ g ih =>
    obtain ⟨P⟩ := ih (by omega)
    let rs := univ.map P.row
    let cs := univ.map P.col
    have cards (e : (Fin g × Bool) ↪ Fin n) : (univ.map e).card=g*2 := by simp
    have bound : (4*g+2)*n<n*n/2 := by
      have less := Nat.mul_lt_mul_of_pos_right (show 2*(4*g+2)+1 < n by omega) (show 0<n by omega)
      have gap : 2*((4*g+2)*n)+2≤n*n := by nlinarith [show 0<n by omega]
      omega
    obtain ⟨a,ar,ra,ca⟩ := avoid red rs cs (by dsimp only [rs,cs]; rw [cards,cards]; nlinarith)
    have next : ((insert a.1 rs).card+(insert a.2 cs).card)*n<redᶜ.card := by
      rw [card_insert_of_notMem ra,card_insert_of_notMem ca]
      dsimp only [rs,cs]; rw [cards,cards]; nlinarith
    obtain ⟨b,bb,rb,cb⟩ := avoid redᶜ (insert a.1 rs) (insert a.2 cs) next
    have outside (e : (Fin g × Bool) ↪ Fin n) (v : Fin n) (h : v∉univ.map e) (t) : e t≠v :=
      fun eq => h (mem_map.mpr ⟨t,mem_univ _,eq⟩)
    have br : b.1 ≠ a.1 ∧ b.1 ∉ rs := by simpa only [mem_insert,not_or] using rb
    have bc : b.2 ≠ a.2 ∧ b.2 ∉ cs := by simpa only [mem_insert,not_or] using cb
    refine ⟨⟨push P.row a.1 b.1 br.1.symm (outside _ _ ra) (outside _ _ br.2),
      push P.col a.2 b.2 bc.1.symm (outside _ _ ca) (outside _ _ bc.2),?_,?_⟩⟩
    · exact Fin.cases ar P.first
    · exact Fin.cases (mem_compl.mp bb) P.second

def firstHalf (order : Cell n ≃ Fin (n*n)) := univ.filter fun x => (order x).val<n*n/2

theorem middle (order : Cell n ≃ Fin (n*n)) : Nonempty (Packing (firstHalf order) (n/8)) := by
  have h : (firstHalf order).card=n*n/2 := by
    let e : ↥(firstHalf order) ≃ Fin (n*n/2) :=
      { toFun := fun x => ⟨(order x.val).val,(mem_filter.mp x.property).2⟩
        invFun := fun i => ⟨order.symm ⟨i.val,by have := i.isLt; omega⟩,by simp [firstHalf,i.isLt]⟩
        left_inv := by intro x; apply Subtype.ext; simp
        right_inv := by intro i; apply Fin.ext; simp }
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e
  apply pack _ h.ge
  · rw [Finset.card_compl,h]; simp only [Cell,Fintype.card_prod,Fintype.card_fin]; omega
  · omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCellPacking
