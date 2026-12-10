/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallRectangles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallRectangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean matrix has no perfect matching exactly when it contains an all-zero rectangle with row and column counts summing to n+1. Each such rectangle is the unique obstruction on the board that deletes exactly its cells. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingCutSignature

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRectangles
set_option autoImplicit false

open Finset Equiv KleinOctantSATBalancedCellPacking KleinOctantSATMultipleCutBudget
open KleinOctantSATMatchingCutSignature
variable {n : ℕ}
abbrev Rect (n : ℕ) := Finset (Fin n) × Finset (Fin n)
def Boundary (r : Rect n) := r.1.card+r.2.card=n+1
def Blank (x : Bits n) (r : Rect n) := ∀ i∈r.1,∀ j∈r.2,x (i,j)=false
def radius (r : Rect n) := min r.1.card r.2.card
def Passes (k : ℕ) (x : Bits n) := ∀ r : Rect n,Boundary r → radius r≤k → ¬Blank x r

private def neighbors (x : Bits n) (T : Finset (Fin n)) :=
  T.biUnion (fun j => univ.filter fun i => x (i,j)=true)

private theorem hall (x : Bits n) : ¬Matches x ↔ ∃ T,(neighbors x T).card<T.card := by
  let E (i j : Fin n) := x (i,j)
  change (¬∃ p : Perm (Fin n),∀ j,E (p j) j=true) ↔ _
  rw [←PermutationTiles.partition_boolean_pos_iff,Nat.not_lt,Nat.le_zero]
  exact PermutationTiles.partition_boolean_zero_iff E

theorem obstruction (x : Bits n) : ¬Matches x ↔ ∃ r : Rect n,Boundary r ∧ Blank x r := by
  rw [hall]
  constructor
  · rintro ⟨T,lt⟩
    have lim : n+1-T.card≤(neighbors x T)ᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      omega
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq lim
    have le : T.card≤n := by simpa using T.card_le_univ
    refine ⟨(S,T),show S.card+T.card=n+1 by omega,?_⟩
    intro i hi j hj
    have no := mem_compl.mp (sub hi)
    cases h : x (i,j) with
    | false => rfl
    | true => exact False.elim (no (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  · rintro ⟨⟨S,T⟩,size,zero⟩
    have sub : neighbors x T⊆Sᶜ := by
      intro i hi
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
      exact mem_compl.mpr fun hs => Bool.noConfusion (((mem_filter.mp h).2).symm.trans (zero i hs j hj))
    have bd := card_le_card sub
    rw [card_compl,Fintype.card_fin] at bd
    have hs : S.card≤n := by simpa using S.card_le_univ
    change S.card+T.card=n+1 at size
    exact ⟨T,by omega⟩

theorem necessary (k : ℕ) {x : Bits n} (m : Matches x) : Passes k x := by
  intro r b _ h
  exact (obstruction x).mpr ⟨r,b,h⟩ m

def hole (r : Rect n) : Bits n := fun p => decide (p.1∉r.1 ∨ p.2∉r.2)

theorem unique_hole {r s : Rect n} (br : Boundary r) (bs : Boundary s) :
    Blank (hole r) s ↔ s=r := by
  constructor
  · intro blank
    have rl : s.1.card≤n := by simpa using s.1.card_le_univ
    have cl : s.2.card≤n := by simpa using s.2.card_le_univ
    have sizes : s.1.card+s.2.card=n+1 := bs
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.1.card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<s.2.card by omega)
    have edge (a) (ha : a∈s.1) (b) (hb : b∈s.2) : a∈r.1 ∧ b∈r.2 := by
      simpa [hole,not_or] using blank a ha b hb
    have left : s.1⊆r.1 := fun a ha => (edge a ha j hj).1
    have right : s.2⊆r.2 := fun b hb => (edge i hi b hb).2
    have a := card_le_card left
    have b := card_le_card right
    unfold Boundary at br
    exact Prod.ext (eq_of_subset_of_card_le left (by omega)) (eq_of_subset_of_card_le right (by omega))
  · rintro rfl i hi j hj
    simp [hole,hi,hj]

theorem misses_hole {r : Rect n} (br : Boundary r) (k : ℕ) :
    Passes k (hole r) ↔ k<radius r := by
  constructor
  · intro ok
    by_contra! le
    exact ok r br le ((unique_hole br br).mpr rfl)
  · intro small s bs le blank
    obtain rfl := (unique_hole br bs).mp blank
    omega

theorem dimension (n k : ℕ) : (∀ x : Bits n,Passes k x ↔ Matches x) ↔ n≤2*k := by
  constructor
  · intro exactTest
    by_contra! large
    obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=k+1) (by simp; omega)
    obtain ⟨T,_,tz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=n-k) (by simp)
    let r : Rect n := (S,T)
    have b : Boundary r := by change S.card+T.card=n+1; omega
    have small : k<radius r := by change k < min S.card T.card; omega
    have m := (exactTest _).mp ((misses_hole b k).mpr small)
    exact (obstruction _).mpr ⟨r,b,(unique_hole b b).mpr rfl⟩ m
  · intro hn x
    refine ⟨fun ok => ?_,necessary k⟩
    by_contra h
    obtain ⟨r,b,blank⟩ := (obstruction x).mp h
    have small : radius r≤k := by unfold radius; unfold Boundary at b; omega
    exact ok r b small blank


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRectangles
