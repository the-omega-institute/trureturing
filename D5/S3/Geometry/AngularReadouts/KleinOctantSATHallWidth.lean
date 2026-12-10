/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallWidth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit bounded Hall threshold has one constant term and a computable binomial sum of rectangle products. The full bank has binomial(2n,n+1) rectangles, and fixed radius gives polynomial width. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold
import Mathlib.Data.Nat.Choose.Bounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWidth
set_option autoImplicit false

open Finset KleinOctantSATHallRectangles KleinOctantSATHallThreshold
variable {n k : ℕ}

def layer (n k s : ℕ) := if min s (n+1-s)≤k then n.choose s*n.choose (n+1-s) else 0

theorem layers (n k : ℕ) : (bank n k).card=∑ s ∈ range (n+1),layer n k s := by
  classical
  have lands (r : Rect n) (_ : r∈bank n k) : r.1.card∈range (n+1) := by
    simpa [Nat.lt_succ_iff] using r.1.card_le_univ
  rw [card_eq_sum_card_fiberwise (f:=fun r : Rect n => r.1.card) lands]
  apply sum_congr rfl
  intro s hs
  have bound : s≤n := by simpa using mem_range.mp hs
  by_cases small : min s (n+1-s)≤k
  · have eq : (bank n k).filter (fun r => r.1.card=s)=
        (univ.powersetCard s) ×ˢ (univ.powersetCard (n+1-s)) := by
      ext ⟨S,T⟩
      rw [mem_filter,bank,mem_filter,mem_product,mem_powersetCard,mem_powersetCard]
      simp only [mem_univ,true_and,subset_univ,radius]
      constructor
      · rintro ⟨⟨sum,_⟩,sz⟩
        exact ⟨sz,by omega⟩
      · rintro ⟨sz,tz⟩
        exact ⟨⟨by omega,by simpa [sz,tz] using small⟩,sz⟩
    simp [eq,layer,small,card_powersetCard]
  · have empty : (bank n k).filter (fun r => r.1.card=s)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro r h eq
      obtain ⟨sum,rad⟩ := (mem_filter.mp h).2
      unfold radius at rad
      have t : r.2.card=n+1-s := by omega
      exact small (by simpa [eq,t] using rad)
    simp [empty,layer,small]

theorem full_card (n k : ℕ) (complete : n≤2*k) : (bank n k).card=(2*n).choose (n+1) := by
  let all := (univ : Finset (Fin n ⊕ Fin n)).powersetCard (n+1)
  let e : ↥(bank n k) ≃ ↥all :=
    { toFun r := ⟨r.val.1.disjSum r.val.2,mem_powersetCard.mpr ⟨subset_univ _,by
        simpa using (mem_filter.mp r.property).2.1⟩⟩
      invFun u := ⟨(u.val.toLeft,u.val.toRight),by
        have eq := (@card_toLeft_add_card_toRight _ _ u.val).trans (mem_powersetCard.mp u.property).2
        exact mem_filter.mpr ⟨mem_univ _,eq,show min u.val.toLeft.card u.val.toRight.card≤k by omega⟩⟩
      left_inv := by intro r; apply Subtype.ext; simp
      right_inv := by intro u; apply Subtype.ext; exact toLeft_disjSum_toRight }
  simpa [all,card_powersetCard,two_mul] using Fintype.card_congr e

theorem polynomial_bound (n k : ℕ) : (bank n k).card≤(n+1)*(n+1)^(2*k) := by
  rw [layers]
  have small (a : ℕ) (h : a≤k) : n.choose a≤(n+1)^k :=
    (Nat.choose_le_pow n a).trans ((Nat.pow_le_pow_left (Nat.le_succ n) a).trans
      (Nat.pow_le_pow_right (by omega) h))
  have pair (s t : ℕ) (sum : s+t=n+1) (hs : s≤n) (ht : t≤n) (rad : min s t≤k) :
      n.choose s*n.choose t≤(n+1)^(2*k) := by
    rw [two_mul,pow_add]
    rcases le_total s t with le|le
    · rw [min_eq_left le] at rad
      rw [←Nat.choose_symm ht]
      exact Nat.mul_le_mul (small s rad) (small _ (by omega))
    · rw [min_eq_right le] at rad
      rw [←Nat.choose_symm hs]
      exact Nat.mul_le_mul (small _ (by omega)) (small t rad)
  calc
    _ ≤ ∑ _ ∈ range (n+1),(n+1)^(2*k) := by
      apply sum_le_sum
      intro s hs
      have sn : s≤n := by simpa using mem_range.mp hs
      unfold layer
      split_ifs with rad
      · by_cases t : n+1-s≤n
        · exact pair s _ (by omega) sn t rad
        · simp [Nat.choose_eq_zero_of_lt (by omega : n<n+1-s)]
      · omega
    _ = _ := by simp


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWidth
