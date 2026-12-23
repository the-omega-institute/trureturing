/- GID: D5/S3/Combinatorics/Polycubes/BoundaryCapacity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/BoundaryCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact even-width margin capacity for cooperative fill time. -/
module

public import D5.S3.Combinatorics.Polycubes.CooperativeFillTime

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.BoundaryCapacity

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open scoped BigOperators
variable {d w : ℕ}

def capacity (left right : Fin d → ℕ) (i : Fin d) : ℕ :=
  if 0 < left i ∧ 0 < right i then min (left i) (right i) else max (left i) (right i)

def capacitySum (left right : Fin d → ℕ) : ℕ :=
  ∑ i, capacity left right i

private def evenProbe {m : ℕ} (hm : 0 < m) (left right : Fin d → ℕ) : Point d (2*m) :=
  fun i => ⟨if left i = 0 then 0 else if right i = 0 then 2*m-1
    else if right i ≤ left i then m else m-1, by
      split <;> (try split) <;> (try split) <;> omega⟩

private theorem evenProbe_bound {m : ℕ} (hm : 0 < m) (left right : Fin d → ℕ)
    (s : Offset d) (hs : coarseBox left right s) (i : Fin d) :
    saving (s i) (evenProbe hm left right i) ≤
      if i ∈ bilateralAxes left right then m else 0 := by
  classical
  have hbox := hs i
  by_cases hl : left i = 0
  · have hn : ¬ s i < 0 := by
      rw [hl] at hbox
      omega
    simp [evenProbe, saving, bilateralAxes, hl, hn]
  · by_cases hr : right i = 0
    · have hp : ¬ 0 < s i := by
        rw [hr] at hbox
        omega
      simp [evenProbe, saving, bilateralAxes, hl, hr, hp]
    · have hl' := Nat.pos_of_ne_zero hl
      have hr' := Nat.pos_of_ne_zero hr
      simp only [bilateralAxes, Finset.mem_filter, Finset.mem_univ, true_and, hl', hr', ite_true]
      unfold saving evenProbe
      simp only [hl, hr, ite_false]
      split <;> (try split) <;> (try split) <;> omega

private theorem evenProbe_capacity {m : ℕ} (hm : 0 < m) (left right : Fin d → ℕ)
    (s : Offset d) (hs : coarseBox left right s) (i : Fin d)
    (h : i ∈ bilateralAxes left right → saving (s i) (evenProbe hm left right i) = m) :
    (s i).natAbs ≤ capacity left right i := by
  have hbox := hs i
  by_cases hbil : 0 < left i ∧ 0 < right i
  · have hi : i ∈ bilateralAxes left right := by simp [bilateralAxes, hbil]
    have hh := h hi
    have hl : left i ≠ 0 := Nat.ne_of_gt hbil.1
    have hr : right i ≠ 0 := Nat.ne_of_gt hbil.2
    unfold evenProbe saving at hh
    simp only [hl, hr, ite_false] at hh
    unfold capacity
    rw [ite_eq_left hbil]
    by_cases hside : right i ≤ left i
    · rw [ite_eq_left hside] at hh
      have hpos : 0 < s i := by
        by_contra! hp
        rw [ite_eq_right (by omega : ¬ 0 < s i)] at hh
        split at hh <;> omega
      rw [min_eq_right hside]
      omega
    · rw [ite_eq_right hside] at hh
      have hneg : s i < 0 := by
        by_contra! hn
        split at hh <;> (try split at hh) <;> omega
      rw [min_eq_left (by omega)]
      omega
  · unfold capacity
    rw [ite_eq_right hbil]
    have hl := le_max_left (left i) (right i)
    have hr := le_max_right (left i) (right i)
    omega

private theorem even_necessary {m : ℕ} (hm : 0 < m) (left right : Fin d → ℕ)
    (S : Set (Offset d)) (hS : ∀ s ∈ S, coarseBox left right s)
    (D : ℕ) (hD : Closest S D)
    (hfill : FillBy S (threshold (bilateralAxes left right).card (2*m) D) (2*m)) :
    D ≤ capacitySum left right := by
  classical
  let B := bilateralAxes left right
  have hcap : B.card ≤ capacitySum left right := by
    calc
      B.card = ∑ i : Fin d, if i ∈ B then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [B]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ B
        · have hbi : 0 < left i ∧ 0 < right i := by simpa [B, bilateralAxes] using hi
          simp [hi, capacity, hbi, Nat.succ_le_of_lt hbi.1, Nat.succ_le_of_lt hbi.2]
        · simp [hi, capacity]
  by_cases hsmall : D ≤ B.card
  · exact hsmall.trans hcap
  obtain ⟨s, hs, hdist⟩ := hfill (evenProbe hm left right)
  let t := evenProbe hm left right
  let capA : Fin d → ℕ := fun i => if i ∈ B then m else 0
  have hterms : ∀ i, saving (s i) (t i) ≤ capA i :=
    fun i => evenProbe_bound hm left right s (hS s hs) i
  have hsumcap : ∑ i, capA i = B.card*m := by
    simp only [capA]
    rw [← Finset.sum_filter]
    simp [B, Nat.mul_comm]
  have hsaving : ∑ i, saving (s i) (t i) ≤ B.card*m := by
    rw [← hsumcap]
    exact Finset.sum_le_sum (fun i _ => hterms i)
  have hsum := source_sum s t
  have hwD : B.card*m ≤ (2*m)*D := by
    calc
      _ ≤ D*m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [Nat.mul_comm D m, Nat.mul_assoc, Nat.two_mul]
        omega
  change sourceDist s t ≤ threshold B.card (2*m) D at hdist
  unfold threshold at hdist
  rw [min_eq_left (by omega : B.card ≤ D)] at hdist
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ))] at hdist
  have hM : coarseDist s = D := by
    have hge := hD.1 s hs
    by_contra! hne
    have hgt : D < coarseDist s := by omega
    have hprod : (2*m)*D < (2*m)*coarseDist s := Nat.mul_lt_mul_of_pos_left hgt (by omega)
    omega
  rw [hM] at hsum
  have heq : ∑ i, saving (s i) (t i) = B.card*m := by
    omega
  have hpoint : ∀ i, saving (s i) (t i) = capA i := by
    intro i
    have htotal : (∑ i, saving (s i) (t i)) = ∑ i, capA i := heq.trans hsumcap.symm
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hterms j)).mp
      htotal i (Finset.mem_univ _)
  calc
    D = coarseDist s := hM.symm
    _ ≤ capacitySum left right := by
      apply Finset.sum_le_sum
      intro i _
      apply evenProbe_capacity hm left right s (hS s hs) i
      intro hi
      rw [hpoint i]
      simp [capA, B, hi]


private theorem allocate_on {ι : Type} (capacity : ι → ℕ) (s : Finset ι) (n : ℕ)
    (hn : n ≤ ∑ i ∈ s, capacity i) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ capacity i) ∧ ∑ i ∈ s, a i = n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hn
    exact ⟨fun _ => 0, fun i => Nat.zero_le (capacity i), by simp [hn]⟩
  | @insert i s hi ih =>
    let m := min n (capacity i)
    have hm : n - m ≤ ∑ j ∈ s, capacity j := by
      rw [Finset.sum_insert hi] at hn
      dsimp [m]
      omega
    obtain ⟨a, ha, hs⟩ := ih (n - m) hm
    let b := Function.update a i m
    have hsum : ∑ j ∈ s, b j = ∑ j ∈ s, a j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) m a
    refine ⟨b, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        simp [b, m]
      · simpa [b, Function.update_of_ne hji] using ha j
    · rw [Finset.sum_insert hi, hsum, hs]
      simp only [b, Function.update_self]
      omega

private theorem allocate {ι : Type} [Fintype ι] (capacity : ι → ℕ)
    (n : ℕ) (hn : n ≤ ∑ i, capacity i) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ capacity i) ∧ ∑ i, a i = n :=
  allocate_on capacity Finset.univ n hn

private theorem allocate_with_support {ι : Type} [Fintype ι] (B : Finset ι)
    (capacity : ι → ℕ) (hB : ∀ i ∈ B, 0 < capacity i) (n : ℕ)
    (hn : n ≤ ∑ i, capacity i) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ capacity i) ∧ ∑ i, a i = n ∧
      (B.filter (fun i => a i ≠ 0)).card = min B.card n := by
  classical
  by_cases hsmall : n ≤ B.card
  · obtain ⟨A, hAB, hcard⟩ := Finset.exists_subset_card_eq hsmall
    let a : ι → ℕ := fun i => if i ∈ A then 1 else 0
    refine ⟨a, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ A
      · simpa [a, hi] using (Nat.succ_le_of_lt (hB i (hAB hi)))
      · simp [a, hi]
    · simp only [a]
      rw [← Finset.sum_filter]
      simp [hcard]
    · have he : B.filter (fun i => a i ≠ 0) = A := by
        ext i
        by_cases hi : i ∈ A
        · simp [a, hi, hAB hi]
        · simp [a, hi]
      rw [he, hcard, min_eq_right hsmall]
  · let base : ι → ℕ := fun i => if i ∈ B then 1 else 0
    have hb (i : ι) : base i ≤ capacity i := by
      by_cases hi : i ∈ B
      · simpa [base, hi] using (Nat.succ_le_of_lt (hB i hi))
      · simp [base, hi]
    have hbase : ∑ i, base i = B.card := by
      simp only [base]
      rw [← Finset.sum_filter]
      simp
    have hrem : n - B.card ≤ ∑ i, (capacity i - base i) := by
      rw [Finset.sum_tsub_distrib Finset.univ fun i _ => hb i, hbase]
      omega
    obtain ⟨a, ha, hsum⟩ := allocate (fun i => capacity i - base i) (n - B.card) hrem
    refine ⟨fun i => base i + a i, ?_, ?_, ?_⟩
    · intro i
      have ha' := ha i
      have hb' := hb i
      change base i + a i ≤ capacity i
      omega
    · rw [Finset.sum_add_distrib, hbase, hsum]
      omega
    · have he : B.filter (fun i => base i + a i ≠ 0) = B := by
        apply Finset.filter_true_of_mem
        intro i hi
        simp [base, hi]
      rw [he, min_eq_left (by omega)]


private def admissibleSources (left right : Fin d → ℕ) (a : Fin d → ℕ) :
    Set (Offset d) := {s | coarseBox left right s ∧ ∀ i, (s i).natAbs = a i}

private def chooseOffset (left right : Fin d → ℕ) (a : Fin d → ℕ) (t : Point d w) :
    Offset d := fun i => if left i = 0 then (a i : ℤ)
      else if right i = 0 then -(a i : ℤ)
      else if w-1-t i ≤ (t i).val then (a i : ℤ) else -(a i : ℤ)

private theorem choose_mem (left right : Fin d → ℕ) (a : Fin d → ℕ) (t : Point d w)
    (ha : ∀ i, a i ≤ capacity left right i) :
    chooseOffset left right a t ∈ admissibleSources left right a := by
  refine ⟨?_, ?_⟩
  · intro i
    have hai := ha i
    unfold capacity at hai
    unfold chooseOffset
    by_cases hl : left i = 0
    · simp [hl] at hai
      simp only [hl, ite_true]
      omega
    · by_cases hr : right i = 0
      · simp [hr] at hai
        simp only [hl, hr, ite_false, ite_true]
        omega
      · have hb : 0 < left i ∧ 0 < right i :=
          ⟨Nat.pos_of_ne_zero hl, Nat.pos_of_ne_zero hr⟩
        rw [ite_eq_left hb] at hai
        simp only [hl, hr, ite_false]
        split <;> omega
  · intro i
    unfold chooseOffset
    split <;> (try split) <;> (try split) <;> simp

private theorem choose_saving (left right : Fin d → ℕ) (a : Fin d → ℕ) (t : Point d w)
    (i : Fin d) :
    (if i ∈ bilateralAxes left right ∧ a i ≠ 0 then w/2 else 0) ≤
      saving (chooseOffset left right a t i) (t i) := by
  classical
  by_cases h : i ∈ bilateralAxes left right ∧ a i ≠ 0
  · have hb : 0 < left i ∧ 0 < right i := by simpa [bilateralAxes] using h.1
    rw [ite_eq_left h]
    have hl := Nat.ne_of_gt hb.1
    have hr := Nat.ne_of_gt hb.2
    have hapos : 0 < a i := Nat.pos_of_ne_zero h.2
    have ht := (t i).isLt
    unfold chooseOffset
    simp only [hl, hr, ite_false]
    by_cases hp : w-1-(t i).val ≤ (t i).val
    · rw [ite_eq_left hp]
      unfold saving
      rw [ite_eq_left (by omega : 0 < (a i : ℤ))]
      omega
    · rw [ite_eq_right hp]
      unfold saving
      rw [ite_eq_right (by omega : ¬ 0 < -(a i : ℤ)),
        ite_eq_left (by omega : -(a i : ℤ) < 0)]
      omega
  · simp [h]

private theorem sufficient {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ)
    (D : ℕ) (hD : D ≤ capacitySum left right) :
    ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      ∀ n, FullAfter left right w S n ↔ threshold (bilateralAxes left right).card w D ≤ n := by
  classical
  let B := bilateralAxes left right
  have hb : ∀ i ∈ B, 0 < capacity left right i := by
    intro i hi
    have hh : 0 < left i ∧ 0 < right i := by simpa [B,bilateralAxes] using hi
    rw [capacity, ite_eq_left hh]
    exact lt_min hh.1 hh.2
  obtain ⟨a, ha, hsum, hcard⟩ := allocate_with_support B (capacity left right) hb D hD
  let S := admissibleSources left right a
  have hS : ∀ s ∈ S, coarseBox left right s := fun s hs => hs.1
  have hd (s : Offset d) (hs : s ∈ S) : coarseDist s = D := by
    unfold coarseDist
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => hs.2 i
  have hc : Closest S D := by
    refine ⟨fun s hs => (hd s hs).symm.le, ?_⟩
    let t : Point d w := fun i => ⟨0, hw⟩
    have h := choose_mem left right a t ha
    exact ⟨chooseOffset left right a t,h,hd _ h⟩
  refine ⟨S,hS,hc,fun n => ⟨(actual_bounds hw left right S hS D hc).1 n, ?_⟩⟩
  intro hn
  apply (fullAfter_iff_fillBy hw left right S hS n).mpr
  intro t
  let s := chooseOffset left right a t
  have hs : s ∈ S := choose_mem left right a t ha
  refine ⟨s,hs, ?_⟩
  have hsave : min B.card D * (w/2) ≤ ∑ i, saving (s i) (t i) := by
    calc
      _ = ((B.filter fun i => a i ≠ 0).card) * (w/2) := by rw [hcard]
      _ = ∑ i : Fin d, if i ∈ B ∧ a i ≠ 0 then w/2 else 0 := by
        rw [← Finset.sum_filter]
        have he : Finset.univ.filter (fun i => i ∈ B ∧ a i ≠ 0) =
            B.filter (fun i => a i ≠ 0) := by ext i; simp
        rw [he]
        simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => choose_saving left right a t i
  have hcost := source_sum s t
  rw [hd s hs] at hcost
  change threshold B.card w D ≤ n at hn
  unfold threshold at hn
  omega

/-- Exact sufficient capacity at every positive width, and necessary at even widths. -/
theorem capacity_criterion (hw : 0 < w) (left right : Fin d → ℕ) (D : ℕ) :
    (D ≤ capacitySum left right →
      ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
        ∀ n, FullAfter left right w S n ↔ threshold (bilateralAxes left right).card w D ≤ n) ∧
    (Even w → (∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      FullAfter left right w S (threshold (bilateralAxes left right).card w D)) →
      D ≤ capacitySum left right) := by
  refine ⟨sufficient hw left right D, ?_⟩
  rintro ⟨m,hm⟩ ⟨S,hS,hD,hfill⟩
  have hmpos : 0 < m := by omega
  have he : w = 2*m := by omega
  have hf := (fullAfter_iff_fillBy hw left right S hS _).mp hfill
  rw [he] at hf
  exact even_necessary hmpos left right S hS D hD hf

#print axioms capacity_criterion

private def oddLeft : Fin 2 → ℕ := fun _ => 1
private def oddRight : Fin 2 → ℕ := fun _ => 2

private def oddA : Offset 2 := fun i => if i = 0 then 2 else -1
private def oddB : Offset 2 := fun i => if i = 0 then -1 else 2
private def oddSources : Set (Offset 2) := {oddA, oddB}

theorem odd_counterexample :
    ∃ (left right : Fin 2 → ℕ) (S : Set (Offset 2)),
      (∀ s ∈ S, coarseBox left right s) ∧ Closest S 3 ∧
      capacitySum left right = 2 ∧ (bilateralAxes left right).card = 2 ∧
      ∀ n, FullAfter left right 3 S n ↔ 7 ≤ n := by
  classical
  have hS : ∀ s ∈ oddSources, coarseBox oddLeft oddRight s := by
    intro s hs
    have he : s = oddA ∨ s = oddB := by simpa [oddSources] using hs
    rcases he with rfl | rfl <;>
      intro i <;> by_cases hi : i = 0 <;> simp [oddLeft, oddRight, oddA, oddB, hi]
  have ha : coarseDist oddA = 3 := by decide
  have hb : coarseDist oddB = 3 := by decide
  have hc : Closest oddSources 3 := by
    refine ⟨?_,⟨oddA,by simp [oddSources],ha⟩⟩
    intro s hs
    have he : s = oddA ∨ s = oddB := by simpa [oddSources] using hs
    rcases he with rfl | rfl <;> simp [ha,hb]
  have hcap : capacitySum oddLeft oddRight = 2 := by decide
  have hk : (bilateralAxes oddLeft oddRight).card = 2 := by decide
  refine ⟨oddLeft,oddRight,oddSources,hS,hc,hcap,hk,fun n => ⟨?_,?_⟩⟩
  · intro h
    have hl := (actual_bounds (w := 3) (by decide) oddLeft oddRight oddSources hS 3 hc).1 n h
    simpa [hk,threshold] using hl
  · intro hn
    apply (fullAfter_iff_fillBy (w := 3) (by decide) oddLeft oddRight oddSources hS n).mpr
    intro t
    have hdist (t : Point 2 3) : sourceDist oddA t ≤ 7 ∨ sourceDist oddB t ≤ 7 := by
      simp only [sourceDist, Fin.sum_univ_two, axisCost, oddA, oddB]
      simp [saving]
      have h0 := (t 0).isLt
      have h1 := (t 1).isLt
      omega
    rcases hdist t with h | h
    · exact ⟨oddA,by simp [oddSources],h.trans hn⟩
    · exact ⟨oddB,by simp [oddSources],h.trans hn⟩

#print axioms odd_counterexample

end D5.S3.Combinatorics.Polycubes.BoundaryCapacity
