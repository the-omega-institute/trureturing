/- GID: D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp
   mirror-E: none(waiver:symbolic-weighted-parity-sharpness)
   anchors: []
   utility: none
   digest: The weighted shifted-cube parity cap is attained along a full segment and rank-window witnesses are exact. -/

import D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitSharp
open WeightedCircuitParity
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem at_level (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (hl : a-b ≤ x) (hr : x ≤ a) :
    pairParity a b x = (a+b-x)/2 ∧
    discardTent a b x = (x-a+b)/2 := by
  have hx : 0 ≤ x := by linarith
  rw [pairParity_tents a b x hb hab]
  unfold tent discardTent tent
  rw [abs_of_nonneg hx, max_eq_left (show 0 ≤ a+b-x by linarith),
    max_eq_right (show a-b-x ≤ 0 by linarith),
    abs_of_nonpos (show x-a ≤ 0 by linarith),
    max_eq_left (show 0 ≤ b - -(x-a) by linarith)]
  constructor <;> ring

private theorem off_level (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (ho : a+b ≤ |x|) :
    pairParity a b x = 0 ∧ discardTent a b x = 0 := by
  have hp : pairParity a b x = 0 := by
    rw [pairParity_trapezoid a b x hb hab, tent,
      max_eq_right (show a+b-|x| ≤ 0 by linarith), zero_div, min_eq_right hb]
  have hh := discardTent_constraints a b x hb hab
  exact ⟨hp, le_antisymm (hp ▸ hh.2.1) hh.1⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem levelShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x W : R) (k : ℕ) (U : Finset ι) :
    signedShift (x+((Fintype.card ι : R)-2*(k:R))*W) (fun _ : ι => W) U =
        x+2*((U.card:R)-(k:R))*W := by
  unfold signedShift
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  ring

private theorem offRankAbs {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x W : R} {k l : ℕ} (hx : 0 ≤ x) (hW : x ≤ W) (hn : l ≠ k) :
    W ≤ |x+2*((l:R)-(k:R))*W| := by
  rcases lt_or_gt_of_ne hn with h | h
  · have hs : (l:R)+1 ≤ k := by exact_mod_cast h
    have hmul := mul_nonneg (by linarith : 0 ≤ (k:R)-(l:R)-1)
      (show 0 ≤ W by linarith)
    have hf := neg_abs_le (x+2*((l:R)-(k:R))*W)
    nlinarith
  · have hs : (k:R)+1 ≤ l := by exact_mod_cast h
    have hmul := mul_nonneg (by linarith : 0 ≤ (l:R)-(k:R)-1)
      (show 0 ≤ W by linarith)
    have hf := le_abs_self (x+2*((l:R)-(k:R))*W)
    nlinarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem rank_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (z : R) :
    (∑ U : Finset ι, if U.card = k then z else 0) =
      ((Fintype.card ι).choose k : R)*z := by
  classical
  have hf : (Finset.univ.filter (fun U : Finset ι => U.card = k)) =
      (Finset.univ : Finset ι).powersetCard k := by
    ext U
    simp [Finset.mem_powersetCard]
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]

/-- Equal residual weights realize the entire two-coordinate sharp segment on any
chosen rank, not just the maximum value. -/
theorem weightedCubeParity_segment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (hl : a-b ≤ x) (hr : x ≤ a) (k : ℕ) :
    let t := x+((Fintype.card ι : R)-2*(k:R))*(a+b)
    let w := fun _ : ι => a+b
    let M := ((Fintype.card ι).choose k : R)
    (∑ U : Finset ι, (if U.card % 2 = k % 2
        then pairParity a b (signedShift t w U)
        else -pairParity a b (signedShift t w U))) = M*((a+b-x)/2) ∧
    (∑ U : Finset ι, discardTent a b (signedShift t w U)) = M*((x-a+b)/2) := by
  dsimp only
  have hx : 0 ≤ x := by linarith
  have hW : x ≤ a+b := by linarith
  constructor
  · rw [← rank_sum (ι := ι) k ((a+b-x)/2)]
    apply Finset.sum_congr rfl
    intro U _
    rw [levelShift]
    by_cases hU : U.card = k
    · simp [hU, (at_level a b x hb hab hl hr).1]
    · have h0 := (off_level a b _ hb hab (offRankAbs hx hW hU)).1
      simp [hU, h0]
  · rw [← rank_sum (ι := ι) k ((x-a+b)/2)]
    apply Finset.sum_congr rfl
    intro U _
    rw [levelShift]
    by_cases hU : U.card = k
    · simp [hU, (at_level a b x hb hab hl hr).2]
    · have h0 := (off_level a b _ hb hab (offRankAbs hx hW hU)).2
      simp [hU, h0]

/-- The parity-specific bound is attained at every rank attaining the combinatorial
cap, with strictly positive arbitrary smallest weights allowed. -/
theorem weightedCubeParity_attains {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (hl : a-b ≤ x) (hr : x ≤ a) (k p M : ℕ)
    (hp : k % 2 = p) (hM : (Fintype.card ι).choose k = M) :
    let t := x+((Fintype.card ι : R)-2*(k:R))*(a+b)
    let w := fun _ : ι => a+b
    (∑ U : Finset ι, ((if U.card % 2 = p then pairParity a b (signedShift t w U)
      else -pairParity a b (signedShift t w U)) +
      discardTent a b (signedShift t w U))) = (M:R)*b := by
  have h := weightedCubeParity_segment (ι := ι) a b x hb hab hl hr k
  dsimp only at h ⊢
  rw [Finset.sum_add_distrib, ← hp, h.1, h.2, hM]
  ring

/-- An entire rank fits in the sharp interval exactly when the shift lies
between the two endpoints obtained from the minimum and maximum rank sums. -/
theorem rank_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a t L H : R) (w : ι → R) (k : ℕ)
    (hlo : ∀ U : Finset ι, U.card = k → L ≤ ∑ i ∈ U, w i)
    (hhi : ∀ U : Finset ι, U.card = k → (∑ i ∈ U, w i) ≤ H)
    (el : ∃ U : Finset ι, U.card = k ∧ (∑ i ∈ U, w i) = L)
    (eh : ∃ U : Finset ι, U.card = k ∧ (∑ i ∈ U, w i) = H) :
    (∀ U : Finset ι, U.card = k → |signedShift t w U| ≤ a) ↔
      (∑ i, w i)-a-2*L ≤ t ∧ t ≤ (∑ i, w i)+a-2*H := by
  have hx (U : Finset ι) : signedShift t w U = t-(∑ i, w i)+2*(∑ i ∈ U, w i) := by
    unfold signedShift
    rw [Finset.mul_sum]
  constructor
  · intro hh
    obtain ⟨U, hu, hlu⟩ := el
    obtain ⟨V, hv, hhv⟩ := eh
    have hau := (abs_le.mp (hh U hu)).1
    have hav := (abs_le.mp (hh V hv)).2
    rw [hx, hlu] at hau
    rw [hx, hhv] at hav
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htl, hth⟩ U hU
    rw [hx, abs_le]
    exact ⟨by linarith [hlo U hU], by linarith [hhi U hU]⟩

private theorem kernel_add_of_le (a b x : R)
    (hb : 0 ≤ b) (hab : b ≤ a) (h : |x| ≤ a) :
    pairParity a b x + discardTent a b x = b := by
  rw [pairParity_tents a b x hb hab]
  unfold discardTent tent
  rw [abs_of_nonpos (show |x|-a ≤ 0 by linarith),
    max_eq_left (show 0 ≤ a+b-|x| by linarith)]
  by_cases h' : |x| ≤ a-b
  · rw [max_eq_left (show 0 ≤ a-b-|x| by linarith),
      max_eq_right (show b - -(|x|-a) ≤ 0 by linarith)]
    ring
  · rw [max_eq_right (show a-b-|x| ≤ 0 by linarith),
      max_eq_left (show 0 ≤ b - -(|x|-a) by linarith)]
    ring

private theorem kernel_sub_of_ge (a b x : R)
    (hb : 0 ≤ b) (hab : b ≤ a) (h : a ≤ |x|) :
    -pairParity a b x + discardTent a b x = 0 := by
  rw [pairParity_tents a b x hb hab]
  unfold discardTent tent
  rw [abs_of_nonneg (show 0 ≤ |x|-a by linarith),
    max_eq_right (show a-b-|x| ≤ 0 by linarith)]
  have he : b-(|x|-a)=a+b-|x| := by ring
  rw [he]
  ring

private theorem shift_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a t : R) (w : ι → R) (hw : ∀ i, a ≤ w i)
    {U V : Finset ι} (he : U ⊆ V) :
    2*a*((V.card:R)-(U.card:R)) ≤ signedShift t w V - signedShift t w U := by
  have hq := Finset.sum_sdiff he (f := fun i => 2*w i)
  have hdelta : signedShift t w V - signedShift t w U =
      ∑ i ∈ V \ U, 2*w i := by unfold signedShift; linarith
  have h := Finset.sum_le_sum (s := V \ U)
    (f := fun _ => 2*a) (g := fun i => 2*w i) (fun i _ => by linarith [hw i])
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset he,
    Nat.cast_sub (Finset.card_le_card he)] at h
  rw [hdelta, mul_comm]
  exact h

/-- Testing all sets on a maximizing level suffices; every other rank is
automatically discarded by the signed parity aggregate. -/
theorem rank_plateau_attains {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b t : R) (hb : 0 ≤ b) (hab : b ≤ a)
    (w : ι → R) (hw : ∀ i, a ≤ w i) (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hfit : ∀ U : Finset ι, U.card = k → |signedShift t w U| ≤ a) :
    (∑ U : Finset ι, ((if U.card % 2 = k % 2 then pairParity a b (signedShift t w U)
      else -pairParity a b (signedShift t w U)) +
      discardTent a b (signedShift t w U))) = ((Fintype.card ι).choose k : R)*b := by
  rw [← rank_sum (ι := ι) k b]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hU : U.card = k
  · have hh := kernel_add_of_le a b _ hb hab (hfit U hU)
    simpa [hU] using hh
  · have hfar (d : ℕ)
        (hd : U.card+d ≤ k ∨ k+d ≤ U.card) :
        2*a*(d:R)-a ≤ |signedShift t w U| := by
      have ha : 0 ≤ a := hb.trans hab
      rcases hd with hd | hd
      · obtain ⟨V, hUV, _, hV⟩ :=
          Finset.exists_subsuperset_card_eq (Finset.subset_univ U)
            (by omega : U.card ≤ k) (by simpa using hk)
        have hgap := shift_gap a t w hw hUV
        rw [hV] at hgap
        have hd' : (U.card:R)+(d:R) ≤ (k:R) := by exact_mod_cast hd
        have hm := mul_nonneg (show 0 ≤ 2*a by linarith)
          (show 0 ≤ (k:R)-(U.card:R)-(d:R) by linarith)
        have htop := (abs_le.mp (hfit V hV)).2
        have hbot := neg_abs_le (signedShift t w U)
        nlinarith
      · obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq (by omega : k ≤ U.card)
        have hgap := shift_gap a t w hw hVU
        rw [hV] at hgap
        have hd' : (k:R)+(d:R) ≤ (U.card:R) := by exact_mod_cast hd
        have hm := mul_nonneg (show 0 ≤ 2*a by linarith)
          (show 0 ≤ (U.card:R)-(k:R)-(d:R) by linarith)
        have hbot := (abs_le.mp (hfit V hV)).1
        have htop := le_abs_self (signedShift t w U)
        nlinarith
    by_cases hp : U.card % 2 = k % 2
    · have h2 := hfar 2 (by omega)
      have h0 := off_level a b (signedShift t w U) hb hab (by norm_num at h2; linarith)
      simp [hU, hp, h0.1, h0.2]
    · have h1 := hfar 1 (by omega)
      have h0 := kernel_sub_of_ge a b (signedShift t w U) hb hab (by norm_num at h1; linarith)
      simpa [hU, hp] using h0

#print axioms rank_plateau_attains
#print axioms rank_window
#print axioms weightedCubeParity_segment
#print axioms weightedCubeParity_attains

end D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitSharp
