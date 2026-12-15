import NativeHopfLocal

namespace NativeHopfSensitivity
open Finset NativeHopfLocal

def put (f : ℕ → ℤ) (a : ℕ) (x : ℤ) (i : ℕ) := if i = a then x else f i

theorem change_one (f : ℕ → ℤ) (n h a : ℕ) (ha : start n h ≤ a) :
    short (put f a 1) n h - short (put f a (-1)) n h =
      ∑ i ∈ range h, ∑ j ∈ range h, (if a < n+i-j then (2:ℤ) else 0) := by
  unfold short
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  let t := start n h
  have ht : t ≤ a := ha
  have e (b : ℕ) : put f a 1 (t+b) - put f a (-1) (t+b) =
      if a-t = b then (2:ℤ) else 0 := by
    unfold put
    split_ifs <;> omega
  change (∑ b ∈ range (n+i-j-t), (put f a 1 (t+b) - put f a (-1) (t+b))) = _
  simp only [e,sum_ite_eq,mem_range]
  split_ifs <;> omega

theorem strict (n h a : ℕ) (ha : start n h ≤ a) (hb : a < n+h-1) :
    let d := ∑ i ∈ range h, ∑ j ∈ range h, (if a < n+i-j then (2:ℤ) else 0)
    0 < d ∧ d < 2*(h:ℤ)^2 := by
  unfold start at ha
  have hm : h-1 ∈ range h := mem_range.mpr (by omega)
  have hz : 0 ∈ range h := mem_range.mpr (by omega)
  constructor
  · apply sum_pos'
    · intro i _
      apply sum_nonneg
      intro j _
      split <;> norm_num
    · refine ⟨h-1,hm,?_⟩
      apply sum_pos'
      · intro j _
        split <;> norm_num
      · exact ⟨0,hz,by rw [ite_eq_left (by omega)]; norm_num⟩
  · rw [show 2*(h:ℤ)^2 = ∑ _i ∈ range h, ∑ _j ∈ range h, (2:ℤ) by simp; ring]
    apply sum_lt_sum
    · intro i _
      apply sum_le_sum
      intro j _
      split <;> norm_num
    · refine ⟨0,hz,?_⟩
      apply sum_lt_sum
      · intro j _
        split <;> norm_num
      · exact ⟨h-1,hm,by rw [ite_eq_right (by omega)]; norm_num⟩

theorem sensitive (f : ℕ → ℤ) (n h a : ℕ) :
    short (put f a 1) n h % (2*(h:ℤ)^2) ≠ short (put f a (-1)) n h % (2*(h:ℤ)^2)
      ↔ start n h ≤ a ∧ a < n+h-1 := by
  constructor
  · intro ne
    by_contra hn
    apply ne
    congr 1
    apply support
    intro b hb hc
    have e : b ≠ a := by rintro rfl; exact hn ⟨hb,hc⟩
    simp [put,e]
  · rintro ⟨ha,hb⟩ eq
    have d := strict n h a ha hb
    dsimp only at d
    rw [← change_one f n h a ha] at d
    have e := Int.emod_eq_of_lt d.1.le d.2
    rw [Int.sub_emod,eq,sub_self,Int.zero_emod] at e
    exact d.1.ne e

#print axioms change_one
#print axioms strict
#print axioms sensitive
end NativeHopfSensitivity
