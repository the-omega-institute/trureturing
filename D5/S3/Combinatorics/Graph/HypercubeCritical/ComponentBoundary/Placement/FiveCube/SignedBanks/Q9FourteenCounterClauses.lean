import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenSeqCounter

set_option autoImplicit false

namespace FourteenSeqCounter

open Sat

/-- The four admissible local rules of a sequential threshold counter. -/
inductive Step where
  | enter
  | carry (j : Nat)
  | increment (j : Nat)
  | overflow

/-- Recover a single CNF row from its counter column and rule. -/
def stepClause (base : Nat) (xs : List Literal) (k d : Nat) : Step → Clause
  | .enter => [(input xs d).negate, .pos (base + offset k d 0)]
  | .carry j => [.neg (base + offset k d j), .pos (base + offset k (d+1) j)]
  | .increment j => [(input xs (j + d + 1)).negate, .neg (base + offset k d j),
      .pos (base + offset k d (j+1))]
  | .overflow => [(input xs (k+d)).negate, .neg (base + offset k d (k-1))]

def Step.valid (n k d : Nat) : Step → Prop
  | .enter | .overflow => True
  | .carry j => j < k ∧ d + 1 < n - k
  | .increment j => j + 1 < k

instance (n k d : Nat) (s : Step) : Decidable (s.valid n k d) := by
  cases s <;> unfold Step.valid <;> infer_instance

private theorem step_mem_upper {base k d : Nat} {xs : List Literal} {s : Step}
    (hk : 0 < k) (hn : k + 1 < xs.length) (hd : d < xs.length - k)
    (hs : s.valid xs.length k d) :
    stepClause base xs k d s ∈ upper base xs k := by
  simp only [upper, show ¬xs.length ≤ k by omega, show k ≠ 0 by omega,
    show xs.length ≠ k + 1 by omega, ite_false]
  refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd, ?_⟩
  cases s with
  | enter => exact List.mem_cons_self
  | carry j =>
    have hj : j < k := hs.1
    have hn := hs.2
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
    exact List.mem_append_left _ (by
      rw [if_pos hn]
      exact List.mem_cons_self)
  | increment j =>
    have hj : j + 1 < k := hs
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr (by omega), List.mem_append_right _ ?_⟩)
    rw [if_pos hj]
    exact List.mem_cons_self
  | overflow =>
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨k - 1, List.mem_range.mpr (by omega), List.mem_append_right _ ?_⟩)
    rw [if_neg (by omega)]
    simp only [stepClause, show k - 1 + d + 1 = k+d by omega]
    exact List.mem_cons_self

theorem lower_step_mem {base lo hi d : Nat} {xs : List Literal} {s : Step}
    (hk : 0 < xs.length - lo) (hn : xs.length - lo + 1 < xs.length)
    (hd : d < xs.length - (xs.length - lo))
    (hs : s.valid xs.length (xs.length - lo) d) :
    stepClause base (xs.map Literal.negate) (xs.length - lo) d s ∈ row base xs lo hi := by
  have hu := step_mem_upper (base := base) (xs := xs.map Literal.negate) (d := d) (s := s)
    hk (by simpa only [List.length_map] using hn) (by simpa only [List.length_map] using hd)
    (by simpa only [List.length_map] using hs)
  dsimp only [row]
  rw [if_neg (by omega : ¬xs.length < lo)]
  exact List.mem_map.mpr ⟨_, List.mem_append_left _ hu, rfl⟩

theorem upper_step_mem {base lo hi d : Nat} {xs : List Literal} {s : Step}
    (hk : 0 < hi) (hn : hi + 1 < xs.length) (hd : d < xs.length - hi)
    (hs : s.valid xs.length hi d) :
    stepClause (base + auxSize xs.length (xs.length - lo)) xs hi d s ∈ row base xs lo hi := by
  have hu := step_mem_upper (base := base + auxSize xs.length (xs.length - lo))
    (xs := xs) hk hn hd hs
  dsimp only [row]
  exact List.mem_map.mpr ⟨_, List.mem_append_right _ hu, rfl⟩

end FourteenSeqCounter
