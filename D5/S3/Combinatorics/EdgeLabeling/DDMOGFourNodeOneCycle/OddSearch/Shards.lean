import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Checker

/-! A check by independent residue classes of the first balanced group. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

/-- Restrict the choice of the first group by the sum of its offsets. -/
def hasWitnessInResidue (n L modulus residue : ℕ) : Bool :=
  let table := splitTable n L
  match offsets L with
  | [] => false
  | a :: later =>
    (table[a - 1]?.getD []).any fun s =>
      (s.points.sum % modulus == residue) && s.points.all (a :: later).contains &&
        coverAny table 3 (later.filter fun x => !s.points.contains x) (fun tail =>
          let ss := s :: tail
          (ss.countP (fun t => t.imbalance != 0) != 1) && assign L ss (offsets n) [] 0)

/-- Independent residue checks imply the unrestricted rejection. -/
theorem hasWitness_eq_false_of_residues {n L modulus : ℕ} (pos : 0 < modulus)
    (h : ∀ i < modulus, hasWitnessInResidue n L modulus i = false) :
    hasWitness n L = false := by
  unfold hasWitness
  cases he : offsets L with
  | nil => rfl
  | cons a later =>
    rw [coverAny]
    apply List.any_eq_false.mpr
    intro s hs
    have reject := h (s.points.sum % modulus) (Nat.mod_lt _ pos)
    simp only [hasWitnessInResidue, he] at reject
    have blocked := List.any_eq_false.mp reject s hs
    simpa only [beq_self_eq_true, Bool.true_and, Function.comp_def, Bool.and_assoc] using blocked

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
