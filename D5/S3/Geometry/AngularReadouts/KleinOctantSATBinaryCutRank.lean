/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBinaryCutRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBinaryCutRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even on binary adjacency matrices, every exact rational separation of the permanent at the midpoint of any fixed order needs exponentially many terms. Binary probes give an inclusion-triangular matrix with diagonal entries one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOrderedCutBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryCutRank
set_option autoImplicit false

open Finset Matrix KleinOctantSATBalancedCellPacking KleinOctantSATOrderedPermanentProbe
variable {g n : ℕ}
abbrev Subsets (g : ℕ) := Finset (Fin g)
private def mark (s : Subsets g) (i : Fin g) : ℚ := if i∈s then 1 else 0
private def missingBit (s : Subsets g) (i : Fin g) : ℚ := if i∈s then 0 else 1

def table (g : ℕ) : Matrix (Subsets g) (Subsets g) ℚ :=
  fun s t => ∏ i,(mark s i+missingBit t i)

private theorem diagonal (s : Subsets g) : table g s s=1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i∈s <;> simp [mark,missingBit,h]

private theorem outside (s t : Subsets g) (h : ¬t⊆s) : table g s t=0 := by
  obtain ⟨i,it,is⟩ := Finset.not_subset.mp h
  exact prod_eq_zero (mem_univ i) (by simp [mark,missingBit,it,is])

theorem binary_probe_rank (g : ℕ) : (table g).rank=2^g := by
  have ker (v : Subsets g → ℚ) (h : (table g).mulVecLin v=0) : v=0 := by
    funext s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have eq := Finset.sum_eq_single (s:=univ) (f:=fun t => table g s t*v t) s
        (fun t _ ne => by
          by_cases sub : t⊆s
          · rw [ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩),Pi.zero_apply,mul_zero]
          · rw [outside s t sub,zero_mul]) (by simp)
      simpa [diagonal] using eq.symm.trans (congrFun h s)
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ker)
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj]
  simp [Subsets]

theorem binary_exact_width (order : Cell n ≃ Fin (n*n)) {J : Type*} [Fintype J]
    (L R : Square n → J → ℚ)
    (correct : ∀ A B,Binary A → Binary B →
      (splice (firstHalf order) A B).permanent=∑ j,L A j*R B j) : 2^(n/8)≤Fintype.card J := by
  classical
  obtain ⟨P⟩ := middle order
  let left (s : Subsets (n/8)) := probe P (mark s) 0
  let right (t : Subsets (n/8)) := probe P 0 (missingBit t)
  have lb (s) : Binary (left s) := binary_probe _ _ _ (fun i => by by_cases h : i∈s <;> simp [mark,h]) (by simp)
  have rb (t) : Binary (right t) := binary_probe _ _ _ (by simp) (fun i => by by_cases h : i∈t <;> simp [missingBit,h])
  let X : Matrix (Subsets (n/8)) J ℚ := fun s j => L (left s) j
  let Y : Matrix J (Subsets (n/8)) ℚ := fun j t => R (right t) j
  have eq : X*Y=table (n/8) := by
    ext s t
    rw [Matrix.mul_apply]
    change (∑ j,L (left s) j*R (right t) j)=_
    rw [← correct _ _ (lb s) (rb t)]
    dsimp only [left,right]
    rw [locality,value]
    rfl
  have le := (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width
  rwa [eq,binary_probe_rank] at le


end D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryCutRank
