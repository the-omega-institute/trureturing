/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallBooleanCounting
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallBooleanCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean full Hall comparisons at nonpositive integer thresholds recover the number of vertex covers of a balanced bipartite graph. A growing vector retains every solved cardinality layer; each of 2n padded matrices takes at most 4n+1 comparison bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCoverLayers
import D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallBooleanCounting
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATMultipleCutBudget KleinOctantSATHallCoverLayers
open KleinOctantSATHallSieveInterpolation KleinOctantSATHallThreshold
variable {n : ℕ}

/-- Append the unique new layer determined by the next binomial reading. -/
def table (read : ℕ → ℚ) : (k : ℕ) → Vector ℚ k
  | 0 => #v[]
  | k+1 =>
    let old := table read k
    old.push (read (k+1) - ∑ i : Fin k, ((k+1).choose (i.val+1):ℚ)*old[i.val])

private theorem row (x : Bits n) (read : ℕ → ℚ)
    (ok : ∀ d, 0<d → d≤2*n → read d=reading x d) (k : ℕ) (hk : k≤2*n)
    (i : ℕ) (hi : i<k) : (table read k)[i]=slice (board x) i (-1) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases small : i<k
    · rw [table,Vector.getElem_push_lt small]
      exact ih (by omega) i small
    · have same : i=k := by omega
      subst i
      rw [table,Vector.getElem_push_eq,ok (k+1) (by omega) hk,triangular_count x hk,sum_range_succ]
      simp only [Nat.choose_self,Nat.cast_one,one_mul]
      have rows (j : Fin k) : (table read k)[j.val]=slice (board x) j.val (-1) := ih (by omega) _ j.isLt
      simp_rw [rows]
      rw [←Fin.sum_univ_eq_sum_range]
      ring

def result (n : ℕ) (read : ℕ → ℚ) : ℚ :=
  let layers := table read (2*n)
  1+∑ i : Fin (2*n),layers[i.val]

theorem recover (x : Bits n) (read : ℕ → ℚ) (ok : ∀ d,0<d → d≤2*n → read d=reading x d) :
    result n read=(covers x).card := by
  rw [result,total]
  simp_rw [row x read ok _ le_rfl _ (Fin.isLt _)]
  rw [←Fin.sum_univ_eq_sum_range]

/-- The comparator receives a Boolean matrix and the unsigned magnitude of its negative threshold. -/
def search (ask : Bits (n+n) → ℕ → Bool) (x : Bits n) (d : ℕ) :=
  BinaryBoxMinimum.bisect (ask (padded x d)) (4*n+1) 0

def Accurate (ask : Bits (n+n) → ℕ → Bool) := ∀ y j, ask y j=true ↔
  -(j:ℚ) < aeval (bit y) (polynomial (bank (n+n) (n+n)))

theorem search_spec (x : Bits n) {ask : Bits (n+n) → ℕ → Bool} (ok : Accurate ask) (d : ℕ) :
    (search ask x d).1=reading x d ∧ (search ask x d).2.length=4*n+1 ∧
    ∀ j∈(search ask x d).2,j.size≤4*n+1 := by
  classical
  let y := padded x d
  have banks : bank (n+n) (n+n)=bank (n+n) n := by
    apply Finset.ext
    intro r
    unfold bank
    rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and,KleinOctantSATHallRectangles.radius]
    omega
  have spec (j : ℕ) : ask y j=true ↔ reading x d≤j := by
    rw [ok,banks,counts]
    change -(j:ℚ)<1-(reading x d:ℚ) ↔ _
    rw [show -(j:ℚ)<1-(reading x d:ℚ) ↔ (reading x d:ℚ)<(j+1:ℕ) by push_cast; constructor <;> intro h <;> linarith]
    exact_mod_cast Nat.lt_succ_iff
  have bound : reading x d ≤ 2^(4*n) := by
    have cap := (le_trans (card_filter_le ..) (card_le_univ (bank (n+n) n)) :
      reading x d ≤ Fintype.card (KleinOctantSATHallRectangles.Rect (n+n)))
    simpa [KleinOctantSATHallRectangles.Rect,←pow_add,show n+n+(n+n)=4*n by omega] using cap
  have upper : reading x d<0+2^(4*n+1) := by rw [pow_succ]; have := Nat.two_pow_pos (4*n); omega
  obtain ⟨val,len,range⟩ := BinaryBoxMinimum.recover (ask y) _ _ _ (Nat.zero_le _) upper (fun j _ _ => spec j)
  exact ⟨val,len,fun j hj => Nat.size_le.mpr (by simpa using (range j hj).2)⟩

theorem count_via_comparisons (x : Bits n) {ask : Bits (n+n) → ℕ → Bool} (ok : Accurate ask) :
    result n (fun d => ((search ask x d).1:ℚ))=(covers x).card := by
  apply recover
  intro d _ _
  rw [(search_spec x ok d).1]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallBooleanCounting
