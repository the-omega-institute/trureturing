/- GID: D5/S3/Geometry/AngularReadouts/ExactOneQuarticGap
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneQuarticGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A degree-at-most-four budget cannot achieve a candidate count strictly between its tight power-of-two lower bound and three halves of that bound. -/
import D5.S3.Geometry.AngularReadouts.ExactOneQuarticThreshold

namespace D5.S3.Geometry.AngularReadouts.ExactOneQuarticGap
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneVertexMarginal ExactOneSingleVertexChoice
open ExactOneQuarticThreshold SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ}

private theorem low_step (H : Edges n) (p : Perm n) (hp : Supported H p) (S : Finset (Vertex n))
    {v : Vertex n} (fresh : v∉S) (low : degree H v≤3) :
    3*cost H p S≤4*cost H p (insert v S) := by
  have eq := update H p S fresh
  have le := drop_le H p hp S v
  have one : 0<degree H v := by
    rw [←star_card]
    exact card_pos.mpr ⟨_,ExactOneChordDensity.in_star H hp v⟩
  generalize hd : degree H v=d at *
  generalize hr : dropRank H p S v=r at *
  interval_cases d <;> interval_cases r <;> norm_num at * <;> omega

theorem gap (H : Edges n) (p : Perm n) (hp : Supported H p) (cap : ∀ v, degree H v≤4)
    (T : Finset (Vertex n)) (k b : ℕ) (budget : T.card≤k) (scale : cost H p ∅=2^k*2^b) :
    cost H p T=2^b ∨ 3*2^b≤2*cost H p T := by
  let C := cost H p
  have mono := Nat.pow_le_pow_right (by decide : 0<2) budget
  have bound : 2^b ≤ C T := by
    have h := (certificate H p hp cap T).1.trans (Nat.mul_le_mul_right (C T) mono)
    rw [scale] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  by_cases quartic : ∀ v∈T, degree H v=4
  · have power : C T=2^(2*T.card+rank (graph H p T)) := by
      change (∏ v∈T, degree H v)*2^_=_
      rw [prod_congr rfl quartic,prod_const,show 4=(2:ℕ)^2 by decide,←pow_mul,pow_add]
    by_cases eq : C T=2^b
    · exact Or.inl eq
    · have lt : 2^b<C T := lt_of_le_of_ne bound (Ne.symm eq)
      rw [power] at lt
      have exp := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      have twice := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt exp)
      rw [pow_succ] at twice
      rw [←power] at twice
      right; change 3*2^b≤2*C T; omega
  · push Not at quartic
    obtain ⟨v,hv,small⟩ := quartic
    let U := T.erase v
    have low : degree H v≤3 := by have := cap v; omega
    have step := low_step H p hp U (notMem_erase v T) low
    rw [show insert v U=T from insert_erase hv] at step
    have cert := (certificate H p hp cap U).1
    have size : T.card=U.card+1 := (card_erase_add_one hv).symm
    have chain : 3*C ∅≤2*2^T.card*C T := calc
      _ ≤ 3*(2^U.card*C U) := Nat.mul_le_mul_left _ cert
      _ = 2^U.card*(3*C U) := by ring
      _ ≤ 2^U.card*(4*C T) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [size,pow_succ]; ring
    have final : 2^k*(3*2^b)≤2^k*(2*C T) := calc
      _ = 3*C ∅ := by change _=3*cost H p ∅; rw [scale]; ring
      _ ≤ _ := chain
      _ = 2^T.card*(2*C T) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ mono
    exact Or.inr (Nat.le_of_mul_le_mul_left final (by positivity))

end D5.S3.Geometry.AngularReadouts.ExactOneQuarticGap
