/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricCapacity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeMetricCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit common-denominator and magnitude bounds for a rational angular table sum give polynomial bit length to its exact value even when the number of address assignments is exponential. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricOracle

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricCapacity
set_option autoImplicit false

open GridIncidence GridPortPartition TwoSquareTransfer KleinOctantSATRawPortPrecision
open KleinOctantSATNegativeEdgeInterpolation
open scoped Classical
variable {q : ℕ}
abbrev Row := Address × Address

def denom (d : Row → ℕ) := ∏ i, d i
def numer (n : Row → ℤ) (d : Row → ℕ) (i : Row) := n i*(∏ j ∈ Finset.univ.erase i, (d j:ℤ))
def table (n : EdgeId q → Row → ℤ) (d : EdgeId q → Row → ℕ) : Table q :=
  fun e i j => (n e (i,j):ℚ)/(d e (i,j):ℚ)

private theorem entry (n : Row → ℤ) (d : Row → ℕ) (pos : ∀ i, 0<d i) (i : Row) :
    (denom d:ℚ)*((n i:ℚ)/(d i:ℚ))=(numer n d i:ℚ) := by
  unfold denom numer
  rw [←Finset.mul_prod_erase _ d (Finset.mem_univ i)]
  push_cast
  have nz : (d i:ℚ)≠0 := by exact_mod_cast (pos i).ne'
  field_simp

noncomputable def numerator (n : EdgeId q → Row → ℤ) (d : EdgeId q → Row → ℕ) : ℤ :=
  ∑ h : Active q → Address, ∏ e, numer (n e) (d e) (addressAt h (recordEnds e).1,addressAt h (recordEnds e).2)

theorem clear (n : EdgeId q → Row → ℤ) (d : EdgeId q → Row → ℕ) (pos : ∀ e i, 0<d e i) :
    ((∏ e, denom (d e):ℕ):ℚ)*evaluate (table n d)=(numerator n d:ℚ) := by
  simp only [evaluate,table,numerator,Nat.cast_prod,Int.cast_sum,Int.cast_prod,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => entry (n e) (d e) (pos e) _

private theorem prod_bound {I : Type*} (s : Finset I) (v : I → ℕ) (B : ℕ) (h : ∀ i,v i≤B) :
    ∏ i ∈ s,v i≤B^s.card := by
  simpa only [Finset.prod_const] using Finset.prod_le_prod (s:=s) (fun i _ => h i)

private theorem row_card : Fintype.card Row=4096 := by simp [Row,Address]

private theorem local_bound (n : Row → ℤ) (d : Row → ℕ) (B : ℕ)
    (hn : ∀ i,(n i).natAbs≤B) (hd : ∀ i,d i≤B) (i : Row) : (numer n d i).natAbs≤B^4096 := by
  unfold numer
  rw [Int.natAbs_mul]
  have cast_prod : (∏ j ∈ Finset.univ.erase i, (d j:ℤ))= (↑(∏ j ∈ Finset.univ.erase i, d j):ℤ) := by push_cast; rfl
  rw [cast_prod,Int.natAbs_natCast]
  have h := prod_bound (Finset.univ.erase i) d B hd
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,row_card] at h
  rw [show 4096-1=4095 by decide] at h
  exact (Nat.mul_le_mul (hn i) h).trans_eq (by rw [←pow_succ'])

theorem capacity (n : EdgeId q → Row → ℤ) (d : EdgeId q → Row → ℕ) (B : ℕ)
    (hn : ∀ e i,(n e i).natAbs≤B) (hd : ∀ e i,d e i≤B) :
    ∏ e, denom (d e)≤B^(4096*countEdges q) ∧
    (numerator n d).natAbs≤64^(Fintype.card (Active q))*B^(4096*countEdges q) := by
  have de (e : EdgeId q) : denom (d e)≤B^4096 := by
    simpa only [Finset.card_univ,row_card,denom] using prod_bound Finset.univ _ _ (hd e)
  constructor
  · simpa only [Finset.card_univ,pow_mul] using prod_bound Finset.univ (fun e => denom (d e)) (B^4096) de
  · let val (h : Active q → Address) (e : EdgeId q) :=
      numer (n e) (d e) (addressAt h (recordEnds e).1,addressAt h (recordEnds e).2)
    have term (h : Active q → Address) : |∏ e,val h e|≤(B^(4096*countEdges q):ℕ) := by
      rw [Finset.abs_prod]
      have each (e : EdgeId q) : |val h e|≤(B^4096:ℕ) := by
        rw [←Int.natCast_natAbs]
        exact_mod_cast (local_bound (n e) (d e) B (hn e) (hd e) (addressAt h (recordEnds e).1,addressAt h (recordEnds e).2))
      have bd := Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _ => abs_nonneg (val h e)) (fun e _ => each e)
      simpa only [Finset.prod_const,Finset.card_univ,Nat.cast_pow,pow_mul] using bd
    have total := (Finset.abs_sum_le_sum_abs (fun h => ∏ e,val h e) Finset.univ).trans
      (Finset.sum_le_sum (fun h _ => term h))
    change (∑ h, ∏ e,val h e).natAbs≤_
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs, Nat.cast_mul]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul] using total


end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricCapacity
