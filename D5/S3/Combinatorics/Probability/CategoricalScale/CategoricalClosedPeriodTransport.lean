/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedPeriodTransport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedPeriodTransport
   mirror-E: none(waiver:actual-closed-period-transport)
   anchors: []
   utility: none
   digest: Actual minimal-face signed periods are invariant under equality of positive closed-box scale spectra. -/
import D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalClosedPeriodTransport
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open D5.S3.Combinatorics.Probability.CategoricalBoundaryMinimalFace
open D5.S3.Combinatorics.Probability.CategoricalBoundaryComplement
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor

/-- Positive-scale equality preserves the true signed period: a pair of
consecutive sufficiently large period multiples recovers the subgroup
generator from the positive semigroup. -/
theorem eventual_period_unique {P : ℤ→Prop} (d e : ℕ) (hd : 0<d) (he : 0<e)
    (N M : ℤ) (hN : 0<N) (hM : 0<M)
    (hnecD : ∀ m,0<m→P m→(d:ℤ)∣m)
    (hnecE : ∀ m,0<m→P m→(e:ℤ)∣m)
    (htailD : ∀ q : ℤ,N≤q→P ((d:ℤ)*q))
    (htailE : ∀ q : ℤ,M≤q→P ((e:ℤ)*q)) : d=e := by
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have heZ : (0:ℤ)<e := by exact_mod_cast he
  have hdE : (d:ℤ)∣(e:ℤ) := by
    have H₁ := hnecD ((e:ℤ)*M) (mul_pos heZ hM) (htailE M le_rfl)
    have H₂ := hnecD ((e:ℤ)*(M+1)) (mul_pos heZ (by omega)) (htailE (M+1) (by omega))
    have H := dvd_sub H₂ H₁
    convert H using 1
    ring
  have heD : (e:ℤ)∣(d:ℤ) := by
    have H₁ := hnecE ((d:ℤ)*N) (mul_pos hdZ hN) (htailD N le_rfl)
    have H₂ := hnecE ((d:ℤ)*(N+1)) (mul_pos hdZ (by omega)) (htailD (N+1) (by omega))
    have H := dvd_sub H₂ H₁
    convert H using 1
    ring
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hdE) (Int.natCast_dvd_natCast.mp heD)

/-- Exact positive bounded scale equivalence for two actual closed boxes
transfers their minimal-coordinate-face signed period. Both matrices retain
their own lattice and their own determinant bounds. -/
theorem actual_closed_period_transport {I J : Type*} [Fintype I] [Fintype J]
    {r s : ℕ} (D : Matrix (Fin r) I ℤ) (E : Matrix (Fin s) J ℤ)
    (hD : Function.Surjective D.mulVec) (hE : Function.Surjective E.mulVec)
    (B C : ℕ) (hB : 0<B) (hC : 0<C)
    (hminorD : ∀ f : Fin r→I,(D.submatrix id f).det.natAbs≤B)
    (hminorE : ∀ f : Fin s→J,(E.submatrix id f).det.natAbs≤C)
    (y : Fin r→ℤ) (v : Fin s→ℤ) (cap : I→ℤ) (cap' : J→ℤ)
    (hx : ∃ x,BoxFibre D y cap x) (hx' : ∃ x,BoxFibre E v cap' x)
    (hscale : ∀ m : ℤ,0<m→
      ((∃ z : I→ℤ,(∀ i,0≤z i∧z i≤m*cap i)∧D*ᵥz=m • y) ↔
       (∃ z : J→ℤ,(∀ i,0≤z i∧z i≤m*cap' i)∧E*ᵥz=m • v)))
    (d : ℕ) (hd : 0<d)
    (hperiod : ∀ m : ℤ,SignedScale (faceMatrix D y cap) (faceResidual D y cap) m ↔ (d:ℤ)∣m) :
    ∀ m : ℤ,SignedScale (faceMatrix E v cap') (faceResidual E v cap') m ↔ (d:ℤ)∣m := by
  obtain ⟨d₀,hd₀,hdB,hpD,hnD,htD⟩ := original_closed_box_period_conductor D hD B hB hminorD y cap hx
  obtain ⟨e,he,heC,hpE,hnE,htE⟩ := original_closed_box_period_conductor E hE C hC hminorE v cap' hx'
  have hdd₀ : d∣d₀ := Int.natCast_dvd_natCast.mp ((hperiod d₀).mp ((hpD d₀).mpr (dvd_refl _)))
  have hd₀d : d₀∣d := Int.natCast_dvd_natCast.mp ((hpD d).mp ((hperiod d).mpr (dvd_refl _)))
  have hdEq : d₀=d := Nat.dvd_antisymm hd₀d hdd₀
  subst d₀
  let P (m : ℤ) := ∃ z : J→ℤ,(∀ i,0≤z i∧z i≤m*cap' i)∧E*ᵥz=m • v
  have hN : 0<positiveConductor (B/d) := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
  have hM : 0<positiveConductor (C/e) := lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (le_max_left _ _)
  have heq : d=e := by
    apply eventual_period_unique (P:=P) d e hd he _ _ hN hM
    · intro m hm H
      exact hnD m hm ((hscale m hm).mpr H)
    · exact hnE
    · intro q hq
      have hpos : 0<(d:ℤ)*q := mul_pos (by exact_mod_cast hd) (hN.trans_le hq)
      exact (hscale _ hpos).mp (htD q hq)
    · exact htE
  subst e
  exact hpE

#print axioms eventual_period_unique
#print axioms actual_closed_period_transport
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalClosedPeriodTransport
