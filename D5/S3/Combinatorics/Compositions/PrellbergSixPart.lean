/- GID: D5/S3/Combinatorics/Compositions/PrellbergSixPart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSixPart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergSixPartPositivity]
   utility: none
   digest: Deterministic six-part statistic and its generating polynomial when the gcd is three. -/

import D5.S3.Combinatorics.Compositions.PrellbergSixPartPositivity

/-! The gcd-three six-part case of Prellberg's Problem 2 (arXiv:2610.26878v1).
Matching active labels preserves rank. Consecutive transported vertices
can lie on different cut rows, so a packet can have non-cover steps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergSixPart

open Polynomial
open PrellbergFourPart (series series_mul_step)
open PrellbergSevenPart (Composition Point compositionEquiv gauss_lattice)
open CylindricPartition.LiUncuDefs (gauss)
open PrellbergRankPackets (EndpointBalance packetCount packetEquiv packetEquiv_rank)
open PrellbergSixPartCorrection (correctionChains)
open PrellbergSixPartRuns (CutPartition cutPartition endpointBalance)
open PrellbergSixPartPositivity (residual_quotient_positive)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {n : ℕ} {start stop : ι → ℕ}

private abbrev PacketLabels {n : ℕ} (h : EndpointBalance 6 start stop) :=
  (Fin ((n - 6) / 3 + 1) × Fin (n + 1)) ⊕ (Σ i : ι, Fin (packetCount h i) × Fin 6)

private def packetize (cuts : CutPartition n start stop)
    (h : EndpointBalance 6 start stop) :
    Point 5 (n - 6) ≃ PacketLabels (n := n) h :=
  cuts.classify.trans (Equiv.sumCongr (Equiv.refl _) (packetEquiv cuts.ordered h))

private def exponent {h : EndpointBalance 6 start stop} (a b : ℕ) :
    PacketLabels (n := n) h → ℕ
  | .inl (anchor, offset) => 3 * anchor.val + offset.val * a
  | .inr ⟨label, packet, offset⟩ => start label + 6 * packet.val + offset.val * b

/-- The exponent of an ordered positive six-part composition. Pair residual
endpoints by residue, rank and lexicographic run label, then match the
active labels in order at each rank. The positivity certificate is used
only in the proof that the two finite matchings exist. -/
def statistic (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) (p : Composition 5 n) : ℕ :=
  let cuts := cutPartition (correctionChains n hn hg)
  let balance := endpointBalance hn hg (residual_quotient_positive hn hg)
  exponent 6 (n + 1) (packetize cuts balance (compositionEquiv (by omega) p))

private theorem rank_packetize (cuts : CutPartition n start stop)
    (h : EndpointBalance 6 start stop)
    (p : Point 5 (n - 6)) :
    (∑ i, p.val i) = exponent 1 1 (packetize cuts h p) := by
  rw [cuts.rank_eq p]
  cases hp : cuts.classify p with
  | inl v => simp [packetize, hp, exponent]
  | inr v =>
    simpa [packetize, hp, exponent] using packetEquiv_rank cuts.ordered h v

/-- The rank census of the first vertices of the residual packets. -/
private noncomputable def packetStarts (h : EndpointBalance 6 start stop) : ℤ[X] :=
  ∑ i : ι, ∑ j : Fin (packetCount h i), X ^ (start i + 6 * j.val)

private theorem sum_exponents (n : ℕ) (h : EndpointBalance 6 start stop) (a b : ℕ) :
    (∑ v : PacketLabels (n := n) h, (X : ℤ[X]) ^ exponent a b v) =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) a +
        packetStarts h * series 6 b := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  congr 1
  · simp only [series, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [exponent, Finset.mul_sum, pow_add, Nat.mul_comm 3]
  · simp only [packetStarts, Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [exponent, series, Finset.mul_sum, pow_add]

private theorem transport_series (C : ℕ) :
    series 6 1 * series C 6 = series C 1 * series 6 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 6 * (series 6 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 6) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 6 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem gauss_one_series (j : ℕ) : gauss j 1 = series j 1 := by
  induction j with
  | zero => simp [gauss, series]
  | succ j ih =>
    rw [gauss, ih]
    simp [gauss, series, Fin.sum_univ_castSucc]

private theorem correction_series (hn : 6 ≤ n) :
    (gauss (n / 3 - 1) 1).comp (X ^ 3) = series ((n - 6) / 3 + 1) 3 := by
  rw [gauss_one_series, show n / 3 - 1 = (n - 6) / 3 + 1 by omega]
  simp only [series, Nat.mul_one]
  change (compRingHom ((X : ℤ[X]) ^ 3)) (∑ i : Fin ((n - 6) / 3 + 1), X ^ i.val) = _
  simp only [map_sum, map_pow]
  apply Finset.sum_congr rfl
  intro i _
  change ((X : ℤ[X]).comp (X ^ 3)) ^ i.val = X ^ (i.val * 3)
  rw [X_comp, ← pow_mul, Nat.mul_comm]

/-- The divisor-three correction and the six-vertex packets give the full
generating polynomial. The last equality identifies it with Prellberg's
`R_(n,6)` using its defining Gaussian quotient. -/
theorem composition_identity (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    let A := (gauss (n / 3 - 1) 1).comp (X ^ 3)
    let P := ∑ p : Composition 5 n, (X : ℤ[X]) ^ statistic hn hg p
    ∃ H : ℤ[X],
      gauss (n - 1) 5 = A * series (n + 1) 1 + H * series 6 1 ∧
      (∀ t, 0 ≤ H.coeff t) ∧
      P = A * series (n + 1) 6 + H * series 6 (n + 1) ∧
      series 6 1 * P = gauss (n - 1) 5 * series 6 (n + 1) := by
  have h₆ : 6 ≤ n := by omega
  let cuts := cutPartition (correctionChains n hn hg)
  have certificate := residual_quotient_positive hn hg
  let balance := endpointBalance hn hg certificate
  have hraw : gauss (n - 1) 5 =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 + packetStarts balance * series 6 1 := by
    calc
      _ = ∑ p : Point 5 (n - 6), (X : ℤ[X]) ^ (∑ i, p.val i) := by
        rw [show n - 1 = (n - 6) + 5 by omega]
        exact gauss_lattice 5 (n - 6)
      _ = ∑ v : PacketLabels (n := n) balance, (X : ℤ[X]) ^ exponent 1 1 v := by
        simp_rw [rank_packetize cuts balance]
        exact (packetize cuts balance).sum_comp (fun v => (X : ℤ[X]) ^ exponent 1 1 v)
      _ = _ := sum_exponents n balance 1 1
  have hstat : (∑ p : Composition 5 n, (X : ℤ[X]) ^ statistic hn hg p) =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 6 +
        packetStarts balance * series 6 (n + 1) :=
    (((compositionEquiv h₆).trans (packetize cuts balance)).sum_comp
      (fun v => (X : ℤ[X]) ^ exponent 6 (n + 1) v)).trans
      (sum_exponents n balance 6 (n + 1))
  have hden : series 6 1 ≠ 0 := by
    intro h
    have hc := congrArg (fun f : ℤ[X] => f.coeff 0) h
    norm_num [series, Fin.sum_univ_succ, coeff_X_pow] at hc
  obtain ⟨H, hH, hnonneg⟩ := certificate
  have hpackets : packetStarts balance = H :=
    mul_right_cancel₀ hden (add_left_cancel (hraw.symm.trans hH))
  dsimp only
  rw [correction_series h₆]
  refine ⟨H, hH, hnonneg, hstat.trans ?_, ?_⟩
  · rw [hpackets]
  · rw [hraw, hstat]
    calc
      _ = series ((n - 6) / 3 + 1) 3 * (series 6 1 * series (n + 1) 6) +
          packetStarts balance * series 6 1 * series 6 (n + 1) := by ring
      _ = _ := by rw [transport_series]; ring

#print axioms statistic
#print axioms composition_identity

end D5.S3.Combinatorics.Compositions.PrellbergSixPart
