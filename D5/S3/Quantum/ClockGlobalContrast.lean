/- GID: D5/S3/Quantum/ClockGlobalContrast
   generality: I
   mirror-B: D5/B/S3/Quantum/ClockGlobalContrast
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp squared contrast of a capped covariant clock readout at a prescribed period. -/

import D5.S3.Quantum.Measurement.FiniteDetectionDarkSpace
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp contrast of a periodic clock effect

With prescribed angular energies and a positive period, the period average
fixes each equal-energy compression. Each return-phase sector contributes
one Hermitian swap per disjoint pair of distinct energy labels. The
finite sorted pairing, sector bound and Fourier characterization below
give the sharp squared Hilbert–Schmidt contrast under the spectral cap `2I`.
-/

noncomputable section

namespace D5.S3.Quantum.ClockEnergyPairing

variable {X E : Type*} [Fintype X]

/-- Number of basis indices with energy label `a`. -/
def labelMultiplicity (energy : X → E) (a : E) : ℕ := by
  classical
  exact ((Finset.univ : Finset X).filter fun x => energy x = a).card

/-- Largest energy multiplicity, with value zero in an empty sector. -/
def maxLabelMultiplicity (energy : X → E) : ℕ :=
  (Finset.univ : Finset X).sup fun x => labelMultiplicity energy (energy x)

theorem labelMultiplicity_le_max (energy : X → E) (x : X) :
    labelMultiplicity energy (energy x) ≤ maxLabelMultiplicity energy := by
  unfold maxLabelMultiplicity
  exact Finset.le_sup (f := fun y => labelMultiplicity energy (energy y))
    (Finset.mem_univ x)

theorem maxLabelMultiplicity_le_card (energy : X → E) :
    maxLabelMultiplicity energy ≤ Fintype.card X := by
  classical
  unfold maxLabelMultiplicity
  refine Finset.sup_le fun x _ => ?_
  unfold labelMultiplicity
  exact Finset.card_filter_le _ _

/-- There are exactly `min (N / 2) (N - M)` disjoint pairs of basis indices
with different energy labels, where `N` is the sector dimension and `M`
the largest energy multiplicity. Injectivity of the embedding ensures that
each basis index occurs at most once among all pair endpoints. -/
theorem exists_distinctEnergyPairing (energy : X → E) :
    ∃ p : Fin (min (Fintype.card X / 2)
        (Fintype.card X - maxLabelMultiplicity energy)) × Bool ↪ X,
      ∀ i, energy (p (i, false)) ≠ energy (p (i, true)) := by
  classical
  let N := Fintype.card X
  let M := maxLabelMultiplicity energy
  let k := min (N / 2) (N - M)
  let d := max (N / 2) M
  change ∃ p : Fin k × Bool ↪ X,
    ∀ i, energy (p (i, false)) ≠ energy (p (i, true))

  have hMN : M ≤ N := maxLabelMultiplicity_le_card energy
  have hkhalf : k ≤ N / 2 := min_le_left _ _
  have hkcompl : k ≤ N - M := min_le_right _ _
  have hkd : k ≤ d := hkhalf.trans (le_max_left _ _)
  have hMd : M ≤ d := le_max_right _ _
  have hsum : k + d ≤ N := by
    rcases le_total (N / 2) M with h | h
    · have hd : d = M := max_eq_right h
      rw [hd]
      omega
    · have hd : d = N / 2 := max_eq_left h
      rw [hd]
      omega

  -- Enumerate the finite image of the energy map, giving an order on labels
  -- without any order or finiteness assumption on the ambient type E.
  let labels := (Finset.univ : Finset X).image energy
  let labelEquiv := labels.equivFin
  let code : X → Fin labels.card := fun x =>
    labelEquiv ⟨energy x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  have hcode (x y : X) : code x = code y ↔ energy x = energy y := by
    constructor
    · intro h
      exact congrArg Subtype.val (labelEquiv.injective h)
    · intro h
      exact congrArg labelEquiv (Subtype.ext h)

  -- Sort a nodup list of all basis indices by these label codes.
  let r : X → X → Prop := fun x y => code x ≤ code y
  letI : IsTrans X r := ⟨by
    intro a b c hab hbc
    change code a ≤ code b at hab
    change code b ≤ code c at hbc
    exact le_trans hab hbc⟩
  letI : Std.Total r := ⟨fun a b => le_total (code a) (code b)⟩
  let l₀ := (Finset.univ : Finset X).toList
  let l := l₀.mergeSort (fun x y => decide (r x y))
  have hperm : l.Perm l₀ := List.mergeSort_perm _ _
  have hlen : l.length = N :=
    hperm.length_eq.trans (Finset.length_toList _)
  have hnodup : l.Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : l.Pairwise r := List.pairwise_mergeSort' r l₀
  have hmono : Monotone (fun i : Fin l.length => code (l.get i)) := by
    intro a b hab
    obtain rfl | hab := Fin.eq_or_lt_of_le hab
    · exact le_rfl
    · exact hsorted.rel_get_of_lt hab

  -- The two endpoint ranges [0,k) and [d,d+k) do not overlap.
  let pos : Fin k × Bool → Fin l.length := fun t =>
    ⟨if t.2 then t.1.val + d else t.1.val, by
      have ht := t.1.isLt
      rw [hlen]
      split <;> omega⟩
  have hpos : Function.Injective pos := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    cases b <;> cases c
    · have he : i.val = j.val := by simpa [pos] using hv
      have hij : i = j := Fin.ext he
      subst j
      rfl
    · have he : i.val = j.val + d := by simpa [pos] using hv
      exfalso
      omega
    · have he : i.val + d = j.val := by simpa [pos] using hv
      exfalso
      omega
    · have he : i.val + d = j.val + d := by simpa [pos] using hv
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
  let p : Fin k × Bool ↪ X :=
    ⟨fun t => l.get (pos t), hnodup.injective_get.comp hpos⟩
  refine ⟨p, ?_⟩
  intro i heq

  -- If the endpoints have equal energy, monotonicity puts all d+1
  -- intermediate positions (including the endpoints) in one fiber.
  let a := pos (i, false)
  let b := pos (i, true)
  have ha : a.val = i.val := rfl
  have hb : b.val = i.val + d := rfl
  have he : energy (l.get a) = energy (l.get b) := heq
  have hecode : code (l.get a) = code (l.get b) := (hcode _ _).mpr he
  let interval : Fin (d + 1) → Fin l.length := fun j =>
    ⟨i.val + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      rw [hlen]
      omega⟩
  let intoFiber : Fin (d + 1) → {x : X // energy x = energy (l.get a)} :=
    fun j => ⟨l.get (interval j), by
      have hj := j.isLt
      have hv : (interval j).val = i.val + j.val := rfl
      have hleft : a ≤ interval j := by
        change a.val ≤ (interval j).val
        omega
      have hright : interval j ≤ b := by
        change (interval j).val ≤ b.val
        omega
      apply (hcode _ _).mp
      apply le_antisymm
      · calc
          code (l.get (interval j)) ≤ code (l.get b) := hmono hright
          _ = code (l.get a) := hecode.symm
      · exact hmono hleft⟩
  have hinj : Function.Injective intoFiber := by
    intro u v huv
    have he' : l.get (interval u) = l.get (interval v) := congrArg Subtype.val huv
    have hv := congrArg Fin.val (hnodup.injective_get he')
    change i.val + u.val = i.val + v.val at hv
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective intoFiber hinj
  have hlarge : d + 1 ≤ labelMultiplicity energy (energy (l.get a)) := by
    simpa only [Fintype.card_fin, Fintype.card_subtype, labelMultiplicity] using hcard
  have hbound : labelMultiplicity energy (energy (l.get a)) ≤ M :=
    labelMultiplicity_le_max energy (l.get a)
  omega

end D5.S3.Quantum.ClockEnergyPairing

open scoped BigOperators ComplexOrder

namespace ClockContrastBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_sq_le_twice_half_card (x : ι → ℝ)
    (hLower : ∀ i, -1 ≤ x i) (hUpper : ∀ i, x i ≤ 1) (hZero : ∑ i, x i = 0) :
    (∑ i, x i ^ 2) ≤ 2 * ((Fintype.card ι / 2 : ℕ) : ℝ) := by
  let P := Finset.univ.filter (fun i => 0 < x i)
  have hMass := Finset.sum_add_sum_compl P x
  rw [hZero] at hMass
  have hPosSq : (∑ i ∈ P, x i ^ 2) ≤ ∑ i ∈ P, x i := by
    apply Finset.sum_le_sum
    intro i hi
    have hx : 0 < x i := (Finset.mem_filter.mp hi).2
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hUpper i) hx.le
  have hNegSq : (∑ i ∈ Pᶜ, x i ^ 2) ≤ -(∑ i ∈ Pᶜ, x i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hx : x i ≤ 0 := by
      apply le_of_not_gt
      intro hPos
      exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPos⟩)
    have hn : -x i ≤ 1 := by linarith only [hLower i]
    simpa only [neg_mul_neg, mul_one, pow_two] using
      mul_le_mul_of_nonneg_left hn (neg_nonneg.mpr hx)
  have hPosMass : (∑ i ∈ P, x i) ≤ (P.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ P, (1 : ℝ) := Finset.sum_le_sum fun i _ => hUpper i
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hNegMass : -(∑ i ∈ Pᶜ, x i) ≤ ((Pᶜ).card : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ i ∈ Pᶜ, (1 : ℝ) := Finset.sum_le_sum fun i _ => by linarith only [hLower i]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hCard := Finset.card_add_card_compl P
  have hSmall : P.card ≤ Fintype.card ι / 2 ∨ (Pᶜ).card ≤ Fintype.card ι / 2 := by
    omega
  rw [← Finset.sum_add_sum_compl P (fun i => x i ^ 2)]
  rcases hSmall with h | h
  · have hc : (P.card : ℝ) ≤ ((Fintype.card ι / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith only [hMass, hPosSq, hNegSq, hPosMass, hc]
  · have hc : ((Pᶜ).card : ℝ) ≤ ((Fintype.card ι / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith only [hMass, hPosSq, hNegSq, hNegMass, hc]

private theorem trace_mul_le_twice_compl {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (hSquareCap : (1 - Q * Q).PosSemidef) (S : Finset ι)
    (hBlock : ∀ i ∈ S, ∀ j ∈ S, Q i j = 0) :
    (Q * Q).trace.re ≤ 2 * ((Sᶜ).card : ℝ) := by
  let w (i j : ι) := Complex.normSq (Q i j)
  have hSymm (i j : ι) : w i j = w j i := by
    change Complex.normSq (Q i j) = Complex.normSq (Q j i)
    rw [← hQ.apply i j, Complex.star_def, Complex.normSq_conj]
  have hColumn (j : ι) : ((Q * Q) j j).re = ∑ i, w i j := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Q j i * Q i j).re = Complex.normSq (Q i j)
    rw [← hQ.apply j i, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hColumnCap (j : ι) : (∑ i, w i j) ≤ 1 := by
    have hn := (Complex.nonneg_iff.mp (hSquareCap.diag_nonneg (i := j))).1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, hColumn] at hn
    exact sub_nonneg.mp hn
  have hSplitColumn (j : ι) (hj : j ∈ S) : (∑ i, w i j) = ∑ i ∈ Sᶜ, w i j := by
    have hz : (∑ i ∈ S, w i j) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [w, hBlock i hi j hj]
    calc
      _ = (∑ i ∈ S, w i j) + ∑ i ∈ Sᶜ, w i j :=
        (Finset.sum_add_sum_compl S (fun i => w i j)).symm
      _ = _ := by rw [hz, zero_add]
  have hInside : (∑ j ∈ S, ∑ i, w i j) ≤ ∑ j ∈ Sᶜ, ∑ i, w i j := by
    calc
      _ = ∑ j ∈ S, ∑ i ∈ Sᶜ, w i j := Finset.sum_congr rfl hSplitColumn
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, w i j := Finset.sum_comm
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, w j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hSymm i j
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun j _ _ => Complex.normSq_nonneg (Q j i))
  have hOutside : (∑ j ∈ Sᶜ, ∑ i, w i j) ≤ ((Sᶜ).card : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hColumnCap j
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, hColumn]
  rw [← Finset.sum_add_sum_compl S (fun j => ∑ i, w i j)]
  linarith only [hInside, hOutside]

/-- In one return sector, let `Q` be the seed minus the identity. The cap on the seed gives
`0 ≤ I ± Q` in the positive semidefinite order. Zero compression on each energy class gives
zero diagonal and supplies `hBlock` for a largest class `S`. The estimate holds for any such
zero block and uses the largest class to obtain the strongest bound. -/
theorem trace_sq_le {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (hPlus : (1 + Q).PosSemidef) (hMinus : (1 - Q).PosSemidef)
    (hZero : ∀ i, Q i i = 0) (S : Finset ι) (hBlock : ∀ i ∈ S, ∀ j ∈ S, Q i j = 0) :
    (Q ^ 2).trace.re ≤ 2 * ((min (Fintype.card ι / 2) (Fintype.card ι - S.card) : ℕ) : ℝ) := by
  let eigenvalues := hQ.eigenvalues
  let U := hQ.eigenvectorUnitary
  let conjugate := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  let D (x : ι → ℝ) := Matrix.diagonal (fun i => (x i : ℂ))
  have hDiagonal : conjugate (D eigenvalues) = Q :=
    hQ.spectral_theorem.symm
  have hPSD (x : ι → ℝ) : (conjugate (D x)).PosSemidef ↔ ∀ i, 0 ≤ x i := by
    dsimp only [conjugate, D]
    rw [Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe (U := U)),
      Matrix.posSemidef_diagonal_iff]
    simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, eq_self_iff_true, and_true]
  have hShiftSub (x : ι → ℝ) : conjugate (D (fun i => 1 - x i)) = 1 - conjugate (D x) := by
    have h : D (fun i => 1 - x i) = 1 - D x := by
      simp only [D, Complex.ofReal_sub, Complex.ofReal_one]
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rw [h, map_sub, map_one]
  have hShiftPlus : conjugate (D (fun i => 1 + eigenvalues i)) = 1 + Q := by
    have h : D (fun i => 1 + eigenvalues i) = 1 + D eigenvalues := by
      simp only [D, Complex.ofReal_add, Complex.ofReal_one]
      rw [← Matrix.diagonal_one, Matrix.diagonal_add]
    rw [h, map_add, map_one, hDiagonal]
  have hLower (i : ι) : -1 ≤ eigenvalues i := by
    have h : (conjugate (D (fun i => 1 + eigenvalues i))).PosSemidef := by
      rw [hShiftPlus]
      exact hPlus
    linarith only [(hPSD _).mp h i]
  have hUpper (i : ι) : eigenvalues i ≤ 1 := by
    have h : (conjugate (D (fun i => 1 - eigenvalues i))).PosSemidef := by
      rw [hShiftSub, hDiagonal]
      exact hMinus
    exact sub_nonneg.mp ((hPSD _).mp h i)
  have hSquare : conjugate (D (fun i => eigenvalues i ^ 2)) = Q * Q := by
    calc
      _ = conjugate (D eigenvalues * D eigenvalues) := by
        simp only [D, Matrix.diagonal_mul_diagonal, pow_two, Complex.ofReal_mul]
      _ = _ := by rw [map_mul, hDiagonal]
  have hSquareCap : (1 - Q * Q).PosSemidef := by
    rw [← hSquare, ← hShiftSub (fun i => eigenvalues i ^ 2)]
    apply (hPSD _).mpr
    intro i
    have hn := mul_nonneg (sub_nonneg.mpr (hUpper i)) (show 0 ≤ 1 + eigenvalues i by
      linarith only [hLower i])
    change 0 ≤ 1 - eigenvalues i ^ 2
    nlinarith only [hn]
  have hTraceSq : (Q * Q).trace.re = ∑ i, eigenvalues i ^ 2 := by
    rw [← hSquare]
    dsimp only [conjugate]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp only [D, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  have hTraceZero : (∑ i, eigenvalues i) = 0 := by
    have htrace : Q.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hZero]
    have h := congrArg Complex.re hQ.trace_eq_sum_eigenvalues
    simpa only [eigenvalues, htrace, Complex.zero_re, Complex.re_sum,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using h.symm
  have hHalf := sum_sq_le_twice_half_card eigenvalues hLower hUpper hTraceZero
  rw [← hTraceSq] at hHalf
  have hCompl := trace_mul_le_twice_compl hQ hSquareCap S hBlock
  rw [Finset.card_compl] at hCompl
  rw [pow_two]
  rcases min_choice (Fintype.card ι / 2) (Fintype.card ι - S.card) with h | h
  · simpa only [h] using hHalf
  · simpa only [h] using hCompl

end ClockContrastBound

open scoped BigOperators ComplexOrder

namespace D5.S3.Quantum.SharpClockSector

open D5.S3.Quantum.ClockEnergyPairing

variable {X E : Type*} [Fintype X] [DecidableEq X]

/-- Feasible contrasts in a fixed sector have zero entries within each energy class. -/
def Admissible (energy : X → E) (Q : Matrix X X ℂ) : Prop :=
  Q.IsHermitian ∧ (1 + Q).PosSemidef ∧ (1 - Q).PosSemidef ∧
    ∀ i j, energy i = energy j → Q i j = 0

/-- The squared contrast is bounded by twice the number of distinct-energy pairs
provided by the optimal pairing. The division by two is in `ℕ`. -/
theorem trace_sq_le {energy : X → E} {Q : Matrix X X ℂ} (hQ : Admissible energy Q) :
    (Q ^ 2).trace.re ≤
      2 * (↑(min (Fintype.card X / 2) (Fintype.card X - maxLabelMultiplicity energy)) : ℝ) := by
  classical
  obtain ⟨hHermitian, hPlus, hMinus, hZero⟩ := hQ
  have hFiber : ∃ S : Finset X, S.card = maxLabelMultiplicity energy ∧
      ∀ i ∈ S, ∀ j ∈ S, energy i = energy j := by
    by_cases h : (Finset.univ : Finset X).Nonempty
    · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset X) h
        (fun y => labelMultiplicity energy (energy y))
      let S : Finset X := Finset.univ.filter (fun i => energy i = energy x)
      refine ⟨S, ?_, ?_⟩
      · change labelMultiplicity energy (energy x) = maxLabelMultiplicity energy
        exact hx.symm
      · intro i hi j hj
        have hi' : energy i = energy x := (Finset.mem_filter.mp hi).2
        have hj' : energy j = energy x := (Finset.mem_filter.mp hj).2
        exact hi'.trans hj'.symm
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨∅, by simp [maxLabelMultiplicity, hEmpty], by simp⟩
  obtain ⟨S, hCard, hSame⟩ := hFiber
  have hBound := _root_.ClockContrastBound.trace_sq_le hHermitian hPlus hMinus
    (fun i => hZero i i rfl) S (fun i hi j hj => hZero i j (hSame i hi j hj))
  simpa only [hCard] using hBound

/-- Swapping the optimally paired endpoints and vanishing on the remaining indices
attains the upper bound, including in an empty sector. -/
theorem exists_admissible_trace_sq_eq (energy : X → E) :
    ∃ Q : Matrix X X ℂ, Admissible energy Q ∧
      (Q ^ 2).trace.re =
        2 * (↑(min (Fintype.card X / 2) (Fintype.card X - maxLabelMultiplicity energy)) : ℝ) := by
  classical
  let k := min (Fintype.card X / 2) (Fintype.card X - maxLabelMultiplicity energy)
  obtain ⟨p, hp⟩ : ∃ p : Fin k × Bool ↪ X,
      ∀ i, energy (p (i, false)) ≠ energy (p (i, true)) :=
    exists_distinctEnergyPairing energy
  let flip : Equiv.Perm (Fin k × Bool) := (Equiv.refl (Fin k)).prodCongr Equiv.boolNot
  let σ : Equiv.Perm X := flip.viaEmbedding p
  let S : Finset X := (Finset.univ : Finset (Fin k × Bool)).map p
  have hMem (i : X) : i ∈ S ↔ i ∈ Set.range p := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  have hSwap (a : Fin k × Bool) : σ (p a) = p (flip a) :=
    Equiv.Perm.viaEmbedding_apply flip p a
  have hFlip (a : Fin k × Bool) : flip (flip a) = a := by
    rcases a with ⟨i, b⟩
    cases b <;> rfl
  have hInvolution (i : X) : σ (σ i) = i := by
    by_cases hi : i ∈ S
    · obtain ⟨a, rfl⟩ := (hMem i).mp hi
      rw [hSwap, hSwap, hFlip]
    · have hFix : σ i = i :=
        Equiv.Perm.viaEmbedding_apply_of_notMem flip p i (fun hr => hi ((hMem i).mpr hr))
      exact (congrArg σ hFix).trans hFix
  have hClosed (i : X) (hi : i ∈ S) : σ i ∈ S := by
    obtain ⟨a, rfl⟩ := (hMem i).mp hi
    exact (hMem _).mpr ⟨flip a, (hSwap a).symm⟩
  have hDifferent (i : X) (hi : i ∈ S) : energy i ≠ energy (σ i) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (hMem i).mp hi
    rw [hSwap]
    cases b
    · exact hp a
    · exact (hp a).symm

  let Q : Matrix X X ℂ := Matrix.of fun i j =>
    if i ∈ S ∧ σ i = j then 1 else 0
  have hEntry (i j : X) : Q i j = (if i ∈ S ∧ σ i = j then 1 else 0) := rfl
  have hHermitian : Q.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have hSymm : (j ∈ S ∧ σ j = i) ↔ (i ∈ S ∧ σ i = j) := by
      constructor
      · rintro ⟨hj, hji⟩
        refine ⟨?_, (congrArg σ hji).symm.trans (hInvolution j)⟩
        simpa only [hji] using hClosed j hj
      · rintro ⟨hi, hij⟩
        refine ⟨?_, (congrArg σ hij).symm.trans (hInvolution i)⟩
        simpa only [hij] using hClosed i hi
    by_cases hij : i ∈ S ∧ σ i = j
    · simp only [hEntry, if_pos (hSymm.mpr hij), if_pos hij, star_one]
    · have hji : ¬ (j ∈ S ∧ σ j = i) := fun h => hij (hSymm.mp h)
      simp only [hEntry, if_neg hji, if_neg hij, star_zero]
  have hZero (i j : X) (hij : energy i = energy j) : Q i j = 0 := by
    rw [hEntry]
    apply if_neg
    rintro ⟨hi, rfl⟩
    exact hDifferent i hi hij

  let d (i : X) : ℂ := if i ∈ S then 1 else 0
  let D : Matrix X X ℂ := Matrix.diagonal d
  have hSquare : Q * Q = D := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    calc
      (∑ a : X, Q i a * Q a j) = Q i (σ i) * Q (σ i) j := by
        apply Finset.sum_eq_single (σ i)
        · intro a _ ha
          simp [hEntry, ha.symm]
        · simp
      _ = D i j := by
        by_cases hi : i ∈ S
        · simp [hEntry, hi, hClosed i hi, hInvolution, D, d, Matrix.diagonal_apply]
        · simp [hEntry, hi, D, d, Matrix.diagonal_apply]
  have hComplement : (1 - D).PosSemidef := by
    change (Matrix.diagonal (fun _ : X => (1 : ℂ)) - Matrix.diagonal d).PosSemidef
    rw [Matrix.diagonal_sub]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ (1 : ℂ) - d i
    by_cases hi : i ∈ S <;> simp [d, hi, zero_le_one]
  -- Each shifted matrix is half the sum of its Hermitian square and the
  -- complementary diagonal projection.
  have hShiftPSD (A : Matrix X X ℂ) (hA : A.IsHermitian)
      (hDouble : A * A + (1 - D) = A + A) : A.PosSemidef := by
    have hSquares := Matrix.posSemidef_conjTranspose_mul_self A
    rw [hA.eq] at hSquares
    have hHalf := (hSquares.add hComplement).smul (α := ℝ)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [hDouble, ← two_smul ℝ A, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul] at hHalf
    exact hHalf
  have hPlus : (1 + Q).PosSemidef := by
    apply hShiftPSD _ (Matrix.isHermitian_one.add hHermitian)
    simp only [mul_add, add_mul, one_mul, mul_one, hSquare]
    abel
  have hMinus : (1 - Q).PosSemidef := by
    apply hShiftPSD _ (Matrix.isHermitian_one.sub hHermitian)
    simp only [mul_sub, sub_mul, one_mul, mul_one, hSquare]
    abel

  refine ⟨Q, ⟨hHermitian, hPlus, hMinus, hZero⟩, ?_⟩
  change (Q ^ 2).trace.re = 2 * (k : ℝ)
  have hCount : S.card = k * 2 := by
    simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  calc
    (Q ^ 2).trace.re = (S.card : ℝ) := by
      rw [pow_two, hSquare]
      simp only [D, Matrix.trace_diagonal, Complex.re_sum]
      calc
        (∑ i : X, (d i).re) = ∑ i : X, (if i ∈ S then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ S <;> simp [d, hi]
        _ = (S.card : ℝ) := by
          simp only [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = 2 * (k : ℝ) := by
      rw [hCount, Nat.cast_mul]
      simpa only [Nat.cast_ofNat] using mul_comm (k : ℝ) (2 : ℝ)

end D5.S3.Quantum.SharpClockSector

/-!
# Fourier reduction for a covariant effect at a prescribed period

The energies are angular energies (physical energies divided by ℏ). In an
energy eigenbasis the conjugation orbit has one exponential per matrix entry.
Its normalization uses real time and the measure `dt / T` on `[0, T]`.
-/

open MeasureTheory
open scoped Interval

namespace D5.S3.Quantum.ClockPeriodReduction

variable {ι : Type*}

/-- The eigenphase of the propagator at time `T`. -/
noncomputable def returnPhase (e : ι → ℝ) (T : ℝ) (i : ι) : ℂ :=
  Complex.exp ((-Complex.I) * (e i : ℂ) * (T : ℂ))

/-- The conjugation orbit `U(t) A U(t)†` in the energy eigenbasis. -/
noncomputable def effectOrbit (e : ι → ℝ) (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    Complex.exp ((-Complex.I) * ((e i : ℂ) - (e j : ℂ)) * (t : ℂ)) * A i j

private theorem gap_exp_eq_one_iff (e : ι → ℝ) (T : ℝ) (i j : ι) :
    Complex.exp ((-Complex.I) * ((e i : ℂ) - (e j : ℂ)) * (T : ℂ)) = 1 ↔
      returnPhase e T i = returnPhase e T j := by
  unfold returnPhase
  rw [show (-Complex.I) * ((e i : ℂ) - (e j : ℂ)) * (T : ℂ) =
      (-Complex.I) * (e i : ℂ) * (T : ℂ) - (-Complex.I) * (e j : ℂ) * (T : ℂ) by ring,
    Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]

/-- A prescribed positive period and normalized entrywise average are equivalent
 to vanishing across distinct return phases and identity compression to every
 exact-energy eigenspace. The result applies to arbitrary seeds, in particular
 seeds satisfying positivity and a spectral cap. -/
theorem periodic_normalized_iff [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (A : Matrix ι ι ℂ) (T : ℝ) (hT : 0 < T) :
    (Function.Periodic (effectOrbit e A) T ∧
      ∀ i j, (∫ t in (0 : ℝ)..T, effectOrbit e A t i j) / (T : ℂ) =
        (1 : Matrix ι ι ℂ) i j) ↔
    (∀ i j, returnPhase e T i ≠ returnPhase e T j → A i j = 0) ∧
      (∀ i j, e i = e j → A i j = (1 : Matrix ι ι ℂ) i j) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  have hAvg_of_eq (i j : ι) (h : e i = e j) :
      (∫ t in (0 : ℝ)..T, effectOrbit e A t i j) / (T : ℂ) = A i j := by
    simp only [effectOrbit, Matrix.of_apply, h, sub_self, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_div_cancel_left₀ _ hTc]
  constructor
  · rintro ⟨hPeriodic, hNormalize⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hEntry := congrArg (fun M : Matrix ι ι ℂ => M i j) (hPeriodic 0)
      have hEntry' :
          Complex.exp ((-Complex.I) * ((e i : ℂ) - (e j : ℂ)) * (T : ℂ)) * A i j =
            A i j := by
        simpa only [effectOrbit, Matrix.of_apply, zero_add, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, one_mul] using hEntry
      by_contra hA
      apply hij
      apply (gap_exp_eq_one_iff e T i j).mp
      exact mul_right_cancel₀ hA (hEntry'.trans (one_mul (A i j)).symm)
    · intro i j hij
      exact (hAvg_of_eq i j hij).symm.trans (hNormalize i j)
  · rintro ⟨hZero, hBlock⟩
    refine ⟨?_, ?_⟩
    · intro t
      apply Matrix.ext
      intro i j
      by_cases hPhase : returnPhase e T i = returnPhase e T j
      · have hExp := (gap_exp_eq_one_iff e T i j).mpr hPhase
        simp only [effectOrbit, Matrix.of_apply, Complex.ofReal_add, mul_add,
          Complex.exp_add, hExp, mul_one]
      · simp only [effectOrbit, Matrix.of_apply, hZero i j hPhase, mul_zero]
    · intro i j
      by_cases hEnergy : e i = e j
      · exact (hAvg_of_eq i j hEnergy).trans (hBlock i j hEnergy)
      · have hij : i ≠ j := fun h => hEnergy (congrArg e h)
        rw [Matrix.one_apply_ne hij]
        by_cases hPhase : returnPhase e T i = returnPhase e T j
        · have hFrequency : (-Complex.I) * ((e i : ℂ) - (e j : ℂ)) ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
              (sub_ne_zero.mpr (fun h => hEnergy (Complex.ofReal_injective h)))
          have hExp := (gap_exp_eq_one_iff e T i j).mpr hPhase
          simp only [effectOrbit, Matrix.of_apply, intervalIntegral.integral_mul_const,
            integral_exp_mul_complex hFrequency, hExp, Complex.ofReal_zero,
            mul_zero, Complex.exp_zero, sub_self, zero_div, zero_mul]
        · simp only [effectOrbit, Matrix.of_apply, hZero i j hPhase, mul_zero,
            intervalIntegral.integral_zero, zero_div]

end D5.S3.Quantum.ClockPeriodReduction

open scoped BigOperators Classical ComplexOrder Interval

namespace D5.S3.Quantum.ClockGlobalContrast

open ClockPeriodReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The distinct return phases at time `T`. -/
abbrev ReturnPhases (e : ι → ℝ) (T : ℝ) := ↥(Set.range (returnPhase e T))

/-- The energy basis indices with return phase `z`. -/
abbrev PhaseFiber (e : ι → ℝ) (T : ℝ) (z : ReturnPhases e T) :=
  {i : ι // returnPhase e T i = z.val}

/-- The sum of the sharp squared contrasts in the return-phase fibers.
Both the division and the subtraction inside the minimum are in `ℕ`. -/
noncomputable def optimalContrast (e : ι → ℝ) (T : ℝ) : ℝ :=
  ∑ z : ReturnPhases e T,
    2 * (↑(min (Fintype.card (PhaseFiber e T z) / 2)
      (Fintype.card (PhaseFiber e T z) -
        ClockEnergyPairing.maxLabelMultiplicity (fun i : PhaseFiber e T z => e i.val))) : ℝ)

/-- Feasibility for the seed `I + Q` with normalized measure `dt / T`. -/
def Admissible (e : ι → ℝ) (T : ℝ) (Q : Matrix ι ι ℂ) : Prop :=
  Q.IsHermitian ∧ (1 + Q).PosSemidef ∧ (1 - Q).PosSemidef ∧
    (Function.Periodic (effectOrbit e (1 + Q)) T ∧
      ∀ i j, (∫ t in (0 : ℝ)..T, effectOrbit e (1 + Q) t i j) / (T : ℂ) =
        (1 : Matrix ι ι ℂ) i j)

private theorem admissible_iff (e : ι → ℝ) (T : ℝ) (hT : 0 < T) (Q : Matrix ι ι ℂ) :
    Admissible e T Q ↔
      Q.IsHermitian ∧ (1 + Q).PosSemidef ∧ (1 - Q).PosSemidef ∧
        (∀ i j, returnPhase e T i ≠ returnPhase e T j → Q i j = 0) ∧
        (∀ i j, e i = e j → Q i j = 0) := by
  have offPhase (i j : ι) (h : returnPhase e T i ≠ returnPhase e T j) :
      (1 : Matrix ι ι ℂ) i j = 0 :=
    Matrix.one_apply_ne (fun hij => h (congrArg (returnPhase e T) hij))
  unfold Admissible
  rw [periodic_normalized_iff e (1 + Q) T hT]
  simp only [Matrix.add_apply, add_eq_left]
  constructor
  · rintro ⟨hHermitian, hPlus, hMinus, hPhase, hEnergy⟩
    exact ⟨hHermitian, hPlus, hMinus,
      fun i j h => by simpa only [offPhase i j h, zero_add] using hPhase i j h, hEnergy⟩
  · rintro ⟨hHermitian, hPlus, hMinus, hPhase, hEnergy⟩
    exact ⟨hHermitian, hPlus, hMinus,
      fun i j h => by rw [offPhase i j h, zero_add, hPhase i j h], hEnergy⟩

private noncomputable def phaseIndex (e : ι → ℝ) (T : ℝ) :
    ι ≃ Σ z : ReturnPhases e T, PhaseFiber e T z where
  toFun i := ⟨⟨returnPhase e T i, ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨z, _⟩, ⟨i, hi⟩⟩
    cases hi
    rfl

private noncomputable def assemble (e : ι → ℝ) (T : ℝ)
    (B : ∀ z : ReturnPhases e T, Matrix (PhaseFiber e T z) (PhaseFiber e T z) ℂ) :
    Matrix ι ι ℂ :=
  (Matrix.blockDiagonal' B).submatrix (phaseIndex e T) (phaseIndex e T)

omit [Fintype ι] [DecidableEq ι] in
private theorem assemble_apply {e : ι → ℝ} {T : ℝ}
    (B : ∀ z : ReturnPhases e T, Matrix (PhaseFiber e T z) (PhaseFiber e T z) ℂ)
    (z : ReturnPhases e T) (i j : PhaseFiber e T z) :
    assemble e T B i.val j.val = B z i j := by
  change Matrix.blockDiagonal' B (phaseIndex e T i.val) (phaseIndex e T j.val) = B z i j
  rw [show phaseIndex e T i.val = ⟨z, i⟩ from (phaseIndex e T).apply_symm_apply ⟨z, i⟩,
    show phaseIndex e T j.val = ⟨z, j⟩ from (phaseIndex e T).apply_symm_apply ⟨z, j⟩]
  exact Matrix.blockDiagonal'_apply_eq B z i j

omit [Fintype ι] [DecidableEq ι] in
private theorem assemble_offPhase {e : ι → ℝ} {T : ℝ}
    (B : ∀ z : ReturnPhases e T, Matrix (PhaseFiber e T z) (PhaseFiber e T z) ℂ)
    (i j : ι) (h : returnPhase e T i ≠ returnPhase e T j) :
    assemble e T B i j = 0 :=
  Matrix.blockDiagonal'_apply_ne B _ _ (fun hij => h (congrArg Subtype.val hij))

private theorem trace_sq_assemble {e : ι → ℝ} {T : ℝ}
    (B : ∀ z : ReturnPhases e T, Matrix (PhaseFiber e T z) (PhaseFiber e T z) ℂ) :
    ((assemble e T B) ^ 2).trace.re = ∑ z : ReturnPhases e T, ((B z) ^ 2).trace.re := by
  simp only [assemble, pow_two, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
  rw [show ∀ M : Matrix (Σ z : ReturnPhases e T, PhaseFiber e T z)
      (Σ z : ReturnPhases e T, PhaseFiber e T z) ℂ,
      (M.submatrix (phaseIndex e T) (phaseIndex e T)).trace = M.trace from
    fun M => (phaseIndex e T).sum_comp (fun i => M i i)]
  rw [Matrix.trace_blockDiagonal', Complex.re_sum]

/-- Any feasible contrast has squared trace at most the sum of the sector optima. -/
theorem trace_sq_le {e : ι → ℝ} {T : ℝ} (hT : 0 < T) {Q : Matrix ι ι ℂ}
    (hQ : Admissible e T Q) : (Q ^ 2).trace.re ≤ optimalContrast e T := by
  obtain ⟨hHermitian, hPlus, hMinus, hPhase, hEnergy⟩ := (admissible_iff e T hT Q).mp hQ
  let blocks (z : ReturnPhases e T) : Matrix (PhaseFiber e T z) (PhaseFiber e T z) ℂ :=
    Q.submatrix Subtype.val Subtype.val
  have hBlocks (z : ReturnPhases e T) :
      SharpClockSector.Admissible (fun i : PhaseFiber e T z => e i.val) (blocks z) := by
    let f : PhaseFiber e T z → ι := Subtype.val
    have hOne : (1 : Matrix ι ι ℂ).submatrix f f = 1 :=
      Matrix.submatrix_one _ Subtype.val_injective
    refine ⟨hHermitian.submatrix f, ?_, ?_, fun i j => hEnergy i.val j.val⟩
    · have h := hPlus.submatrix f
      change ((1 : Matrix ι ι ℂ).submatrix f f + blocks z).PosSemidef at h
      rwa [hOne] at h
    · have h := hMinus.submatrix f
      change ((1 : Matrix ι ι ℂ).submatrix f f - blocks z).PosSemidef at h
      rwa [hOne] at h
  have hAssemble : assemble e T blocks = Q := by
    ext i j
    by_cases h : returnPhase e T i = returnPhase e T j
    · exact assemble_apply blocks ⟨returnPhase e T i, ⟨i, rfl⟩⟩ ⟨i, rfl⟩ ⟨j, h.symm⟩
    · exact (assemble_offPhase blocks i j h).trans (hPhase i j h).symm
  rw [← hAssemble, trace_sq_assemble, optimalContrast]
  exact Finset.sum_le_sum fun z _ => SharpClockSector.trace_sq_le (hBlocks z)

set_option maxHeartbeats 600000 in
/-- The direct sum of the optimal sector contrasts attains the global upper bound. -/
theorem exists_admissible_trace_sq_eq (e : ι → ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ Q : Matrix ι ι ℂ, Admissible e T Q ∧ (Q ^ 2).trace.re = optimalContrast e T := by
  choose B hB using fun z : ReturnPhases e T =>
    SharpClockSector.exists_admissible_trace_sq_eq (fun i : PhaseFiber e T z => e i.val)
  have hSector (z : ReturnPhases e T) := (hB z).1
  let s := phaseIndex e T
  have hOne := Matrix.submatrix_one_equiv (α := ℂ) s
  refine ⟨assemble e T B, (admissible_iff e T hT _).mpr ?_, ?_⟩
  · refine ⟨(Matrix.isHermitian_blockDiagonal'_iff.mpr (fun z => (hSector z).1)).submatrix _,
      ?_, ?_, assemble_offPhase B, ?_⟩
    · have hPSD := Measurement.FiniteDetectionDarkSpace.positiveBlockDiagonal
        (fun z => 1 + B z) (fun z => (hSector z).2.1)
      have h := hPSD.submatrix s
      change ((Matrix.blockDiagonal' (1 + B)).submatrix s s).PosSemidef at h
      rw [Matrix.blockDiagonal'_add, Matrix.blockDiagonal'_one] at h
      change ((1 : Matrix _ _ ℂ).submatrix s s + assemble e T B).PosSemidef at h
      rwa [hOne] at h
    · have hPSD := Measurement.FiniteDetectionDarkSpace.positiveBlockDiagonal
        (fun z => 1 - B z) (fun z => (hSector z).2.2.1)
      have h := hPSD.submatrix s
      change ((Matrix.blockDiagonal' (1 - B)).submatrix s s).PosSemidef at h
      rw [Matrix.blockDiagonal'_sub, Matrix.blockDiagonal'_one] at h
      change ((1 : Matrix _ _ ℂ).submatrix s s - assemble e T B).PosSemidef at h
      rwa [hOne] at h
    · intro i j hij
      have h : returnPhase e T i = returnPhase e T j := by simp only [returnPhase, hij]
      let z : ReturnPhases e T := ⟨returnPhase e T i, ⟨i, rfl⟩⟩
      exact (assemble_apply B z ⟨i, rfl⟩ ⟨j, h.symm⟩).trans
        ((hSector z).2.2.2 ⟨i, rfl⟩ ⟨j, h.symm⟩ hij)
  · rw [trace_sq_assemble, optimalContrast]
    exact Finset.sum_congr rfl fun z _ => (hB z).2

/-- The squared trace has the stated maximum over all feasible matrices. -/
theorem isGreatest_trace_sq (e : ι → ℝ) (T : ℝ) (hT : 0 < T) :
    IsGreatest {x : ℝ | ∃ Q : Matrix ι ι ℂ, Admissible e T Q ∧ (Q ^ 2).trace.re = x}
      (optimalContrast e T) := by
  refine ⟨exists_admissible_trace_sq_eq e T hT, ?_⟩
  rintro x ⟨Q, hQ, rfl⟩
  exact trace_sq_le hT hQ

end D5.S3.Quantum.ClockGlobalContrast
