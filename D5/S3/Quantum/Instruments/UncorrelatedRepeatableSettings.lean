/- GID: D5/S3/Quantum/Instruments/UncorrelatedRepeatableSettings
   generality: G
   mirror-B: D5/B/S3/Quantum/Instruments/UncorrelatedRepeatableSettings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairwise uncorrelated repeatable settings are linearly independent and at most d^2 minus the dimension of the span of the state sums; a nonempty family of d^2 - 1 settings forces an even dimension and consists of Hermitian unitaries. -/
import D5.S3.Quantum.Entanglement.AbsolutePPT.ContractionAttainment
import D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairwise uncorrelated repeatable settings

A setting `i` has a two-valued observable `A i` with `-1 ≤ A i ≤ 1` and two states `σp i`, `σm i`
after the outcomes `+` and `-`. Repeating a setting reproduces its outcome with certainty, and a
different setting reads zero on both states.

The states make the observables linearly independent, and every sum `σp i + σm i` is orthogonal to
all observables for the trace pairing. When only one dimension is left for the sums, they all equal
one matrix `T` of trace two. The observables commute with `T`, so `T` is scalar: otherwise they
would lie in a hyperplane of the proper commutant of `T`. For scalar `T` the operator
`(1 + A i) / 2` is a projection of trace `d / 2`, so `d` is even, and the two states are
`(1 ± A i) / d`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings

open D5.S3.Quantum.Measurements.FiniteMemoryHistoryCapacity (zero_trace_mul_eq_zero)
open D5.S3.Quantum.Entanglement.AbsolutePPT.ContractionAttainment (idempotent_trace_rank)

/-- Subspaces that are orthogonal for the trace pairing have complementary dimensions at most. -/
private theorem finrank_add_le_of_trace_orthogonal {d : ℕ}
    (U W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ X ∈ U, ∀ Y ∈ W, (X * Y).trace = 0) :
    Module.finrank ℂ U + Module.finrank ℂ W ≤ d ^ 2 := by
  let f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    (LinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)).compr₂ (Matrix.traceLinearMap (Fin d) ℂ ℂ)
  have hf : Function.Injective f := by
    intro X Y hXY
    exact Matrix.ext_iff_trace_mul_right.mpr fun Z => LinearMap.congr_fun hXY Z
  have hU : U.map f ≤ W.dualAnnihilator := by
    rintro _ ⟨X, hX, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun Y hY => h X hX Y hY
  have h1 := Submodule.finrank_mono hU
  rw [(Submodule.equivMapOfInjective f hf U).symm.finrank_eq] at h1
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h3 : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d ^ 2 := by
    simp [Module.finrank_matrix, sq]
  omega

/-- A nonscalar Hermitian matrix leaves at most `d ^ 2 - 2` dimensions for the matrices that
commute with it and are trace-orthogonal to it. -/
private theorem finrank_add_two_le_of_commute {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : T.IsHermitian) (hs : ∀ c : ℂ, T ≠ c • 1)
    (W : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hc : ∀ X ∈ W, T * X = X * T) (h0 : ∀ X ∈ W, (T * X).trace = 0) :
    Module.finrank ℂ W + 2 ≤ d ^ 2 := by
  let C : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    LinearMap.ker (LinearMap.mulLeft ℂ T - LinearMap.mulRight ℂ T)
  have hC (X : Matrix (Fin d) (Fin d) ℂ) : X ∈ C ↔ T * X = X * T := by
    simp [C, sub_eq_zero]
  have hWC : W < C := by
    refine lt_of_le_of_ne (fun X hX => (hC X).mpr (hc X hX)) fun hEq => ?_
    have hTW : T ∈ W := hEq ▸ (hC T).mpr rfl
    have hTT : (Tᴴ * T).trace = 0 := by rw [hT.eq]; exact h0 T hTW
    have hz : T = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hTT
    exact hs 0 (by rw [hz, zero_smul])
  have hCtop : C < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun hEq => ?_
    have hr : T ∈ Set.range (Matrix.scalar (Fin d)) :=
      Matrix.mem_range_scalar_of_commute_single fun i j _ =>
        ((hC _).mp (hEq ▸ Submodule.mem_top)).symm
    obtain ⟨c, hcT⟩ := hr
    exact hs c (by rw [← hcT, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal])
  have h1 := Submodule.finrank_lt_finrank_of_lt hWC
  have h2 := Submodule.finrank_lt hCtop.ne
  have h3 : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d ^ 2 := by
    simp [Module.finrank_matrix, sq]
  omega

/-- **Pairwise uncorrelated repeatable settings.** The observables `A i` are linearly independent,
and their number is at most `d ^ 2` minus the dimension of the span of the sums `σp i + σm i`.
A nonempty family of `d ^ 2 - 1` settings forces `d` to be even, the states to be `(1 ± A i) / d`
and every `A i` to have square one. A nonempty family in odd dimension has at most `d ^ 2 - 2`
settings. -/
theorem uncorrelated_settings_card {d n : ℕ} (A σp σm : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (1 - A i).PosSemidef ∧ (1 + A i).PosSemidef)
    (hp : ∀ i, (σp i).PosSemidef ∧ (σp i).trace = 1)
    (hm : ∀ i, (σm i).PosSemidef ∧ (σm i).trace = 1)
    (hpA : ∀ i j, (σp i * A j).trace = if i = j then 1 else 0)
    (hmA : ∀ i j, (σm i * A j).trace = if i = j then -1 else 0) :
    LinearIndependent ℂ A ∧
    n + Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => σp i + σm i)) ≤ d ^ 2 ∧
    (0 < n → n + 1 = d ^ 2 → Even d ∧ ∀ i,
      σp i = (1 / d : ℂ) • (1 + A i) ∧ σm i = (1 / d : ℂ) • (1 - A i) ∧ A i * A i = 1) ∧
    (0 < n → Odd d → n + 2 ≤ d ^ 2) := by
  have hind : LinearIndependent ℂ A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun X => (σp i * X).trace) hg
    simpa [Finset.mul_sum, Matrix.trace_sum, hpA] using h
  have hTA (i j : Fin n) : ((σp i + σm i) * A j).trace = 0 := by
    rw [add_mul, Matrix.trace_add, hpA, hmA]
    split_ifs <;> simp
  have htr (i : Fin n) : (σp i + σm i).trace = 2 := by
    rw [Matrix.trace_add, (hp i).2, (hm i).2]; norm_num
  have hrank : Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = n := by
    simpa using finrank_span_eq_card hind
  have hspan (T : Matrix (Fin d) (Fin d) ℂ) (hT : ∀ j, (T * A j).trace = 0) :
      ∀ X ∈ Submodule.span ℂ (Set.range A), (T * X).trace = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X hX => obtain ⟨j, rfl⟩ := hX; exact hT j
    | zero => simp
    | add X Y _ _ h1 h2 => rw [mul_add, Matrix.trace_add, h1, h2, add_zero]
    | smul c X _ h => rw [mul_smul_comm, Matrix.trace_smul, h, smul_zero]
  have hbound : n + Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => σp i + σm i))
      ≤ d ^ 2 := by
    have h := finrank_add_le_of_trace_orthogonal
      (Submodule.span ℂ (Set.range fun i => σp i + σm i)) (Submodule.span ℂ (Set.range A)) (by
        intro X hX Y hY
        induction hX using Submodule.span_induction with
        | mem X hX => obtain ⟨i, rfl⟩ := hX; exact hspan _ (hTA i) Y hY
        | zero => simp
        | add X Z _ _ h1 h2 => rw [add_mul, Matrix.trace_add, h1, h2, add_zero]
        | smul c X _ h => rw [smul_mul_assoc, Matrix.trace_smul, h, smul_zero])
    omega
  have hfix (i : Fin n) : σp i * A i = σp i := by
    have h := zero_trace_mul_eq_zero (σp i) (1 - A i) (hp i).1 (hA i).1 (by
      rw [mul_sub, mul_one, Matrix.trace_sub, (hp i).2, hpA, ite_eq_left rfl, sub_self])
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hneg (i : Fin n) : σm i * A i = -σm i := by
    have h := zero_trace_mul_eq_zero (σm i) (1 + A i) (hm i).1 (hA i).2 (by
      rw [mul_add, mul_one, Matrix.trace_add, (hm i).2, hmA, ite_eq_left rfl, add_neg_cancel])
    rw [mul_add, mul_one] at h
    exact (neg_eq_of_add_eq_zero_right h).symm
  have hherm (i : Fin n) : (A i).IsHermitian := by
    simpa using (hA i).2.isHermitian.sub Matrix.isHermitian_one
  have hTH (i : Fin n) : (σp i + σm i).IsHermitian :=
    (hp i).1.isHermitian.add (hm i).1.isHermitian
  have hTAi (i : Fin n) : (σp i + σm i) * A i = σp i - σm i := by
    rw [add_mul, hfix, hneg, sub_eq_add_neg]
  have hcomm (i : Fin n) : (σp i + σm i) * A i = A i * (σp i + σm i) := by
    have h := congrArg Matrix.conjTranspose (hTAi i)
    rw [Matrix.conjTranspose_mul, (hherm i).eq, (hTH i).eq, Matrix.conjTranspose_sub,
      (hp i).1.isHermitian.eq, (hm i).1.isHermitian.eq] at h
    rw [hTAi, h]
  have hextreme (hn : 0 < n) (hcard : n + 1 = d ^ 2) :
      Even d ∧ ∀ i,
      σp i = (1 / d : ℂ) • (1 + A i) ∧ σm i = (1 / d : ℂ) • (1 - A i) ∧ A i * A i = 1 := by
    let i₀ : Fin n := ⟨0, hn⟩
    set T := σp i₀ + σm i₀ with hT
    have hall (i : Fin n) : σp i + σm i = T := by
      have hle : Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => σp i + σm i)) ≤ 1 := by
        omega
      obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hle
      obtain ⟨a, ha⟩ := hv ⟨σp i + σm i, Submodule.subset_span ⟨i, rfl⟩⟩
      obtain ⟨b, hb⟩ := hv ⟨T, Submodule.subset_span ⟨i₀, rfl⟩⟩
      have ha' : a • (v : Matrix (Fin d) (Fin d) ℂ) = σp i + σm i := congrArg Subtype.val ha
      have hb' : b • (v : Matrix (Fin d) (Fin d) ℂ) = T := congrArg Subtype.val hb
      have h1 := htr i
      have h2 := htr i₀
      rw [← ha', Matrix.trace_smul, smul_eq_mul] at h1
      rw [← hT, ← hb', Matrix.trace_smul, smul_eq_mul] at h2
      have hvt : (v : Matrix (Fin d) (Fin d) ℂ).trace ≠ 0 := by
        intro h; rw [h, mul_zero] at h1; norm_num at h1
      rw [← ha', ← hb', mul_right_cancel₀ hvt (h1.trans h2.symm)]
    have hscalar : ∃ c : ℂ, T = c • 1 := by
      by_contra hs
      push Not at hs
      have h := finrank_add_two_le_of_commute T (hTH i₀) hs
        (Submodule.span ℂ (Set.range A)) (by
          intro X hX
          induction hX using Submodule.span_induction with
          | mem X hX => obtain ⟨j, rfl⟩ := hX; rw [← hall j]; exact hcomm j
          | zero => simp
          | add X Y _ _ h1 h2 => rw [mul_add T, add_mul X, h1, h2]
          | smul c X _ h => rw [mul_smul_comm, smul_mul_assoc, h]) (hspan T (hTA i₀))
      omega
    obtain ⟨c, hc⟩ := hscalar
    have hcd : c * d = 2 := by
      have h := htr i₀
      rw [← hT, hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h
      exact h
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hcd
    have hd0 : (d : ℂ) ≠ 0 := by intro h; rw [h, mul_zero] at hcd; norm_num at hcd
    let P : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (1 + A i₀)
    have hcP : c • P = σp i₀ := by
      have h : T * P = σp i₀ := by
        simp only [P, mul_smul_comm, mul_add, mul_one]
        rw [hTAi i₀, ← hT.symm]
        module
      rw [← h, hc, smul_mul_assoc, one_mul]
    have hidem : P * P = P := by
      have h : σp i₀ * P = σp i₀ := by
        simp only [P, mul_smul_comm, mul_add, mul_one, hfix]
        module
      have h2 : c • (P * P) = c • P := by
        rw [← smul_mul_assoc, hcP, h]
      exact smul_right_injective _ hc0 h2
    have hPtr : c * (P.rank : ℂ) = 1 := by
      rw [← idempotent_trace_rank P hidem, ← smul_eq_mul, ← Matrix.trace_smul, hcP, (hp i₀).2]
    refine ⟨⟨P.rank, ?_⟩, fun i => ?_⟩
    · have h : (d : ℂ) = ((P.rank + P.rank : ℕ) : ℂ) := by
        apply mul_left_cancel₀ hc0
        push_cast
        rw [mul_add, hPtr, hcd]; norm_num
      exact_mod_cast h
    · have hc2 : c = 2 / d := eq_div_of_mul_eq hd0 hcd
      have hs : σp i + σm i = c • 1 := by rw [hall i, hc]
      have hdif : c • A i = σp i - σm i := by rw [← hTAi i, hs, smul_mul_assoc, one_mul]
      have hp' : σp i = (1 / d : ℂ) • (1 + A i) := by
        have h : (2 : ℂ) • σp i = c • (1 + A i) := by
          rw [smul_add, ← hs, hdif]; module
        have h' := congrArg (fun X => (1 / 2 : ℂ) • X) h
        simp only [smul_smul] at h'
        rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, hc2] at h'
        rw [h']; congr 1; ring
      have hm' : σm i = (1 / d : ℂ) • (1 - A i) := by
        have h : σm i = c • 1 - σp i := by rw [← hs]; abel
        rw [h, hp', hc2]; module
      refine ⟨hp', hm', ?_⟩
      have h := hfix i
      rw [hp', smul_mul_assoc, add_mul, one_mul] at h
      have h2 := smul_right_injective _ (one_div_ne_zero hd0) h
      rw [add_comm (1 : Matrix (Fin d) (Fin d) ℂ)] at h2
      exact add_left_cancel h2
  refine ⟨hind, hbound, hextreme, fun hn hodd => ?_⟩
  have hpos : 0 < Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => σp i + σm i)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨_, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩⟩, fun h => ?_⟩
    have h0 : σp ⟨0, hn⟩ + σm ⟨0, hn⟩ = 0 := congrArg Subtype.val h
    have h2 := htr ⟨0, hn⟩
    rw [h0, Matrix.trace_zero] at h2
    norm_num at h2
  by_contra hlt
  exact Nat.not_even_iff_odd.mpr hodd (hextreme hn (by omega)).1

end D5.S3.Quantum.Instruments.UncorrelatedRepeatableSettings
