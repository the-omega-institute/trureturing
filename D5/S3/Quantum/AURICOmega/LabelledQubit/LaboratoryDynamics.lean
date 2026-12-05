/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryDynamics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The labelled fixed-basis matrix orbit is conjugate at each time to the co-moving orbit and has critical trace-purity limits. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeMatrixLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.LaboratoryFrame

namespace D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory
noncomputable section
open Filter Topology MeasureTheory Finset
open NativeFrameLaw (beatPerm productPerm)
open UniformGateLaw (GateStream gateLaw coMovingRows)

private def frameProduct (gates : GateStream) (t : ℕ) : Equiv.Perm Row :=
  productPerm (List.ofFn fun i : Fin t => gates i)

private theorem frameProduct_succ (gates : GateStream) (t : ℕ) :
    frameProduct gates (t + 1) = (frameProduct gates t).trans (beatPerm (gates t)) := by
  suffices h : (frameProduct gates (t + 1)).symm = ((frameProduct gates t).trans (beatPerm (gates t))).symm by
    exact congrArg Equiv.symm h
  unfold frameProduct
  rw [List.ofFn_succ_last, NativeFrameLaw.productPerm_append_symm]
  rfl

/-- Conjugate by each successive labelled beat in chronological order. -/
def transport (gates : GateStream) : ℕ → Mat → Mat
  | 0 => id
  | t + 1 => act (gates t) ∘ transport gates t

/-- The laboratory update applies the native gate and throat, dephases in
the fixed computational basis, then squares and normalizes. -/
def fixedFrameOrbit (gates : GateStream) (M : Mat) : ℕ → Mat
  | 0 => M
  | t + 1 => squareNormalize (frameDephase criticalRetention 0 (act (gates t) (fixedFrameOrbit gates M t)))

private theorem transport_dephase (gates : GateStream) (t : ℕ) (c : ℝ) (j : Row) (M : Mat) :
    frameDephase c (frameProduct gates t j) (transport gates t M) =
      transport gates t (frameDephase c j M) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [frameProduct_succ, Equiv.trans_apply, transport, Function.comp_apply,
      act_dephase, ih]

private theorem transport_square (gates : GateStream) (t : ℕ) (M : Mat) :
    squareNormalize (transport gates t M) = transport gates t (squareNormalize M) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [transport, Function.comp_apply, act_squareNormalize, ih]

/-- The fixed-basis orbit equals the transported co-moving orbit at every
time, for every gate word and every initial real matrix. -/
theorem fixedFrameOrbit_eq (gates : GateStream) (M : Mat) (t : ℕ) :
    fixedFrameOrbit gates M t = transport gates t
      (matrixOrbit (coMovingRows (Equiv.refl Row) gates) M t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let j := coMovingRows (Equiv.refl Row) gates t
    have hj : frameProduct gates (t+1) j = 0 := (frameProduct gates (t+1)).apply_symm_apply 0
    rw [fixedFrameOrbit, ih, matrixOrbit]
    change squareNormalize (frameDephase criticalRetention 0 (transport gates (t+1) _)) =
      transport gates (t+1) (squareNormalize (frameDephase criticalRetention j _))
    rw [← hj, transport_dephase, transport_square]

private theorem transport_trace (gates : GateStream) (t : ℕ) (M : Mat) :
    (transport gates t M).trace = M.trace := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [transport, Function.comp_apply, act_trace, ih]

private theorem transport_mul (gates : GateStream) (t : ℕ) (M N : Mat) :
    transport gates t M * transport gates t N = transport gates t (M * N) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [transport, Function.comp_apply, ← act_mul, ih]

/-- Critical purity measured in the fixed computational basis along independent
uniform native gates, simultaneously for all six row and column preparations. -/
theorem critical_fixedFrame_trace_purity (v : Row → ℝ)
    (hv : v ≠ 0) (hball : radiusSq (populations v) ≤ 1) :
    ∀ᵐ gates ∂gateLaw, ∀ f : QubitFamily,
      let ρ := fixedFrameOrbit gates (density f v)
      let P := fun t => (ρ t * ρ t).trace
      (∀ t, (ρ t).trace = 1) ∧
      liminf P atTop = 1/4 ∧ limsup P atTop = 1/2 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ range n, P k) / n) atTop (𝓝 (1/4)) := by
  filter_upwards [native_matrix_purity (Equiv.refl Row) v hv hball] with gates hg
  intro f
  have h := hg f
  dsimp only at h
  simp only [fixedFrameOrbit_eq, transport_mul, transport_trace]
  exact ⟨fun t => (h.1 t).2, h.2⟩

end
end D5.S3.Quantum.AURICOmega.LabelledQubit.Laboratory
