/- GID: D5/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersScalarCyclicCompletion
   mirror-E: none(waiver:actual-cyclic-relative-completion)
   anchors: []
   utility: none
   digest: Actual scalar phase eliminant vanishes exactly when one literal cyclic relative alignment gives complete physical Fourier flatness. -/
import D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant
import D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion

noncomputable section
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- Literal cyclic relabeling that multiplies the native mode by
the positive third-turn omega. -/
def rotateProfile (x : Fin 3→ℝ) (i : Fin 3) : ℝ := x (i+2)

theorem rotate_mean (x : Fin 3→ℝ) :
    mean (rotateProfile x)=mean x := by
  change (x 2+x 0+x 1)/3=(x 0+x 1+x 2)/3
  ring

theorem rotate_mode (x : Fin 3→ℝ) :
    mode (rotateProfile x)=omega*mode x := by
  change (⟨(2*x 2-x 0-x 1)/6,Real.sqrt 3*(x 0-x 1)/6⟩:ℂ)=omega*mode x
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [mode,omega,Complex.mul_re]
    linear_combination (x 1-x 2)/12*hs
  · simp [mode,omega,Complex.mul_im]
    ring

/-- Cyclic relabeling preserves the full incident complex Fourier
flatness, including the two nonconstant magnitudes. -/
theorem rotate_flatPair_iff (x y : Fin 3→ℝ) (m : ℝ) :
    flatPair (rotateProfile x) (rotateProfile y) m ↔ flatPair x y m := by
  unfold flatPair
  rw [rotate_mean,rotate_mean,rotate_mode,rotate_mode]
  have hp : omega*mode x+Complex.I*(omega*mode y)=
      omega*(mode x+Complex.I*mode y) := by ring
  have hm : conj (omega*mode x)+Complex.I*conj (omega*mode y)=
      conj omega*(conj (mode x)+Complex.I*conj (mode y)) := by
    simp only [map_mul]
    ring
  rw [hp,hm,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,omega_norm,
    one_mul,one_mul]

/-- Rotate all rows of one literal incident, preserving exactly
its row norms and physical incident flatPair fields. -/
def rotateIncident (D : Incident) : Incident where
  x := rotateProfile D.x
  y := rotateProfile D.y
  s := D.s
  t := D.t
  row_norm := fun i => D.row_norm (i+2)
  alpha_flat := (rotate_flatPair_iff D.x (fun _ => -D.t) 1).mpr D.alpha_flat
  beta_flat := (rotate_flatPair_iff (fun _ => D.s) D.y 1).mpr D.beta_flat

theorem rotate_covMode (D : Incident) :
    covMode (rotateIncident D)=covMode D := by
  change conj (mode (rotateProfile D.x))*mode (rotateProfile D.y)=_
  rw [rotate_mode,rotate_mode,map_mul]
  have ho : conj omega*omega=1 := by
    rw [mul_comm,Complex.mul_conj,omega_norm]
    norm_num
  calc
    _ = (conj omega*omega)*(conj (mode D.x)*mode D.y) := by ring
    _ = _ := by rw [ho,one_mul]; rfl

theorem rotate_covariance (D : Incident) :
    covariance (rotateIncident D)=covariance D := by
  change (covMode (rotateIncident D)).re=(covMode D).re
  rw [rotate_covMode]

theorem rotate_relMode (U V : Incident) :
    relMode U (rotateIncident V)=relMode U V*omega := by
  unfold relMode
  change conj (mode U.x)*mode (rotateProfile V.x)=_
  rw [rotate_mode]
  ring

theorem rotate_relativeKappa (U V : Incident) :
    relativeKappa U (rotateIncident V)=relativeKappa U V := by
  unfold relativeKappa
  rw [rotate_covariance,rotate_covMode]
  simp [rotateIncident,rotate_mean]

private theorem rotate_rawM (U V : Incident) :
    rawM U (rotateIncident V)=rawM U V := by
  change (⟨U.t,-U.s⟩:ℂ)*(⟨V.t,V.s⟩:ℂ)+
      conj (⟨mean U.x,mean U.y⟩:ℂ)*
        (⟨mean (rotateProfile V.x),mean (rotateProfile V.y)⟩:ℂ)=
      (⟨U.t,-U.s⟩:ℂ)*(⟨V.t,V.s⟩:ℂ)+
      conj (⟨mean U.x,mean U.y⟩:ℂ)*(⟨mean V.x,mean V.y⟩:ℂ)
  rw [rotate_mean,rotate_mean]

private theorem rotate_relB_mean (U V : Incident) :
    mean (relB U (rotateIncident V))=mean (relB U V) := by
  unfold relB
  rw [relative_mean_imI,relative_mean_imI]
  simp [rotateIncident,rotate_mean]

private theorem rotate_relD_mean (U V : Incident) :
    mean (relD U (rotateIncident V))=mean (relD U V) := by
  unfold relD
  rw [relative_mean_imJ,relative_mean_imJ]
  simp [rotateIncident,rotate_mean]

end D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion


open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- The entire actual fixed-shape Laurent gate row is invariant
under a literal relative cyclic shift. -/
theorem rotate_gateRow (U V : Incident) (i : Fin 5) :
    gateRow U (rotateIncident V) i=gateRow U V i := by
  have ha : polyA U (rotateIncident V)=polyA U V := by
    unfold polyA
    rw [rotate_covMode]
    simp [rotateIncident,rotate_mean]
  have hb : polyB U (rotateIncident V)=polyB U V := by
    unfold polyB
    rw [rotate_covMode]
    rfl
  have hd : polyD U (rotateIncident V)=polyD U V := by
    unfold polyD
    rw [rotate_covMode]
    rfl
  have hf : polyF U (rotateIncident V)=polyF U V := by
    unfold polyF
    rw [rotate_covMode]
    simp [rotateIncident,rotate_mean]
  have hma : polyMeanA U (rotateIncident V)=polyMeanA U V := by
    unfold polyMeanA
    rw [rotate_covMode,rotate_rawM]
  have hmf : polyMeanF U (rotateIncident V)=polyMeanF U V := by
    unfold polyMeanF
    rw [rotate_covMode,rotate_rawM]
  have h1 : gateMeanAlpha U (rotateIncident V)=gateMeanAlpha U V := by
    unfold gateMeanAlpha
    rw [hma,rotate_relB_mean]
  have h2 : gateMeanBeta U (rotateIncident V)=gateMeanBeta U V := by
    unfold gateMeanBeta
    rw [hmf,rotate_relD_mean]
  have h3 : gateAreaAlpha U (rotateIncident V)=gateAreaAlpha U V := by
    unfold gateAreaAlpha
    rw [ha,hb]
  have h4 : gateAreaBeta U (rotateIncident V)=gateAreaBeta U V := by
    unfold gateAreaBeta
    rw [hd,hf]
  have h5 : gateAmpAlpha U (rotateIncident V)=gateAmpAlpha U V := by
    unfold gateAmpAlpha
    rw [ha,hb]
  unfold gateRow
  rw [h1,h2,h3,h4,h5]

theorem rotate_rowConstant (U V : Incident) (i : Fin 5) :
    rowConstant U (rotateIncident V) i=rowConstant U V i := by
  unfold rowConstant
  rw [rotate_gateRow]

theorem rotate_rowFolded (U V : Incident) (i : Fin 5) :
    rowFolded U (rotateIncident V) i=rowFolded U V i := by
  unfold rowFolded
  rw [rotate_gateRow,rotate_relativeKappa]

/-- Actual scalar eliminant of the protected five-gate matrix. -/
def shapeDelta (U V : Incident) : ℝ :=
    delta Finset.univ (rowConstant U V) (rowFolded U V) (relativeKappa U V)

/-- Sum-of-squares actual shape score at a chosen comparison phase. -/
def shapeScore (U V : Incident) (h : ℂ) : ℝ :=
    score Finset.univ (rowConstant U V) (rowFolded U V) h

/-- The score at any supplied phase is unchanged by literal relative
cyclic relabeling of one incident. -/
theorem rotate_shapeScore (U V : Incident) (h : ℂ) :
    shapeScore U (rotateIncident V) h=shapeScore U V h := by
  unfold shapeScore score
  apply Finset.sum_congr rfl
  intro i hi
  rw [rotate_rowConstant,rotate_rowFolded]

theorem actual_kappa_unit (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    Complex.normSq (relativeKappa U V)=1 := by
  rw [← actual_relative_kappa U V hU hV,map_pow,relMode_unit]
  norm_num

/-- Literal scalar gate equals its actual indexed real row
evaluation. -/
theorem gate_row_eval (U V : Incident) (i : Fin 5) (h : ℂ) :
    gate (rowConstant U V i) (rowFolded U V i) h=
      rowConstant U V i+rowReal U V i*h.re+rowImag U V i*h.im := by
  simp [gate,rowReal,rowImag,Complex.mul_re]
  ring

/-- Zero score at the actual comparison phase is exactly both
complete physical relative flatPair conditions. -/
theorem actual_shapeScore_zero_iff (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    shapeScore U V (relMode U V)=0 ↔
      (flatPair (relA U V) (relB U V) 6 ∧
        flatPair (relD U V) (relF U V) 6) := by
  unfold shapeScore
  rw [score_zero_iff,actual_indexed_affine_iff U V hU hV]
  simp only [Finset.mem_univ,true_implies,gate_row_eval]

/-- The actual scalar equals the exact product of the scores of
three literal relative cyclic alignments. This is not merely an
abstract phase existence criterion. -/
theorem actual_shapeDelta_product (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    shapeDelta U V=
      shapeScore U V (relMode U V)*
      shapeScore U (rotateIncident V) (relMode U (rotateIncident V))*
      shapeScore U (rotateIncident (rotateIncident V))
        (relMode U (rotateIncident (rotateIncident V))) := by
  have hk := actual_kappa_unit U V hU hV
  have hh := relMode_unit U V
  have hc := actual_relative_kappa U V hU hV
  unfold shapeDelta
  rw [delta_cycle_product _ _ _ _ _ hk hh hc]
  change shapeScore U V (relMode U V)*
      shapeScore U V (relMode U V*omega)*
      shapeScore U V (relMode U V*omega^2)=_
  rw [rotate_shapeScore,rotate_shapeScore,rotate_shapeScore,
    rotate_relMode,rotate_relMode,rotate_relMode]
  have he : relMode U V*omega*omega=relMode U V*omega^2 := by ring
  rw [he]

/-- Complete native cyclic realization: scalar zero iff some literal
cyclic shift of V makes both complete actual relative Fourier pairs
flat. No further phase reconstruction is assumed. -/
theorem actual_shapeDelta_zero_iff_cyclic (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    shapeDelta U V=0 ↔
    (flatPair (relA U V) (relB U V) 6 ∧ flatPair (relD U V) (relF U V) 6) ∨
    (flatPair (relA U (rotateIncident V)) (relB U (rotateIncident V)) 6 ∧
      flatPair (relD U (rotateIncident V)) (relF U (rotateIncident V)) 6) ∨
    (flatPair (relA U (rotateIncident (rotateIncident V)))
      (relB U (rotateIncident (rotateIncident V))) 6 ∧
      flatPair (relD U (rotateIncident (rotateIncident V)))
      (relF U (rotateIncident (rotateIncident V))) 6) := by
  have hV1 : covariance (rotateIncident V)≠0 := by rwa [rotate_covariance]
  have hV2 : covariance (rotateIncident (rotateIncident V))≠0 := by
    rwa [rotate_covariance]
  rw [actual_shapeDelta_product U V hU hV]
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with h01|h2
    · rcases mul_eq_zero.mp h01 with h0|h1
      · exact Or.inl ((actual_shapeScore_zero_iff U V hU hV).mp h0)
      · exact Or.inr (Or.inl ((actual_shapeScore_zero_iff U _ hU hV1).mp h1))
    · exact Or.inr (Or.inr ((actual_shapeScore_zero_iff U _ hU hV2).mp h2))
  · rintro (h0|h1|h2)
    · rw [(actual_shapeScore_zero_iff U V hU hV).mpr h0,zero_mul,zero_mul]
    · rw [(actual_shapeScore_zero_iff U _ hU hV1).mpr h1,mul_zero,zero_mul]
    · rw [(actual_shapeScore_zero_iff U _ hU hV2).mpr h2,mul_zero]

end D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion


open scoped ComplexConjugate BigOperators
namespace D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion
open D5.S3.Quantum.FourierCircuit.KramersAffineYObstruction
open D5.S3.Quantum.FourierCircuit.KramersNearMaximalMean
open D5.S3.Quantum.FourierCircuit.KramersRelativeMeanEllipse
open D5.S3.Quantum.FourierCircuit.KramersFullRelativeModes
open D5.S3.Quantum.FourierCircuit.KramersPhaseRankCriterion
open D5.S3.Quantum.FourierCircuit.KramersPhaseScalarEliminant

/-- The actual scalar is invariant under a literal cyclic relabeling
because its five shape rows and cubic target are invariant. -/
theorem rotate_shapeDelta (U V : Incident) :
    shapeDelta U (rotateIncident V)=shapeDelta U V := by
  unfold shapeDelta
  have hc : rowConstant U (rotateIncident V)=rowConstant U V := by
    funext i
    exact rotate_rowConstant U V i
  have hG : rowFolded U (rotateIncident V)=rowFolded U V := by
    funext i
    exact rotate_rowFolded U V i
  rw [hc,hG,rotate_relativeKappa]

/-- The exact actual physical shape scalar is nonnegative. -/
theorem actual_shapeDelta_nonneg (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    0≤shapeDelta U V := by
  exact delta_nonneg _ _ _ _ (actual_kappa_unit U V hU hV)

/-- For an actual fixed shape, strict positivity means that none
of the three literal cyclic comparisons is completely Fourier-flat. -/
theorem actual_shapeDelta_pos_iff_cyclic (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0) :
    0<shapeDelta U V ↔
    ¬((flatPair (relA U V) (relB U V) 6 ∧ flatPair (relD U V) (relF U V) 6) ∨
      (flatPair (relA U (rotateIncident V)) (relB U (rotateIncident V)) 6 ∧
        flatPair (relD U (rotateIncident V)) (relF U (rotateIncident V)) 6) ∨
      (flatPair (relA U (rotateIncident (rotateIncident V)))
        (relB U (rotateIncident (rotateIncident V))) 6 ∧
        flatPair (relD U (rotateIncident (rotateIncident V)))
        (relF U (rotateIncident (rotateIncident V))) 6)) := by
  rw [← actual_shapeDelta_zero_iff_cyclic U V hU hV]
  constructor
  · exact fun h => ne_of_gt h
  · exact fun h => lt_of_le_of_ne (actual_shapeDelta_nonneg U V hU hV) (Ne.symm h)

/-- In the prior actual radius-three-eighth mean disk the scalar
eliminant is strictly positive for every nonzero covariance shape.
The analytic generic zero-locus theorem uses this witness; that
analytic parameter-space argument is a separate written result. -/
theorem actual_shapeDelta_pos_near_maximal (U V : Incident)
    (hU : covariance U≠0) (hV : covariance V≠0)
    (hmU : (mean U.x)^2+(mean U.y)^2≤9/64)
    (hmV : (mean V.x)^2+(mean V.y)^2≤9/64) :
    0<shapeDelta U V := by
  apply (actual_shapeDelta_pos_iff_cyclic U V hU hV).mpr
  have hmV1 : (mean (rotateIncident V).x)^2+
      (mean (rotateIncident V).y)^2≤9/64 := by
    simpa [rotateIncident,rotate_mean] using hmV
  have hmV2 : (mean (rotateIncident (rotateIncident V)).x)^2+
      (mean (rotateIncident (rotateIncident V)).y)^2≤9/64 := by
    simpa [rotateIncident,rotate_mean] using hmV
  rintro (⟨ha,hf⟩|⟨ha,hf⟩|⟨ha,hf⟩)
  · exact actual_mean_disk_not_flat U V hmU hmV ha hf
  · exact actual_mean_disk_not_flat U (rotateIncident V) hmU hmV1 ha hf
  · exact actual_mean_disk_not_flat U (rotateIncident (rotateIncident V)) hmU hmV2 ha hf

end D5.S3.Quantum.FourierCircuit.KramersScalarCyclicCompletion
