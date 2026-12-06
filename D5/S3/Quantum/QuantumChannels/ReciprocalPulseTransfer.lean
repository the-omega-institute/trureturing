/- GID: D5/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/ReciprocalPulseTransfer
   mirror-E: none(waiver:operator-witness-optimization)
   anchors: []
   utility: none
   digest: Fixed-rate pulse allocation optimizes the Choi determinant of a reciprocal thermal receiver channel. -/
import Mathlib

noncomputable section
namespace D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer

structure Pulse where
  c : ℝ
  v : ℝ
  norm : c^2+v^2=1

/-- Flip probability in the computational basis. -/
def flip (P : Pulse) := P.v^2

/-- The controlled pulse, in the local frame where its target rotation is real. -/
private def gate (P : Pulse) (control out inp : Fin 2) : ℝ :=
  if control=0 then (if out=inp then 1 else 0)
  else if out=inp then P.c else if out=0 then -P.v else P.v

/-- The sequential transition amplitude, with first the input and then the receiver as control. -/
private def amplitude (P Q : Pulse) (i t j m : Fin 2) : ℝ :=
  gate P i m t * gate Q m j i

/-- Receiver matrix on source matrix unit |i><k| after thermal preparation and source dephasing.
The j sum traces out the source and t sums the fresh receiver preparation. -/
def receiverUnit (b s : ℝ) (P Q : Pulse) (i k m n : Fin 2) : ℝ :=
  (if i=k then 1 else s) * ∑ t : Fin 2, (if t=0 then 1-b else b) *
    ∑ j : Fin 2, amplitude P Q i t j m * amplitude P Q k t j n

private def bit (i : Fin 4) : Fin 2 × Fin 2 := (⟨i/2,by omega⟩,⟨i%2,by omega⟩)

/-- Partial transpose over the output of twice the probability-normalized Choi state. -/
def ptChoi (b s : ℝ) (P Q : Pulse) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k => receiverUnit b s P Q (bit j).1 (bit k).1 (bit k).2 (bit j).2

private def sparse (a b h k r ell w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a,0,0,h;0,b,k,0;0,k,r,ell;h,0,ell,w]

private theorem sparse_det (a b h k r ell w : ℝ) :
    (sparse a b h k r ell w).det =
      (a*w-h^2)*(b*r-k^2) - a*b*ell^2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [Fin.succAbove, sparse, Fin.insertNth]
  ring

private theorem as_sparse (b s : ℝ) (P Q : Pulse) :
    ptChoi b s P Q = sparse (1-b) b (-b*s*P.v*Q.v) (-(1-b)*s*P.v*Q.v)
      ((1-b)*P.c^2+b*P.v^2) ((1-2*b)*P.c*P.v*Q.c) ((1-b)*P.v^2+b*P.c^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ptChoi,receiverUnit,amplitude,gate,bit,sparse,Fin.sum_univ_two] <;>
    first | (solve | ring) | (right;right;ring) |
      (solve | linear_combination (norm:=ring) b*Q.norm) |
      (linear_combination (norm:=ring) ((1-b)*P.v^2+b*P.c^2)*Q.norm)

/-- Exact optimum of the unnormalized determinant. -/
def lower (b s u : ℝ) :=
  (b^2-(1-b)^2*s^2*u)*((1-b)^2-b^2*s^2*u)

private theorem factor (b s : ℝ) (P Q : Pulse) :
    (ptChoi b s P Q).det =
    let A := flip P
    let u := flip P*flip Q
    let p := b*(1-b)
    lower b s u+u*(1-2*b)^2*(1-A)*(p+(1-p)*s^2) := by
  rw [as_sparse, sparse_det]
  dsimp [flip,lower]
  have hP : P.c^2 = 1-P.v^2 := by linarith [P.norm]
  have hQ : Q.c^2 = 1-Q.v^2 := by linarith [Q.norm]
  simp only [mul_pow,hP,hQ]
  ring

/-- All determinants attained by pulse pairs with a fixed exchange probability. -/
def attainable (b s u : ℝ) : Set ℝ := {t | ∃ P Q : Pulse,
  flip P*flip Q=u ∧ (ptChoi b s P Q).det=t}

private def full : Pulse := ⟨0,1,by norm_num⟩

private def atRate (u : ℝ) (hu : 0≤u) (hu1 : u≤1) : Pulse :=
  ⟨Real.sqrt (1-u),Real.sqrt u, by rw [Real.sq_sqrt (sub_nonneg.mpr hu1),Real.sq_sqrt hu];ring⟩

/-- The full-first pulse attains the minimum at each rate and the equality conditions are exhaustive. -/
theorem least_split (b s u : ℝ) (hb : 0≤b) (h1 : b≤1) (hu : 0≤u) (hu1 : u≤1) :
    IsLeast (attainable b s u) (lower b s u) ∧
      ∀ P Q : Pulse, flip P*flip Q=u → ((ptChoi b s P Q).det=lower b s u ↔
        u=0 ∨ b=1/2 ∨ flip P=1 ∨ ((b=0 ∨ b=1) ∧ s=0)) := by
  have hp : 0≤b*(1-b) := mul_nonneg hb (sub_nonneg.mpr h1)
  have hps : 0<1-b*(1-b) := by nlinarith [sq_nonneg (b-1/2)]
  have hv (P : Pulse) : 0≤1-flip P := by
    dsimp [flip]; nlinarith only [P.norm,sq_nonneg P.c]
  have hn := add_nonneg hp (mul_nonneg hps.le (sq_nonneg s))
  constructor
  · constructor
    · let Q := atRate u hu hu1
      have key : flip full * flip Q=u := by simp [Q,atRate,full,flip,Real.sq_sqrt hu]
      exact ⟨full,Q,key, by rw [factor,key];simp [full,flip]⟩
    · rintro x ⟨P,Q,h,rfl⟩
      rw [factor,h]
      apply le_add_of_nonneg_right
      exact mul_nonneg (mul_nonneg (mul_nonneg hu (sq_nonneg _)) (hv _)) hn
  · intro P Q h
    rw [factor,h]
    simp only [add_eq_left,mul_eq_zero, sq_eq_zero_iff]
    have hz : b*(1-b)+(1-b*(1-b))*s^2=0 ↔ (b=0 ∨ b=1) ∧ s=0 := by
      constructor
      · intro he
        have h0 : b*(1-b)=0 := by linarith [mul_nonneg hps.le (sq_nonneg s)]
        have hs : s=0 := by rw [h0] at he; nlinarith
        exact ⟨(mul_eq_zero.mp h0).imp_right (by intro hh;linarith),hs⟩
      · rintro ⟨hb',rfl⟩; rcases hb' with rfl|rfl <;> norm_num
    rw [hz]
    have hmid : 1-2*b=0 ↔ b=1/2 := by constructor <;> intro hh <;> linarith
    have hA : 1-flip P=0 ↔ flip P=1 := by constructor <;> intro hh <;> linarith
    rw [hmid,hA]
    tauto

end D5.S3.Quantum.QuantumChannels.ReciprocalPulseTransfer
