/- GID: D5/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QutritProtectedKraus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact qutrit IO and SIO Kraus optima in the protected finite MatrixMap channel interface. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Recovery.ExactResource.QutritKrausUpper
import D5.S3.Quantum.Recovery.ExactResource.QutritStrictKrausLower

set_option autoImplicit false
open scoped BigOperators Matrix
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QutritProtectedKraus
open D5.S3.Quantum.Recovery.ExactResource.QutritKrausSupport
open D5.S3.Quantum.Recovery.ExactResource.QutritKrausUpper (io_universal_upper sio_universal_upper)
open D5.S3.Quantum.Recovery.ExactResource.QutritStrictKrausLower
  (actualStrictChoi actualStrict_lower strictK strictK_sio strictK_choi strict_trace io_psd strict_psd)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

def asMatrix (u : V) : Matrix Q Q ℂ := fun r c => u (r,c)

/-- The actual protected channel map, in the output-row/input-column convention. -/
def protectedKraus {κ : Type*} [Fintype κ] (K : κ → V) : MatrixMap Q Q ℂ :=
  MatrixMap.of_kraus (fun k => asMatrix (K k)) (fun k => asMatrix (K k))

/-- The unnormalized Choi matrix is exactly the protected MatrixMap Choi,
    not only similar up to reindexing or scale. -/
theorem protected_choi_eq {κ : Type*} [Fintype κ] (K : κ → V) :
    (protectedKraus K).choi_matrix = choi K := by
  rw [protectedKraus, MatrixMap.choi_of_kraus]
  rfl

theorem protected_eq_iff_choi {κ τ : Type*} [Fintype κ] [Fintype τ]
    (K : κ → V) (L : τ → V) :
    protectedKraus K = protectedKraus L ↔ choi K = choi L := by
  constructor
  · intro h
    rw [← protected_choi_eq, ← protected_choi_eq, h]
  · intro h
    apply MatrixMap.choi_matrix_inj
    rw [protected_choi_eq,protected_choi_eq,h]

theorem protected_tp_of_outputTrace {κ : Type*} [Fintype κ] (K : κ → V)
    (h : outputTrace (choi K) = 1) : (protectedKraus K).IsTracePreserving := by
  unfold protectedKraus
  apply MatrixMap.IsTracePreserving.of_kraus_isTracePreserving
  ext c d
  calc
    (∑ k, (asMatrix (K k))ᴴ * (asMatrix (K k))) c d = outputTrace (choi K) d c := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        outputTrace,choi,outer,Matrix.vecMulVec_apply,asMatrix]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = (1 : Matrix Q Q ℂ) d c := by rw [h]
    _ = (1 : Matrix Q Q ℂ) c d := by simp [Matrix.one_apply,eq_comm]

/-- Every actual finite incoherent Kraus map has at most twenty-seven actual
    incoherent factors with identical protected linear matrix map. -/
theorem protected_io_upper {κ : Type*} [Fintype κ] (K : κ → V) (hK : ∀ k, IO (K k)) :
    ∃ n : ℕ, n≤27 ∧ ∃ L : Fin n → V, (∀ k, IO (L k)) ∧
      protectedKraus L = protectedKraus K := by
  obtain ⟨n,hn,L,hL,hJ⟩ := io_universal_upper K hK
  exact ⟨n,hn,L,hL,(protected_eq_iff_choi L K).mpr hJ⟩

/-- Every actual finite strictly incoherent Kraus map has at most twelve actual
    strictly incoherent factors with identical protected linear matrix map. -/
theorem protected_sio_upper {κ : Type*} [Fintype κ] (K : κ → V) (hK : ∀ k, SIO (K k)) :
    ∃ n : ℕ, n≤12 ∧ ∃ L : Fin n → V, (∀ k, SIO (L k)) ∧
      protectedKraus L = protectedKraus K := by
  obtain ⟨n,hn,L,hL,hJ⟩ := sio_universal_upper K hK
  exact ⟨n,hn,L,hL,(protected_eq_iff_choi L K).mpr hJ⟩

def ioFactors (k : Fin 27) : V :=
  scaledVec (fun c => (massRoot c)⁻¹) (rawK k)
def ioChannel : MatrixMap Q Q ℂ := protectedKraus ioFactors
def sioChannel : MatrixMap Q Q ℂ := protectedKraus strictK

theorem ioFactors_io (k : Fin 27) : IO (ioFactors k) :=
  scaled_io _ _ (rawK_io k)

theorem ioFactors_choi : choi ioFactors = normalizedChoi := by
  unfold ioFactors
  rw [scaled_choi,rawK_choi,normalizedChoi]

theorem ioChannel_choi : ioChannel.choi_matrix = normalizedChoi := by
  rw [ioChannel,protected_choi_eq,ioFactors_choi]

theorem sioChannel_choi : sioChannel.choi_matrix = actualStrictChoi := by
  rw [sioChannel,protected_choi_eq,strictK_choi]

theorem ioChannel_tp : ioChannel.IsTracePreserving := by
  apply protected_tp_of_outputTrace
  rw [ioFactors_choi,normalized_trace]

theorem sioChannel_tp : sioChannel.IsTracePreserving := by
  apply protected_tp_of_outputTrace
  rw [strictK_choi,strict_trace]

theorem ioChannel_lower {κ : Type*} [Fintype κ] (K : κ → V)
    (hK : ∀ k, IO (K k)) (he : protectedKraus K = ioChannel) : 27≤Fintype.card κ := by
  apply normalized_io_lower K hK
  rw [← ioFactors_choi]
  exact (protected_eq_iff_choi K ioFactors).mp he

theorem sioChannel_lower {κ : Type*} [Fintype κ] (K : κ → V)
    (hK : ∀ k, SIO (K k)) (he : protectedKraus K = sioChannel) : 12≤Fintype.card κ := by
  apply actualStrict_lower K hK
  rw [← strictK_choi]
  exact (protected_eq_iff_choi K strictK).mp he

open scoped ComplexOrder in
theorem ioChannel_choi_psd : ioChannel.choi_matrix.PosSemidef := by
  rw [ioChannel_choi]
  exact io_psd

open scoped ComplexOrder in
theorem sioChannel_choi_psd : sioChannel.choi_matrix.PosSemidef := by
  rw [sioChannel_choi]
  exact strict_psd

theorem ioChannel_has27 : ∃ K : Fin 27 → V, (∀ k, IO (K k)) ∧ protectedKraus K = ioChannel :=
  ⟨ioFactors,ioFactors_io,rfl⟩

theorem sioChannel_has12 : ∃ K : Fin 6 × Fin 2 → V,
    (∀ k, SIO (K k)) ∧ protectedKraus K = sioChannel :=
  ⟨strictK,strictK_sio,rfl⟩

end D5.S3.Quantum.Recovery.ExactResource.QutritProtectedKraus
