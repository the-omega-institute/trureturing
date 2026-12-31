/- GID: D5/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QuquartProtectedStrictKraus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ququart SIO forty-eight Kraus optimum in the protected MatrixMap interface. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper
import D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausLower

set_option autoImplicit false
open scoped BigOperators Matrix
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QuquartProtectedStrictKraus
open D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausUpper
open D5.S3.Quantum.Recovery.ExactResource.QuquartStrictKrausLower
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

/-- Every actual finite strictly incoherent Kraus map has at most forty-eight actual
    strictly incoherent factors with identical protected linear matrix map. -/
theorem protected_sio_upper {κ : Type*} [Fintype κ] (K : κ → V) (hK : ∀ k, SIO (K k)) :
    ∃ n : ℕ, n≤48 ∧ ∃ L : Fin n → V, (∀ k, SIO (L k)) ∧
      protectedKraus L = protectedKraus K := by
  obtain ⟨n,hn,L,hL,hJ⟩ := sio_universal_upper K hK
  exact ⟨n,hn,L,hL,(protected_eq_iff_choi L K).mpr hJ⟩

def sioFactors (k : Fin 24 × Fin 2) : V :=
  scaledVec (fun c => (massRoot c)⁻¹) (rawK k)
def sioChannel : MatrixMap Q Q ℂ := protectedKraus sioFactors

theorem sioFactors_sio (k : Fin 24 × Fin 2) : SIO (sioFactors k) :=
  scaled_sio _ _ (rawK_sio k)

theorem sioFactors_choi : choi sioFactors=normalizedChoi := by
  unfold sioFactors
  rw [scaled_choi,normalizedChoi,actualChoi]

theorem sioChannel_choi : sioChannel.choi_matrix=normalizedChoi := by
  rw [sioChannel,protected_choi_eq,sioFactors_choi]

theorem sioChannel_tp : sioChannel.IsTracePreserving := by
  apply protected_tp_of_outputTrace
  rw [sioFactors_choi,normalized_trace]

theorem sioChannel_lower {κ : Type*} [Fintype κ] (K : κ → V)
    (hK : ∀ k, SIO (K k)) (he : protectedKraus K=sioChannel) :
    48 ≤ Fintype.card κ := by
  apply normalized_lower K hK
  rw [← sioFactors_choi]
  exact (protected_eq_iff_choi K sioFactors).mp he

open scoped ComplexOrder in
theorem sioChannel_choi_psd : sioChannel.choi_matrix.PosSemidef := by
  rw [sioChannel_choi]
  exact normalized_psd

theorem sioChannel_has48 : ∃ K : Fin 24 × Fin 2 → V,
    (∀ k, SIO (K k)) ∧ protectedKraus K=sioChannel :=
  ⟨sioFactors,sioFactors_sio,rfl⟩

end D5.S3.Quantum.Recovery.ExactResource.QuquartProtectedStrictKraus
