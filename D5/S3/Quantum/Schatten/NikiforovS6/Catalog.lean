/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Catalog
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Catalog
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every catalog row checks a singularity, a signature obstruction, or all extensions. -/

import D5.S3.Quantum.Schatten.NikiforovS6.OrbitCoverage
import D5.S3.Quantum.Schatten.NikiforovS6.FiniteChecker
import D5.S3.Quantum.Schatten.NikiforovS6.PivotCertificate

/-! Replay of the three kinds of normalized core evidence. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix D5.S3.QuadraticForms.ActualSignature

inductive CoreEvidence where
  | singular (vector : Fin 6 → ℤ)
  | signature (value : ℤ) (pivots : List Pivot)
  | eligible (pivots : List Pivot) (inverse : InverseData) (extensions : List ExtensionData)

def CoreEvidence.check (code : ℕ) : CoreEvidence → Bool
  | .singular x => decide (x ≠ 0) && (List.finRange 6).all (fun i => (coreMatrix code *ᵥ x) i == 0)
  | .signature z ps => (z != 0) && (pivotSignature 6 (coreMatrix code) ps == some z)
  | .eligible ps D es => (pivotSignature 6 (coreMatrix code) ps == some 0) && checkCore code D es

/-- A catalog row with a nonsingular zero-signature core must supply checked
inverse and extension data. -/
theorem core_evidence_sound (c : ℕ) (ev : CoreEvidence) (h : ev.check c = true)
    (hdet : ((coreMatrix c).map (Int.castRingHom ℝ)).det ≠ 0)
    (hsig : signature ((coreMatrix c).map (Int.castRingHom ℝ)).toQuadraticForm' = 0) :
    ∃ D es, checkCore c D es = true := by
  cases ev with
  | eligible ps D es => exact ⟨D, es, (Bool.and_eq_true_iff.mp h).2⟩
  | signature z ps =>
    have hh := Bool.and_eq_true_iff.mp h
    have hz : z ≠ 0 := by simpa using hh.1
    have hp : pivotSignature 6 (coreMatrix c) ps = some z := beq_iff_eq.mp hh.2
    have hs : ((coreMatrix c).map (Int.castRingHom ℝ)).IsSymm := by
      ext i j
      exact congrArg (Int.castRingHom ℝ) ((core_matrix_symmetric c).apply i j)
    exact (hz ((pivot_signature_sound (coreMatrix c) ps z hs hp).symm.trans hsig)).elim
  | singular x =>
    have hh := Bool.and_eq_true_iff.mp h
    have hn : x ≠ 0 := of_decide_eq_true hh.1
    have hz : coreMatrix c *ᵥ x = 0 := by
      funext i
      exact beq_iff_eq.mp (List.all_eq_true.mp hh.2 i (List.mem_finRange i))
    let y : Fin 6 → ℝ := fun i => x i
    have hzy : (coreMatrix c).map (Int.castRingHom ℝ) *ᵥ y = 0 := by
      funext i
      change ((coreMatrix c).map (Int.castRingHom ℝ) *ᵥ
        ((Int.castRingHom ℝ) ∘ x)) i = 0
      rw [← RingHom.map_mulVec (Int.castRingHom ℝ), hz]
      simp
    have hi := Matrix.mulVec_injective_iff_isUnit.mpr
      (((coreMatrix c).map (Int.castRingHom ℝ)).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr hdet))
    have hy : y = 0 := hi (by simpa using hzy)
    apply (hn ?_).elim
    funext i
    have he := congrFun hy i
    change (x i : ℝ) = 0 at he
    exact_mod_cast he

structure CatalogRow where
  code : ℕ
  evidence : CoreEvidence

def CatalogRow.check (r : CatalogRow) : Bool :=
  isCanonicalCore r.code && r.evidence.check r.code

end D5.S3.Quantum.Schatten.NikiforovS6
