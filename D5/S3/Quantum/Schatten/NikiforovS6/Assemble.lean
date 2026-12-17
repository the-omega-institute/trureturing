/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Assemble
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Assemble
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact catalog coverage suffices for the arbitrary-order refutation. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Catalog
import D5.S3.Quantum.Schatten.NikiforovS6.RealReduction
import D5.S3.Quantum.Schatten.NikiforovS6.Signature

/-! Assembling the real compression with the checked catalog. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix D5.S3.QuadraticForms.ActualSignature

/-- Each effective row certificate and full orbit coverage suffice to exclude the spectral claim. -/
theorem refute_from_evidence (rows : List CatalogRow)
    (hrows : rows.all (fun r => r.evidence.check r.code) = true)
    (hcover : ∀ c < 32768, (codeMask (orbitCodes (rows.map CatalogRow.code))).testBit c = true) :
    ¬ claim := by
  rintro ⟨n, A, hA, hSign, hrank, s, hs, hf⟩
  have hAn : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hn : 0 < n := by
    have h := A.rank_le_card_width
    rw [hrank, Fintype.card_fin] at h
    omega
  obtain ⟨hsval, htrace, _⟩ := rank_six_spectral_reduction hAn hSign hrank hs hf
  obtain ⟨j, hj⟩ := positive_diagonal_of_trace_zero hn hSign htrace
  obtain ⟨X, hX, hxSign, hxrank, hxtrace, hxj, hsing⟩ :=
    normalize_at_positive_diagonal hA hSign j hj
  have hxflat i : gramSingularValue X i = 0 ∨ gramSingularValue X i = s := by
    rw [hsing i]
    exact hf i
  have hxt : X.trace = 0 := hxtrace.trans htrace
  have hXh : X.IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hX.eq
  have hsig := flat_signature_zero hXh hxt hs hxflat
  obtain ⟨e, he, hdet, hSchur⟩ := normalized_principal_core hX (hxrank.trans hrank) hxj
  obtain ⟨c, hc, hcEq⟩ := exists_core_code (X.submatrix e e)
    (hX.submatrix e) (fun i k => hxSign (e i) (e k)) (fun i => by
      change X (e 0) (e i) = 1
      rw [he, hxj])
  obtain ⟨r, hr, p, hp0, hpEq⟩ := orbit_mask_sound _ c (hcover c hc)
  obtain ⟨row, hrow, hrEq⟩ := List.mem_map.mp hr
  subst r
  let g : Fin 6 → Fin n := e ∘ p.symm
  have hg : g 0 = j := by
    have h0 : p.symm 0 = 0 := by
      apply p.injective
      rw [p.apply_symm_apply, hp0]
    simpa [g, h0] using he
  have hB : X.submatrix g g = (coreMatrix row.code).map (Int.castRingHom ℝ) := by
    ext i k
    have h₁ := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M (p.symm i) (p.symm k)) hcEq
    have h₂ := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => M (p.symm i) (p.symm k)) hpEq
    simpa only [g, Function.comp_apply, Matrix.submatrix_apply, Matrix.map_apply,
      h₂, Equiv.apply_symm_apply] using h₁
  have hd' : (X.submatrix g g).det ≠ 0 := by
    have hEq : X.submatrix g g = (X.submatrix e e).submatrix p.symm p.symm := rfl
    rwa [hEq, det_submatrix_equiv_self]
  have hSchur' := relabel_schur e p.symm hSchur
  have hs' := (principal_core_signature hX g hd' hSchur').symm.trans hsig
  rw [hB] at hd' hs'
  obtain ⟨D, es, hcheck⟩ := core_evidence_sound row.code row.evidence
    (List.all_eq_true.mp hrows row hrow) hd' hs'
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hD := (Bool.and_eq_true_iff.mp hparts.1).1
  obtain ⟨W⟩ := weight_model_from_matrix hn hX hxSign hxt hxj hs hsval hxflat g hg
    row.code hB hSchur' D hD
  exact check_core_sound row.code D es hcheck W

/-- A catalog checked for both canonical representatives and effective row certificates refutes the claim. -/
theorem refute_from_catalog (rows : List CatalogRow)
    (hrows : rows.all CatalogRow.check = true)
    (hcover : ∀ c < 32768, (codeMask (orbitCodes (rows.map CatalogRow.code))).testBit c = true) :
    ¬ claim := by
  apply refute_from_evidence rows _ hcover
  apply List.all_eq_true.mpr
  intro row hrow
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows row hrow)).2

end D5.S3.Quantum.Schatten.NikiforovS6
