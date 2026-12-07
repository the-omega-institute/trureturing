/- GID: D5/S3/Combinatorics/Veronese/PositiveBlock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/PositiveBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Veronese determining matrices have positive principal minors and primitive compounds. -/

import D5.S3.Combinatorics.Veronese.Dilation
import D5.S3.Combinatorics.Veronese.KnotDeletion
import D5.S3.Combinatorics.Veronese.PrincipalMinors

/-!
Knot deletion gives total nonnegativity of the full matrix. Polynomial dilation
certifies its nonsingularity. Every principal minor in a tail is therefore positive.
For bases at least two, positive neighbors give primitive compounds.
-/

namespace D5.S3.Combinatorics.Veronese

/-- Every principal minor of every determining block is strictly positive. -/
theorem determiningMatrix_principal_minor_pos (b n r : ℕ) (hb : 1 ≤ b)
    {k : ℕ} (s : Fin k → Fin (n + 1 - r - 1)) (hs : StrictMono s) :
    0 < ((determiningMatrix b (n + 1) r).submatrix s s).det := by
  have hC := KnotDeletion.determiningMatrix_isTotallyNonneg b (n + 1) 0 (by omega)
  have hdet : 0 < (determiningMatrix b (n + 1) 0).det := by
    rw [Dilation.determiningMatrix_zero_det b n hb]
    exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [determiningMatrix_eq_submatrix, Matrix.submatrix_submatrix]
  exact PrincipalMinors.principal_minor_pos _ hC hdet.ne' _
    ((tailEmbedding (n + 1) r).strictMono.comp hs)

/-- Every compound of a determining block in base at least two is primitive. -/
theorem determiningMatrix_compound_primitive (b n r : ℕ) (hb : 2 ≤ b)
    {k : ℕ} (hk : k ≤ n + 1 - r - 1) :
    (PrincipalMinors.compound (determiningMatrix b (n + 1) r) k).IsPrimitive := by
  have hA := KnotDeletion.determiningMatrix_isTotallyNonneg b (n + 1) r (by omega)
  have hd : 0 < (determiningMatrix b (n + 1) r).det := by
    simpa using determiningMatrix_principal_minor_pos b n r (by omega) id strictMono_id
  apply PrincipalMinors.compound_primitive hk _ hA hd.ne'
  intro i j h
  exact ⟨determiningMatrix_band_pos b (n + 1) r hb i j (by omega) (by omega),
    determiningMatrix_band_pos b (n + 1) r hb j i (by omega) (by omega)⟩

end D5.S3.Combinatorics.Veronese
