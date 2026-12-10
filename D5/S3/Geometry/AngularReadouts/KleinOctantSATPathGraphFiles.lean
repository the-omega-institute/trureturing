/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphFiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathGraphFiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit edge table produces one numbered paired triangle file for its independent sets. The file bit length is bounded quadratically in the source word length and all unary weights transport to the same numbered vertices. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphCircuit
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentFiles

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphFiles
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATPathIndependentEncoding (Path)
open KleinOctantSATPathGraphCircuit (G)
open KleinOctantSATBipyramidNumbering (mesh vertex)
set_option autoImplicit false
variable {v m : ℕ}
abbrev pathCount (v m : ℕ) := m+v*2
def pathNumber (v m : ℕ) : Path (Fin v) (Fin m) ≃ Fin (pathCount v m) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv
private def twice (v m : ℕ) :=
  (Equiv.prodCongr (pathNumber v m) finTwoEquiv.symm).trans finProdFinEquiv
def vertexNumber (v m : ℕ) :=
  (Equiv.sumCongr ((Equiv.sumCongr (finSumFinEquiv (m:=v) (n:=v)) (twice v m)).trans finSumFinEquiv)
    (Equiv.refl Axis)).trans finSumFinEquiv
def edgeNumber (v m : ℕ) :=
  (Equiv.sumCongr ((Equiv.prodCongr (pathNumber v m) (Equiv.refl (Fin 3))).trans finProdFinEquiv)
    ((Equiv.sumCongr (twice v m) (Equiv.refl Axis)).trans finSumFinEquiv)).trans finSumFinEquiv

variable (T : Table 2)
abbrev endpoints := KleinOctantSATAxisColorReduction.endpoints T
def target := mesh (G (endpoints T)) (vertexNumber T.vertices T.rows) (edgeNumber T.vertices T.rows)
def word := file (target T)
theorem parses : parse 3 (word T)=some (target T) := (parse_iff ..).mpr rfl

theorem paired : KleinOctantSATAxisClosedEdges.Paired (target T).atIndex :=
  KleinOctantSATBipyramidFiles.paired_rows _ (KleinOctantSATBipyramidNumbering.simple _ _ _
    (KleinOctantSATAxisListPalette.loopless _ _ (KleinOctantSATSharedPathWitnesses.loopless _)))

theorem sizes : let r := pathCount T.vertices T.rows
    (target T).vertices=2*T.vertices+32*r+21 ∧ (target T).rows=60*r+36 := by
  let r := pathCount T.vertices T.rows
  change (T.vertices+T.vertices+r*2+3)+(r*3+(r*2+3))*6=_ ∧ (r*3+(r*2+3))*12=_
  constructor <;> dsimp only [r] <;> ring

theorem bit_length : (word T).length ≤ 24000*((file T).length+1)^2 := by
  let L := (file T).length
  have source := (file_bounds T).1
  change T.vertices+T.rows+2 ≤ L at source
  obtain ⟨hv,he⟩ := sizes T
  have nv : (target T).vertices ≤ 66*(L+1) := by rw [hv]; unfold pathCount; omega
  have nr : (target T).rows ≤ 120*(L+1) := by rw [he]; unfold pathCount; omega
  have mul := Nat.mul_le_mul nr (Nat.mul_le_mul_left 3 nv)
  have bound := (file_bounds (target T)).2
  change (word T).length ≤ (target T).vertices+(target T).rows+2+(target T).rows*(3*(target T).vertices) at bound
  change (word T).length ≤ 24000*(L+1)^2
  nlinarith only [nv,nr,mul,bound,Nat.zero_le L,Nat.zero_le (L^2)]

open scoped Classical in
theorem project {R : Type} [CommSemiring R] (w : Fin T.vertices → R) :
    let idx := vertex (G (endpoints T)) (vertexNumber T.vertices T.rows) (edgeNumber T.vertices T.rows)
    (∑ z : KleinOctantSATAxisFacePropagation.Solution (target T).atIndex,
      ∏ i,KleinOctantSATPinnedPathWeights.unary (KleinOctantSATPathIndependentProjection.activity w) (idx.symm i) (z.val i)) =
    ∑ a : {a : Fin T.vertices → Bool // KleinOctantSATPathIndependentEncoding.Independent (endpoints T) a},
      ∏ i,if a.val i then w i else 1 := by
  let W := KleinOctantSATPinnedPathWeights.unary (E:=Path (Fin T.vertices) (Fin T.rows)) (KleinOctantSATPathIndependentProjection.activity w)
  have move := KleinOctantSATBipyramidNumbering.weighted (G (endpoints T)) (vertexNumber T.vertices T.rows) (edgeNumber T.vertices T.rows) W
  apply move.trans
  rw [Subsingleton.elim (instDecidableEqFin T.vertices) (fun x y => Classical.propDecidable (x=y))]
  apply Eq.trans _ (KleinOctantSATPathIndependentProjection.project (endpoints T) w)
  unfold KleinOctantSATPathIndependentProjection.partition
  congr 1
  ext; simp

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphFiles
