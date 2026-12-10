/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidNumbering
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidNumbering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number a finite input graph and its bipyramid file. The vertex and row equivalences transport every triangle, every solution, and all vertex-weight products. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidNumbering
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATBipyramidGluing (Vertex Row faces)
open KleinOctantSATBipyramidFiles (table site)
set_option autoImplicit false

variable {V E : Type} {v m : ℕ} (d : E → V × V) (vn : V ≃ Fin v) (en : E ≃ Fin m)

def input : Table 2 := ⟨v,m,fun i => ![vn (d (en.symm i)).1,vn (d (en.symm i)).2]⟩
abbrev mesh := table (input d vn en)

theorem simple (h : ∀ i,(d i).1≠(d i).2) : KleinOctantSATAxisColorReduction.SimpleRows (input d vn en) :=
  fun e => vn.injective.ne (h (en.symm e))

def vertex : Vertex V E ≃ Fin (mesh d vn en).vertices :=
  (Equiv.sumCongr vn (Equiv.prodCongr en (Equiv.refl _))).trans (site (input d vn en))
def row : Row E ≃ Fin (m*12) := (Equiv.prodCongr en (Equiv.refl _)).trans finProdFinEquiv

theorem reindex (s : Row E) (j : Fin 3) :
    (mesh d vn en).atIndex (row en s) j=vertex d vn en (faces d s j) := by
  obtain ⟨e,r⟩ := s
  let G := input d vn en
  let move := Equiv.sumCongr vn (Equiv.prodCongr en (Equiv.refl (Fin 6)))
  change site G (faces (KleinOctantSATAxisColorReduction.endpoints G)
    (finProdFinEquiv.symm (finProdFinEquiv (en e,r))) j)=site G (move (faces d (e,r) j))
  rw [Equiv.symm_apply_apply]
  apply congrArg (site G)
  change KleinOctantSATBipyramidGluing.attach (KleinOctantSATAxisColorReduction.endpoints G) (en e)
    (KleinOctantSATAxisClosedEdges.panel r j)=move (KleinOctantSATBipyramidGluing.attach d e (KleinOctantSATAxisClosedEdges.panel r j))
  cases KleinOctantSATAxisClosedEdges.panel r j with
  | inl b =>
    cases b
    · change Sum.inl (vn (d (en.symm (en e))).1)=Sum.inl (vn (d e).1)
      rw [Equiv.symm_apply_apply]
    · change Sum.inl (vn (d (en.symm (en e))).2)=Sum.inl (vn (d e).2)
      rw [Equiv.symm_apply_apply]
  | inr i => rfl

def assignments : Solution (faces d) ≃ Solution (mesh d vn en).atIndex where
  toFun a := ⟨a.val ∘ (vertex d vn en).symm,by
    intro r
    obtain ⟨s,rfl⟩ := (row en).surjective r
    intro i j eq
    apply a.property s
    change a.val ((vertex d vn en).symm ((mesh d vn en).atIndex (row en s) i))=
      a.val ((vertex d vn en).symm ((mesh d vn en).atIndex (row en s) j)) at eq
    simp only [reindex,Equiv.symm_apply_apply] at eq
    exact eq⟩
  invFun b := ⟨b.val ∘ vertex d vn en,by
    intro r i j h
    apply b.property (row en r)
    change b.val ((mesh d vn en).atIndex (row en r) i)=b.val ((mesh d vn en).atIndex (row en r) j)
    rw [reindex,reindex]
    exact h⟩
  left_inv a := by apply Subtype.ext; funext i; exact congrArg a.val ((vertex d vn en).symm_apply_apply i)
  right_inv b := by apply Subtype.ext; funext i; exact congrArg b.val ((vertex d vn en).apply_symm_apply i)

open scoped Classical in
theorem weighted [Fintype V] [Fintype E] {R : Type*} [CommSemiring R] (w : Vertex V E → Axis → R) :
    (∑ b : Solution (mesh d vn en).atIndex,∏ i,w ((vertex d vn en).symm i) (b.val i)) =
      ∑ a : Solution (faces d),∏ x,w x (a.val x) := by
  rw [←(assignments d vn en).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  exact (vertex d vn en).symm.prod_comp (fun x => w x (a.val x))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidNumbering
