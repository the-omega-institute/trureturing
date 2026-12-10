/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidClassCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidClassCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The executable opposite-corner partition of a loopless bipyramid file has precisely one class per public vertex and one extra class for the two poles of each edge occurrence. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassKeys

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassCount
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisOppositeClasses
open KleinOctantSATAxisClosedEdges (Corner panel)
open KleinOctantSATAxisColorReduction (SimpleRows endpoints)
open KleinOctantSATBipyramidGluing (attach)
open KleinOctantSATBipyramidFiles (table site)
open KleinOctantSATBipyramidClassKeys (Key key tag)
open KleinOctantSATAxisClassEnumeration (rep onto representatives)
set_option autoImplicit false

private def corner (G : Table 2) (e : Fin G.rows) (x : Corner) := site G (attach (endpoints G) e x)
private def atCorner (G : Table 2) (e : Fin G.rows) (x : Corner) := rep (table G) (corner G e x)

private theorem read_corner (G : Table 2) (e : Fin G.rows) (r : Fin 12) (i : Fin 3) :
    (table G).atIndex (finProdFinEquiv (e,r)) i=corner G e (panel r i) := by
  simp [table,corner,KleinOctantSATBipyramidGluing.faces]

private theorem cross (G : Table 2) (e : Fin G.rows) (r s : Fin 12)
    (i j k a b c : Fin 3) (ij : i≠j) (jk : j≠k) (ki : k≠i) (ab : a≠b) (bc : b≠c) (ca : c≠a)
    (h₁ : panel r i=panel s a) (h₂ : panel r j=panel s b) :
    atCorner G e (panel r k)=atCorner G e (panel s c) := by
  let f := (table G).atIndex
  let R := finProdFinEquiv (e,r)
  let S := finProdFinEquiv (e,s)
  have same₁ : f R i=f S a := by simp only [f,R,S,read_corner,h₁]; rfl
  have same₂ : f R j=f S b := by simp only [f,R,S,read_corner,h₂]; rfl
  have eq := equal_opposites (table G) R S (view (f R) i j k) (view (f S) a b c)
    (mem_views _ _ _ _ ij jk ki) (mem_views _ _ _ _ ab bc ca) same₁ same₂
  apply Subtype.ext
  change (classes (table G))[f R k]=(classes (table G))[f S c] at eq
  simp only [f,R,S,read_corner] at eq
  exact eq

def point (G : Table 2) : Key G → Fin (table G).vertices
  | .inl v => site G (.inl v)
  | .inr e => corner G e (.inr 4)

private theorem point_key (G : Table 2) (x : Key G) : key G (point G x)=x := by
  cases x with
  | inl v => simp [key,point,tag]
  | inr e => simp [key,point,corner,KleinOctantSATBipyramidGluing.attach,tag,KleinOctantSATBipyramidClassKeys.palette,KleinOctantSATAxisClosedEdges.axisClass]

private theorem to_point (G : Table 2) (x : Fin (table G).vertices) :
    rep (table G) x=rep (table G) (point G (key G x)) := by
  obtain ⟨v,rfl⟩ := (site G).surjective x
  change rep (table G) (site G v)=rep (table G) (point G (tag G ((site G).symm (site G v))))
  rw [Equiv.symm_apply_apply]
  rcases v with u|⟨e,j⟩
  · rfl
  · let g := atCorner G e
    have A : g (.inl false)=g (.inr 1) :=
      cross G e 0 1 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    have B : g (.inr 0)=g (.inl true) :=
      cross G e 1 2 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    have C : g (.inr 1)=g (.inr 2) :=
      cross G e 2 3 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    have D : g (.inr 3)=g (.inr 0) :=
      cross G e 5 0 1 2 0 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    have P : g (.inr 4)=g (.inr 5) :=
      cross G e 0 6 0 1 2 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    fin_cases j
    · exact B
    · exact A.symm
    · exact C.symm.trans A.symm
    · exact D.trans B
    · rfl
    · exact P.symm

def classEquiv (G : Table 2) (simple : SimpleRows G) : KleinOctantSATAxisClassEnumeration.Rep (table G) ≃ Key G where
  toFun r := key G r.val
  invFun z := rep (table G) (point G z)
  left_inv r := by
    obtain ⟨x,rfl⟩ := onto (table G) r
    change rep (table G) (point G (key G ((classes (table G))[x])))=_
    rw [KleinOctantSATBipyramidClassKeys.key_class G simple]
    exact (to_point G x).symm
  right_inv z := (KleinOctantSATBipyramidClassKeys.key_class G simple (point G z)).trans (point_key G z)

theorem count (G : Table 2) (simple : SimpleRows G) :
    (representatives (table G)).card=G.vertices+G.rows := by
  simpa [KleinOctantSATAxisClassEnumeration.Rep,Key] using Fintype.card_congr (classEquiv G simple)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidClassCount
