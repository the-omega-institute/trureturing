/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical map induces an equivalence of satisfying assignments and accepted rational arrays. Over any commutative semiring the sum of arbitrary weights pulled through this map preserves multiplicity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseWeights
set_option autoImplicit false

open KleinOctantEndpointLifts KleinOctantClauseBits KleinOctantClauseReduction TernarySupportTransfer
variable {m n : ℕ}
theorem injective (s : Clauses m n) (pos : Fin (m+1) → Bool) : Function.Injective (encode s pos) := by
  intro x y eq
  have e := root_read s pos x
  rw [eq,root_read] at e
  apply word_inj
  exact_mod_cast (show (readWord x:ℚ)=readWord y by linarith only [e])

abbrev Solutions (s : Clauses m n) (pos : Fin (m+1) → Bool) := {x : Bits n // ∀ i, sat (pos i) (s i) x}
abbrev Arrays (s : Clauses m n) (pos : Fin (m+1) → Bool) :=
  {a : Fin (m+1) → Array107 ℚ // keeps s pos a}

noncomputable def correspond (s : Clauses m n) (pos : Fin (m+1) → Bool) (ne : ∀ i, 0<full (s i)) :
    Solutions s pos ≃ Arrays s pos := by
  classical
  let f (x : Solutions s pos) : Arrays s pos := ⟨encode s pos x.val,(bijection s pos ne _).2
    ⟨x.val,⟨x.property,rfl⟩,fun _ h => (injective s pos h.2).symm⟩⟩
  exact Equiv.ofBijective f ⟨fun x y e => Subtype.ext (injective s pos (congrArg Subtype.val e)),by
    intro a
    obtain ⟨x,⟨ok,e⟩,_⟩ := (bijection s pos ne _).1 a.property
    exact ⟨⟨x,ok⟩,Subtype.ext e.symm⟩⟩

theorem weighted {R : Type*} [CommSemiring R] (s : Clauses m n) (pos : Fin (m+1) → Bool)
    (ne : ∀ i, 0<full (s i)) (W : (Fin (m+1) → Array107 ℚ) → R) :
    let E := correspond s pos ne
    letI : Fintype (Solutions s pos) := Fintype.ofFinite _
    letI : Fintype (Arrays s pos) := Fintype.ofEquiv _ E
    ∑ a : Arrays s pos, W a.val = ∑ x : Solutions s pos, W (encode s pos x.val) := by
  let : Fintype (Solutions s pos) := Fintype.ofFinite _
  let : Fintype (Arrays s pos) := Fintype.ofEquiv _ (correspond s pos ne)
  exact ((correspond s pos ne).sum_comp (fun a => W a.val)).symm


end D5.S3.Geometry.AngularReadouts.KleinOctantClauseWeights
