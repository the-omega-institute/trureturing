/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntervalNetwork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntervalNetwork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attaching the four terminal collars to the copied top of a uniquely filled interval layer preserves every original matching configuration and its exact monomial. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntervalCochain
import D5.S3.Geometry.AngularReadouts.KleinOctantMatchingPolynomial

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntervalNetwork
open KleinOctantExactOne KleinOctantBareLinks KleinOctantIntervalCochain KleinOctantPortNetwork
open KleinOctantMatchingWiring KleinOctantMatchingPolynomial
open ExactOneMatchingSupport (Edges)
set_option autoImplicit false
variable {L R : Type*} {n : ℕ}

abbrev Layers (L R : Type*) := (L → Layer (ZMod 4)) × (R → Layer (ZMod 4))

private def attach (c : State) (a : Layer (ZMod 4)) : State := ⟨topEdges a,c.collars⟩

def lifted (c : Charts L R) : Layers L R :=
  (fun i => copy (edgeValue (c.1 i).core),fun j => copy (edgeValue (c.2 j).core))

def Fits (w : Wiring L R) (b : Bits L R) (c : Charts L R) (a : Layers L R) :=
  (∀ i, flat (edgeValue (c.1 i).core) (a.1 i)) ∧ (∀ j, flat (edgeValue (c.2 j).core) (a.2 j)) ∧
  FitsNetwork w b (fun i => attach (c.1 i) (a.1 i),fun j => attach (c.2 j) (a.2 j))

theorem fits_iff (w : Wiring L R) (b : Bits L R) (c : Charts L R) (a : Layers L R) :
    Fits w b c a ↔ FitsNetwork w b c ∧ a=lifted c := by
  have copied (v : State) : attach v (copy (edgeValue v.core))=v := by rfl
  constructor
  · rintro ⟨l,r,network⟩
    obtain rfl : a=lifted c := Prod.ext (funext (fun i => (flat_iff ..).mp (l i)))
      (funext (fun j => (flat_iff ..).mp (r j)))
    exact ⟨by simpa only [lifted,copied] using network,rfl⟩
  · rintro ⟨network,rfl⟩
    exact ⟨fun _ => (flat_iff ..).mpr rfl,fun _ => (flat_iff ..).mpr rfl,
      by simpa only [lifted,copied] using network⟩

abbrev Thick (E : Edges n) (d : bounded E) :=
  {v : (Bits (Fin n) (Fin n) × Charts (Fin n) (Fin n)) × Layers (Fin n) (Fin n) //
    Fits (compile E d) v.1.1 v.1.2 v.2}

def forget (E : Edges n) (d : bounded E) : Thick E d ≃ Config E d where
  toFun v := ⟨v.val.1,((fits_iff ..).mp v.property).1⟩
  invFun v := ⟨(v.val,lifted v.val.2),(fits_iff ..).mpr ⟨v.property,rfl⟩⟩
  left_inv v := Subtype.ext (Prod.ext rfl ((fits_iff ..).mp v.property).2.symm)
  right_inv _ := rfl

noncomputable def matching (E : Edges n) (d : bounded E) : Matching E ≃ Thick E d :=
  (matchingCharts E d).trans (forget E d).symm

noncomputable local instance matchFinite (E : Edges n) : Fintype (Matching E) := Fintype.ofFinite _
noncomputable local instance oldFinite (E : Edges n) (d : bounded E) : Fintype (Config E d) :=
  Fintype.ofEquiv _ (matchingCharts E d)
noncomputable local instance thickFinite (E : Edges n) (d : bounded E) : Fintype (Thick E d) :=
  Fintype.ofEquiv _ (forget E d).symm

theorem weighted {S : Type*} [CommSemiring S] (E : Edges n) (d : bounded E) (A : Matrix (Fin n) (Fin n) S) :
    (∑ v : Thick E d, weight E d A v.val.1.1)=ExactOneMatchingWeights.total E A := by
  calc
    _ = ∑ v : Config E d, weight E d A v.val.1 := (forget E d).sum_comp (fun v => weight E d A v.val.1)
    _ = _ := value_eq E d A

end D5.S3.Geometry.AngularReadouts.KleinOctantIntervalNetwork
