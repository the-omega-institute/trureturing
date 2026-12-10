/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedFaceBallot
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedFaceBallot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Use two bits per vertex to represent the three legal axes and one spare code. Extend the legal witness weights by zero and prove that the sum over all raw candidates equals the face polynomial at unit external weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePairReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceBallot
open Complexity MvPolynomial Finset
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATSharedAxisFaces (Axis Legal)
open KleinOctantSATAxisFacePropagation (Solution)
open KleinOctantSATFirstTrueSignedFile (Address polynomial)
open KleinOctantSATFirstTruePairReadout (value)
set_option autoImplicit false

abbrev Candidate (t : Table 3) := Fin t.vertices → Fin 4
def axis (j : Fin 4) : Axis := ⟨j.val%3,Nat.mod_lt _ (by decide)⟩
def usable (t : Table 3) (a : Candidate t) :=
  (∀ i,(a i).val<3) ∧ ∀ j,Legal (t.atIndex j) (axis ∘ a)
instance (t : Table 3) (a : Candidate t) : Decidable (usable t a) := by
  unfold usable Legal Function.Injective
  infer_instance

def coloring (t : Table 3) : {a : Candidate t // usable t a} ≃ Solution t.atIndex where
  toFun a := ⟨axis ∘ a.val,a.property.2⟩
  invFun z := by
    let a : Candidate t := fun i => (z.val i).castSucc
    have original : axis ∘ a=z.val := by
      funext i; apply Fin.ext; exact Nat.mod_eq_of_lt (z.val i).isLt
    exact ⟨a,fun i => (z.val i).isLt,original ▸ z.property⟩
  left_inv a := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.mod_eq_of_lt (a.property.1 i)
  right_inv z := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.mod_eq_of_lt (z.val i).isLt

def fieldWeight (t : Table 3) (ks : List ℕ) (p : Address t) : ℚ :=
  value (fun _ _ => 1) ((ks[(finProdFinEquiv p).val]?).getD 0)
def charge (t : Table 3) (ks : List ℕ) (a : Candidate t) : ℚ :=
  if usable t a then ∏ i,fieldWeight t ks (i,axis (a i)) else 0

theorem total (t : Table 3) (ks : List ℕ) :
    ∑ a, charge t ks a = MvPolynomial.eval (fieldWeight t ks) (polynomial t) := by
  classical
  let h (a : Candidate t) := ∏ i, fieldWeight t ks (i,axis (a i))
  change (∑ a, if usable t a then h a else 0)=_
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=usable t) _ (by intro a; simp) h]
  simp only [polynomial,map_sum,map_prod,eval_X]
  exact (coloring t).sum_comp (fun z => ∏ i, fieldWeight t ks (i,z.val i))

theorem charge_cases (t : Table 3) (ks : List ℕ) (a : Candidate t) :
    charge t ks a=0 ∨ charge t ks a=1 ∨ charge t ks a= -1 := by
  unfold charge
  split_ifs
  · apply Finset.prod_induction _ (fun x : ℚ => x=0 ∨ x=1 ∨ x= -1)
    · rintro x y (rfl|rfl|rfl) (rfl|rfl|rfl) <;> norm_num
    · simp
    · intro i _
      unfold fieldWeight value
      split_ifs <;> simp
  · simp

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceBallot
