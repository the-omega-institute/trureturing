/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRootQueryEncoding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRootQueryEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A dense bit encoding of an arbitrary marked root query parses back to its mask and edge. For the count reduction the total number of bits written across all nonadaptive queries has an explicit quartic bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRootQueryEncoding
set_option autoImplicit false

open Complexity KleinOctantSATOneEdgeCancellation KleinOctantSATRootOracle
open KleinOctantSATCountingQueries
variable {q : ℕ}

def cells (E : Mask q) : List Bool :=
  List.ofFn fun k : Fin (q*q) => let ij := finProdFinEquiv.symm k; E ij.1 ij.2

/-- The order and two marked coordinates are unary, followed by the dense square. -/
def encode (x : Query q) : List Bool :=
  SAT.writeNat q ++ SAT.writeNat x.2.1.val ++ SAT.writeNat x.2.2.val ++ cells x.1

def decode (input : List Bool) : Option ((k : ℕ) × Query k) := do
  let (k,w) ← SAT.readNat input
  let (i,w) ← SAT.readNat w
  let (j,bits) ← SAT.readNat w
  if hi : i<k then
    if hj : j<k then
      if len : bits.length=k*k then
        let E : Mask k := fun r c => bits.get ((finProdFinEquiv (r,c)).cast len.symm)
        return ⟨k,E,⟨i,hi⟩,⟨j,hj⟩⟩
      else none
    else none
  else none

theorem roundtrip (x : Query q) : decode (encode x)=some ⟨q,x⟩ := by
  rcases x with ⟨E,i,j⟩
  simp [encode,decode,cells,List.append_assoc,i.isLt,j.isLt]
  funext r c
  change E (finProdFinEquiv.symm (finProdFinEquiv (r,c))).1 (finProdFinEquiv.symm (finProdFinEquiv (r,c))).2=E r c
  rw [Equiv.symm_apply_apply]

theorem bit_length (x : Query q) :
    (encode x).length=q*q+q+x.2.1.val+x.2.2.val+3 := by
  simp only [encode,cells,List.length_append,List.length_ofFn,SATBounds.writeNat_length]
  omega

theorem bound (x : Query q) : (encode x).length≤q*q+3*q+1 := by
  rw [bit_length]
  have := x.2.1.isLt
  have := x.2.2.isLt
  omega

def answer (word : List Bool) : Option (Option ℚ) :=
  (decode word).map fun x => response x.2

theorem encoded_queries (E : Mask q) :
    ((requests E).map encode).map answer=((requests E).map response).map some := by
  simp [answer,List.map_map,Function.comp_def,roundtrip]

theorem total_bits (E : Mask q) :
    (((requests E).map encode).map List.length).sum≤q*q*(q*q+3*q+1) := by
  have sum (xs : List (Query q)) :
      ((xs.map encode).map List.length).sum≤xs.length*(q*q+3*q+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (bound x) ih).trans_eq (by ring)
  exact (sum _).trans (Nat.mul_le_mul_right _ (request_bound E))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATRootQueryEncoding
