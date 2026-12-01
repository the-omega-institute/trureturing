/- GID: D5/S3/Topology/QuantitativeFillings/CertificateTransfer
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/CertificateTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Finite counted contractions of the same indexed nerve loop transfer to source fillings. -/

module
public import D5.S3.Topology.QuantitativeFillings.Canonicalization
public import D5.S3.Topology.QuantitativeFillings.MemberFillings
public import D5.S3.Topology.QuantitativeFillings.StutterNormalization
import Lean.Elab.Tactic.Omega

/-! The transfer is by induction on a supplied finite certificate, and uses
the actual three-short-loop construction for every charged nerve triangle. -/
@[expose] public section
namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance (V : Type*) : DecidableEq V := Classical.decEq V
variable {V I : Type*} {K : PreAbstractSimplicialComplex V}
variable {Y : I → PreAbstractSimplicialComplex V} {D1 D2 R : ℕ}

namespace CoverData
variable (G : CoverData (K := K) Y D1 D2 R)

/-- Every supplied nerve deformation is simulated by actual source moves. -/
theorem lift_deformation {i j : Vertex (nerve (K := K) Y)}
    {p q : FacePath (nerve (K := K) Y) i j} {a : ℕ} (d : Deformation p q a) :
    ∃ n, n ≤ 3 * R * a ∧ Deformation (G.lift p) (G.lift q) n := by
  induction d with
  | refl p => exact ⟨0, by simp, .refl _⟩
  | stutter i =>
    refine ⟨0, by simp, ?_⟩
    simpa only [lift, Hom.toPath, Path.nil_comp, edgeLift] using
      Deformation.cancel (G.basePath i.val (pairPoint (stay i)) (pairPoint_left (stay i)))
  | backtrack e =>
    refine ⟨0, by simp, ?_⟩
    simpa only [G.lift_comp, lift, Hom.toPath, Path.nil_comp, G.edgeLift_reverse] using
      Deformation.cancel (G.edgeLift e)
  | triangle e f g hxy hyz hxz hf =>
    obtain ⟨n, hn, hd⟩ := G.lifted_triangle e f g hf
    exact ⟨n, by simpa using hn, by
      simpa only [G.lift_comp, lift, Hom.toPath, Path.nil_comp] using hd⟩
  | @symm x y p q a d ih =>
    obtain ⟨n, hn, hd⟩ := ih
    exact ⟨n, hn, hd.symm⟩
  | @trans x y p q r a b d e ih je =>
    obtain ⟨n, hn, hd⟩ := ih
    obtain ⟨m, hm, he⟩ := je
    exact ⟨n + m, by rw [Nat.mul_add]; omega, hd.trans he⟩
  | context l r d ih =>
    obtain ⟨n, hn, hd⟩ := ih
    exact ⟨n, hn, by simpa only [G.lift_comp] using hd.context (G.lift l) (G.lift r)⟩

/-- The finite-certificate conclusion concerns exactly the Q chosen by
canonicalization, for every supplied contraction bound a, including a = 0. -/
theorem finite_certificate_transfer
    (vertexCover : ∀ x : Vertex K, ∃ i, ({x.val} : Finset V) ∈ Y i)
    (edgeCover : ∀ {x y : Vertex K} (e : x ⟶ y), ∃ i, ({x.val, y.val} : Finset V) ∈ Y i)
    {x : Vertex K} (p : FacePath K x x) :
    ∃ (i : Vertex (nerve (K := K) Y)) (Q : FacePath (nerve (K := K) Y) i i)
      (C : FacePath K x (G.center i.val)),
      Q.length ≤ p.length ∧
      (∃ n, n ≤ 3 * R * p.length ∧ Deformation p ((C.comp (G.lift Q)).comp C.reverse) n) ∧
      ∀ a : ℕ, Fills Q a → Fills p (3 * R * (p.length + a)) := by
  obtain ⟨i, Q, C, n, hQ, hn, hc⟩ := G.canonical_loop vertexCover edgeCover p
  refine ⟨i, Q, C, hQ, ⟨n, hn, hc⟩, ?_⟩
  intro a ha
  obtain ⟨b, hb, hd⟩ := ha
  obtain ⟨m, hm, hl⟩ := G.lift_deformation hd
  have hcon : Deformation (G.lift Q) .nil m := by simpa only [lift] using hl
  refine ⟨n + m, ?_, hc.trans (hcon.conjugate C)⟩
  have hm' : m ≤ 3 * R * a := hm.trans (Nat.mul_le_mul_left _ hb)
  rw [Nat.mul_add]
  omega

/-- The chosen nerve loop contains no consecutive equal indices. Its own
supplied contraction, rather than a contraction of a different loop, is used. -/
theorem normalized_transfer
    (vertexCover : ∀ x : Vertex K, ∃ i, ({x.val} : Finset V) ∈ Y i)
    (edgeCover : ∀ {x y : Vertex K} (e : x ⟶ y), ∃ i, ({x.val, y.val} : Finset V) ∈ Y i)
    {x : Vertex K} (p : FacePath K x x) :
    ∃ (i : Vertex (nerve (K := K) Y)) (Q : FacePath (nerve (K := K) Y) i i)
      (C : FacePath K x (G.center i.val)),
      NoStutters Q ∧ Q.length ≤ p.length ∧
      (∃ n, n ≤ 3 * R * p.length ∧ Deformation p ((C.comp (G.lift Q)).comp C.reverse) n) ∧
      ∀ a : ℕ, Fills Q a → Fills p (3 * R * (p.length + a)) := by
  obtain ⟨i, Q, C, hQ, hc, ht⟩ := G.finite_certificate_transfer vertexCover edgeCover p
  obtain ⟨n, hn, hd⟩ := hc
  obtain ⟨m, hm, he⟩ := G.lift_deformation (eraseStutters_deformation Q)
  have hm' : m = 0 := by simpa using Nat.eq_zero_of_le_zero (by simpa using hm)
  subst m
  refine ⟨i, eraseStutters Q, C, eraseStutters_noStutters Q,
    (eraseStutters_length Q).trans hQ, ⟨n, hn, ?_⟩, ?_⟩
  · simpa only [Nat.add_zero] using hd.trans (he.context C C.reverse)
  · intro a ha
    obtain ⟨b, hb, h⟩ := ha
    apply ht a
    exact ⟨b, hb, by simpa only [Nat.zero_add] using (eraseStutters_deformation Q).trans h⟩

#print axioms lift_deformation
#print axioms finite_certificate_transfer
#print axioms normalized_transfer
end CoverData

/-- Source-faithful finite-certificate counted-nerve transfer. All choices of
centers and symmetric pair points precede the quantifier over source loops.
Local short contractions are certificates in the native actual subcomplex.
There is no global finiteness, connectivity or intermediate-length premise. -/
theorem counted_nerve_filling_transfer
    (subcomplex : ∀ i, Y i ≤ K)
    (nonempty : ∀ i, ∃ u : Vertex K, ({u.val} : Finset V) ∈ Y i)
    (memberPaths : ∀ i (u v : Vertex K), ({u.val} : Finset V) ∈ Y i →
      ({v.val} : Finset V) ∈ Y i →
      ∃ p : FacePath K u v, Supported (Y i) p ∧ p.length ≤ D1)
    (intersectionPaths : ∀ i j (u v : Vertex K),
      ({u.val} : Finset V) ∈ Y i → ({u.val} : Finset V) ∈ Y j →
      ({v.val} : Finset V) ∈ Y i → ({v.val} : Finset V) ∈ Y j →
      ∃ p : FacePath K u v, Supported (Y i) p ∧ Supported (Y j) p ∧ p.length ≤ D2)
    (localFillings : ∀ i, LocalShortFillings (Y i) (2 * D1 + 2 * D2 + 1) R)
    (vertexCover : ∀ x : Vertex K, ∃ i, ({x.val} : Finset V) ∈ Y i)
    (edgeCover : ∀ {x y : Vertex K} (e : x ⟶ y), ∃ i, ({x.val, y.val} : Finset V) ∈ Y i) :
    ∃ G : CoverData (K := K) Y D1 D2 R,
    ∀ (x : Vertex K) (p : FacePath K x x),
    ∃ (i : Vertex (nerve (K := K) Y)) (Q : FacePath (nerve (K := K) Y) i i)
      (C : FacePath K x (G.center i.val)),
      NoStutters Q ∧ Q.length ≤ p.length ∧
      (∃ n, n ≤ 3 * R * p.length ∧ Deformation p ((C.comp (G.lift Q)).comp C.reverse) n) ∧
      ∀ a : ℕ, Fills Q a → Fills p (3 * R * (p.length + a)) := by
  let G : CoverData (K := K) Y D1 D2 R := {
    subcomplex := subcomplex
    nonempty := nonempty
    memberPaths := memberPaths
    intersectionPaths := intersectionPaths
    shortFillings := fun i => shortFillings_of_local (subcomplex i) (localFillings i) }
  exact ⟨G, fun _ p => G.normalized_transfer vertexCover edgeCover p⟩

#print axioms counted_nerve_filling_transfer
end
end D5.S3.Topology.QuantitativeFillings
