/- GID: D5/S3/Topology/QuantitativeFillings/ActualFaceRelators
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/ActualFaceRelators
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Quiver.Path.Weight]
   utility: none
   digest: Counted deformations give exact signed actual-face certificates before coefficients. -/


import D5.S3.Topology.QuantitativeFillings.CountedDeformation
import D5.S3.Combinatorics.Graph.Chordal.ChordalGroupCoefficient
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Signed face occurrences retain their actual ordered vertices and multiplicities.
The free group has one generator for each increasing nondegenerate actual edge.
No finiteness, flag, chordality or connectivity hypothesis is imposed. -/

set_option Elab.async false

namespace D5.S3.Topology.QuantitativeFillings.ActualFaceRelators

open BarycentricGraphDistance (Vertex oneSkeleton)
open SimpleGraph.GroupCoefficient Quiver

universe u v
variable {V : Type u} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
noncomputable section
local instance actualFaceDecidableEq (W : Type*) : DecidableEq W := Classical.decEq W

/-- An ordered genuine triangular face, including its actual-face proof. -/
structure ActualTriangle (K : PreAbstractSimplicialComplex V) where
  a : Vertex K
  b : Vertex K
  c : Vertex K
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  face : ({a.val, b.val, c.val} : Finset V) ∈ K

/-- Increasing actual edges; the bottom graph removes no edge. -/
abbrev Edge (K : PreAbstractSimplicialComplex V) := Generator (oneSkeleton K) ⊥

/-- The universal group of actual unoriented nondegenerate edges. -/
abbrev EdgeGroup (K : PreAbstractSimplicialComplex V) := FreeGroup (Edge K)

/-- The original signed universal edge gain, including value one on the diagonal. -/
abbrev edgeWord (a b : Vertex K) : EdgeGroup K := freeGain (oneSkeleton K) ⊥ a b

/-- Forward multiplication along the native quiver path. -/
def word {x y : Vertex K} (p : FacePath K x y) : EdgeGroup K :=
  p.weightOfEPs edgeWord

/-- The boundary uses the ordered vertices of this actual face. -/
def boundary (t : ActualTriangle K) : EdgeGroup K :=
  edgeWord t.a t.b * edgeWord t.b t.c * edgeWord t.c t.a

/-- One occurrence: a conjugator, an actual ordered face, and a negative-sign bit. -/
structure Occurrence (K : PreAbstractSimplicialComplex V) where
  conjugator : EdgeGroup K
  triangle : ActualTriangle K
  negative : Bool

/-- False means exponent +1; true means exponent -1. -/
def signed {H : Type*} [Group H] (negative : Bool) (r : H) : H :=
  if negative then r⁻¹ else r

/-- Evaluate one occurrence in the free edge group. -/
def factor (s : Occurrence K) : EdgeGroup K :=
  s.conjugator * signed s.negative (boundary s.triangle) * s.conjugator⁻¹

private theorem edgeWord_self (a : Vertex K) : edgeWord a a = 1 := by
  classical
  simp [edgeWord, freeGain]

private theorem factor_flip (s : Occurrence K) :
    factor { s with negative := !s.negative } = (factor s)⁻¹ := by
  cases s with
  | mk c t e => cases e <;> simp [factor, signed] <;> group

private theorem factor_conj (c : EdgeGroup K) (s : Occurrence K) :
    factor { s with conjugator := c * s.conjugator } = c * factor s * c⁻¹ := by
  dsimp [factor]
  group

private theorem free_certificate {x y : Vertex K} {p q : FacePath K x y} {n : ℕ}
    (d : Deformation p q n) :
    ∃ L : List (Occurrence K), L.length = n ∧ (L.map factor).prod = word p * (word q)⁻¹ := by
  induction d with
  | refl p => exact ⟨[], rfl, by simp⟩
  | stutter x =>
    refine ⟨[], rfl, ?_⟩
    simp [word, Hom.toPath, Path.weightOfEPs_cons, Path.weightOfEPs_nil, edgeWord_self]
  | @backtrack x y e =>
    refine ⟨[], rfl, ?_⟩
    simp only [List.map_nil, List.prod_nil, word, Path.weightOfEPs_comp,
      Hom.toPath, Path.weightOfEPs_cons, Path.weightOfEPs_nil, one_mul, inv_one]
    rw [show edgeWord y x = (edgeWord x y)⁻¹ from freeGain_rev x y]
    simp
  | @triangle x y z e f g hxy hyz hxz hf =>
    refine ⟨[⟨1, ⟨x,y,z,hxy,hyz,hxz,hf⟩, false⟩], rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      factor, signed, Bool.false_eq_true, ↓reduceIte, one_mul, inv_one, mul_one,
      boundary, word, Path.weightOfEPs_comp, Hom.toPath,
      Path.weightOfEPs_cons, Path.weightOfEPs_nil]
    rw [show edgeWord z x = (edgeWord x z)⁻¹ from freeGain_rev x z]
  | @symm x y p q n d ih =>
    obtain ⟨L, hl, he⟩ := ih
    refine ⟨L.reverse.map (fun s => { s with negative := !s.negative }), by simp [hl], ?_⟩
    simp only [List.map_map, Function.comp_def, factor_flip, List.map_reverse]
    have hinv : (L.map (fun s => (factor s)⁻¹)).reverse.prod =
        (L.map factor).prod⁻¹ := by
      simpa only [List.map_map, Function.comp_def] using
        (List.prod_inv_reverse (L.map factor)).symm
    rw [hinv, he]
    group
  | trans d e ih ik =>
    obtain ⟨L, hl, he⟩ := ih
    obtain ⟨M, hm, hf⟩ := ik
    refine ⟨L ++ M, by simp [hl, hm], ?_⟩
    rw [List.map_append, List.prod_append, he, hf]
    group
  | context l r d ih =>
    obtain ⟨L, hl, he⟩ := ih
    refine ⟨L.map (fun s => { s with conjugator := word l * s.conjugator }),
      by simp [hl], ?_⟩
    simp only [List.map_map, Function.comp_def, factor_conj]
    have hmap := List.prod_hom (L.map factor) (MulAut.conj (word l)).toMonoidHom
    change ((L.map factor).map (fun z => word l * z * (word l)⁻¹)).prod =
      word l * (L.map factor).prod * (word l)⁻¹ at hmap
    simp only [List.map_map, Function.comp_def] at hmap
    rw [hmap, he]
    simp only [word, Path.weightOfEPs_comp]
    group

/-- Evaluate universal generators using increasing edges of a compatible labeling. -/
def evaluation {H : Type v} [Group H] (g : Vertex K → Vertex K → H) : EdgeGroup K →* H :=
  FreeGroup.lift (fun e : Edge K => g e.val.1 e.val.2)

/-- Evaluate the same occurrence, retaining the face and its sign. -/
def evaluatedFactor {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (s : Occurrence K) : H :=
  evaluation g s.conjugator *
    signed s.negative (g s.triangle.a s.triangle.b *
      g s.triangle.b s.triangle.c * g s.triangle.c s.triangle.a) *
    (evaluation g s.conjugator)⁻¹

private theorem eval_edge {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (hself : ∀ a, g a a = 1)
    (hrev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    {a b : Vertex K} (e : a ⟶ b) : evaluation g (edgeWord a b) = g a b := by
  classical
  by_cases h : a = b
  · subst b
    simp [edgeWord_self, hself]
  · exact eval_freeGain g hrev (by simp) a b ⟨h, e.down⟩

private theorem eval_word {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (hself : ∀ a, g a a = 1)
    (hrev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    {x y : Vertex K} (p : FacePath K x y) :
    evaluation g (word p) = p.weightOfEPs g := by
  induction p with
  | nil => simp [word, Path.weightOfEPs_nil]
  | cons p e ih =>
    simpa only [word, Path.weightOfEPs_cons, map_mul, eval_edge g hself hrev e]
      using congrArg (fun h => h * g _ _) ih

private def triangleEdge (t : ActualTriangle K) : t.a ⟶ t.b := by
  refine ⟨(K.isRelLowerSet_faces t.face).2 ?_ (Finset.insert_nonempty _ _)⟩
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  tauto

private theorem eval_factor {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (hself : ∀ a, g a a = 1)
    (hrev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    (s : Occurrence K) : evaluation g (factor s) = evaluatedFactor g s := by
  let t := s.triangle
  have eab := triangleEdge t
  have ebc : t.b ⟶ t.c := ⟨(K.isRelLowerSet_faces t.face).2
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
    (Finset.insert_nonempty _ _)⟩
  have eca : t.c ⟶ t.a := ⟨(K.isRelLowerSet_faces t.face).2
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto)
    (Finset.insert_nonempty _ _)⟩
  have hab := eval_edge g hself hrev eab
  have hbc := eval_edge g hself hrev ebc
  have hca := eval_edge g hself hrev eca
  change evaluation g (s.conjugator * signed s.negative
    (edgeWord t.a t.b * edgeWord t.b t.c * edgeWord t.c t.a) * s.conjugator⁻¹) = _
  cases hsign : s.negative <;>
    simp [signed, evaluatedFactor, hsign, map_mul, map_inv, hab, hbc, hca, t]

/-- A native deformation has exactly its charged number of signed actual-face occurrences.
The single free-group list is selected before every coefficient group and labeling. -/
theorem signed_actual_face_factorization {x y : Vertex K} {p q : FacePath K x y} {n : ℕ}
    (d : Deformation p q n) :
    ∃ L : List (Occurrence K), L.length = n ∧
      (L.map factor).prod = word p * (word q)⁻¹ ∧
      ∀ (H : Type v) [Group H] (g : Vertex K → Vertex K → H),
        (∀ a, g a a = 1) →
        (∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹) →
        (L.map (evaluatedFactor g)).prod = p.weightOfEPs g * (q.weightOfEPs g)⁻¹ := by
  obtain ⟨L, hl, he⟩ := free_certificate d
  refine ⟨L, hl, he, ?_⟩
  intro H _ g hself hrev
  have h := congrArg (evaluation g) he
  simpa only [map_mul, map_inv, MonoidHom.map_list_prod, List.map_map,
    Function.comp_def, eval_factor g hself hrev, eval_word g hself hrev] using h

end
end D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
