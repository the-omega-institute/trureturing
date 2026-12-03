/- GID: D5/S3/Topology/QuantitativeFillings/ChamberConeRepair
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/ChamberConeRepair
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.AlgebraicTopology.SimplicialComplex.Basic]
   utility: none
   digest: Chamber symmetry averages one actual cone reconstruction with incidence weights. -/

import D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Incidence measures use unordered actual faces. Only actual vertices are finite.
All paths and counted contractions are fixed before the coefficient group. -/

set_option Elab.async false

namespace D5.S3.Topology.QuantitativeFillings.ChamberConeRepair

open BarycentricGraphDistance (Vertex oneSkeleton)
open ActualFaceRelators Quiver
open scoped BigOperators Pointwise

universe u v w
noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α
local instance classicalProp (p : Prop) : Decidable p := Classical.propDecidable p

variable {V : Type u} {K : PreAbstractSimplicialComplex V}

/-- An unordered face with `k` actual vertices. -/
abbrev Faces (K : PreAbstractSimplicialComplex V) (k : ℕ) :=
  {s : Finset (Vertex K) // s.image Subtype.val ∈ K ∧ s.card = k}

instance [Fintype (Vertex K)] (k : ℕ) : Fintype (Faces K k) :=
  Fintype.ofFinite _

/-- Purity in dimension `d`: every actual face lies in a `(d+1)`-vertex face. -/
def Pure (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ s : Finset (Vertex K), s.image Subtype.val ∈ K →
    ∃ c : Faces K (d + 1), s ⊆ c.val

variable {Γ : Type w} [Group Γ] [MulAction Γ (Vertex K)]

/-- A group action preserving actual faces; inverse elements supply the converse. -/
structure SimplicialAction (K : PreAbstractSimplicialComplex V) (Γ : Type w)
    [Group Γ] [MulAction Γ (Vertex K)] : Prop where
  preserves : ∀ (a : Γ) (s : Finset (Vertex K)),
    s.image Subtype.val ∈ K → (a • s).image Subtype.val ∈ K

namespace SimplicialAction

variable (A : SimplicialAction K Γ)

/-- The induced permutation of unordered actual faces. -/
def onFaces (a : Γ) (k : ℕ) : Faces K k ≃ Faces K k where
  toFun s := ⟨a • s.val, A.preserves a s.val s.property.1,
    (Finset.card_smul_finset a s.val).trans s.property.2⟩
  invFun s := ⟨a⁻¹ • s.val, A.preserves a⁻¹ s.val s.property.1,
    (Finset.card_smul_finset a⁻¹ s.val).trans s.property.2⟩
  left_inv s := Subtype.ext (inv_smul_smul a s.val)
  right_inv s := Subtype.ext (smul_inv_smul a s.val)

@[simp] private theorem onFaces_val (a : Γ) (k : ℕ) (s : Faces K k) :
    (A.onFaces a k s).val = a • s.val := rfl

@[simp] private theorem onFaces_mul (a b : Γ) (k : ℕ) (s : Faces K k) :
    A.onFaces (a * b) k s = A.onFaces a k (A.onFaces b k s) :=
  Subtype.ext (mul_smul a b s.val)

end SimplicialAction

section Finite
variable [Fintype (Vertex K)]

/-- The normalized chamber-incidence weight, with cardinality convention `k=i+1`. -/
def weight (K : PreAbstractSimplicialComplex V) [Fintype (Vertex K)]
    (d k : ℕ) (s : Faces K k) : ℚ :=
  (∑ c : Faces K (d + 1), if s.val ⊆ c.val then (1 : ℚ) else 0) /
    ((Fintype.card (Faces K (d + 1)) : ℚ) * (d + 1).choose k)

private theorem weight_nonneg (d k : ℕ) (s : Faces K k) : 0 ≤ weight K d k s := by
  unfold weight
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem weight_invariant (A : SimplicialAction K Γ) (a : Γ)
    (d k : ℕ) (s : Faces K k) :
    weight K d k (A.onFaces a k s) = weight K d k s := by
  unfold weight
  congr 1
  exact Fintype.sum_equiv (A.onFaces a⁻¹ (d + 1)) _ _ (fun c => by
    simp only [SimplicialAction.onFaces_val, Finset.smul_finset_subset_iff]
    rfl)

private theorem subfaces_card (d k : ℕ) (hk : 0 < k) (c : Faces K (d + 1)) :
    (Finset.univ.filter (fun s : Faces K k => s.val ⊆ c.val)).card = (d + 1).choose k := by
  have hf : ∀ s ∈ c.val.powersetCard k, s.image Subtype.val ∈ K := by
    intro s hs
    have h := Finset.mem_powersetCard.mp hs
    apply (K.isRelLowerSet_faces c.property.1).2
    · exact Finset.image_subset_image h.1
    · exact Finset.image_nonempty.mpr (Finset.card_pos.mp (h.2 ▸ hk))
  calc
    _ = (c.val.powersetCard k).card := by
      apply Finset.card_bij (fun s _ => s.val)
      · intro s hs
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hs).2, s.property.2⟩
      · intro s hs t ht h
        exact Subtype.ext h
      · intro s hs
        exact ⟨⟨s, hf s hs, (Finset.mem_powersetCard.mp hs).2⟩,
          by simp [Finset.mem_powersetCard.mp hs], rfl⟩
    _ = _ := by rw [Finset.card_powersetCard, c.property.2]

private theorem sum_weight (d k : ℕ) (hk : 0 < k) (hkd : k ≤ d + 1)
    [Nonempty (Faces K (d + 1))] : ∑ s : Faces K k, weight K d k s = 1 := by
  have hc : (Fintype.card (Faces K (d + 1)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hb : ((d + 1).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkd).ne'
  unfold weight
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs (c : Faces K (d + 1)) :
      (∑ s : Faces K k, if s.val ⊆ c.val then (1 : ℚ) else 0) = (d + 1).choose k := by
    have h := subfaces_card d k hk c
    exact_mod_cast (show (∑ s : Faces K k, if s.val ⊆ c.val then 1 else 0) =
      (d + 1).choose k by simpa using h)
  simp_rw [hs]
  simp [hc, hb]

private theorem transitive_sum (A : SimplicialAction K Γ) [Fintype Γ]
    (d : ℕ) (transitive : ∀ c c' : Faces K (d + 1),
      ∃ a : Γ, A.onFaces a (d + 1) c = c')
    (F : Faces K (d + 1) → ℚ) (c₀ : Faces K (d + 1)) :
    (Fintype.card (Faces K (d + 1)) : ℚ) *
        (∑ a : Γ, F (A.onFaces a (d + 1) c₀)) =
      (Fintype.card Γ : ℚ) * ∑ c, F c := by
  have hc (c : Faces K (d + 1)) :
      (∑ a : Γ, F (A.onFaces a (d + 1) c)) =
        ∑ a : Γ, F (A.onFaces a (d + 1) c₀) := by
    obtain ⟨b, rfl⟩ := transitive c₀ c
    simp_rw [← SimplicialAction.onFaces_mul]
    exact Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun _ => rfl)
  calc
    _ = ∑ c : Faces K (d + 1), ∑ a : Γ, F (A.onFaces a (d + 1) c) := by
      simp_rw [hc]; simp
    _ = ∑ a : Γ, ∑ c : Faces K (d + 1), F (A.onFaces a (d + 1) c) :=
      Finset.sum_comm
    _ = _ := by
      have h (a : Γ) : (∑ c, F (A.onFaces a (d + 1) c)) = ∑ c, F c :=
        Fintype.sum_equiv (A.onFaces a (d + 1)) _ _ (fun _ => rfl)
      simp_rw [h]; simp

private theorem incidence_sum (d k : ℕ) (f : Faces K k → ℚ) :
    (∑ c : Faces K (d + 1), ∑ s : Faces K k, if s.val ⊆ c.val then f s else 0) =
      ((Fintype.card (Faces K (d + 1)) : ℚ) * (d + 1).choose k) *
        ∑ s, weight K d k s * f s := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold weight
  by_cases h : (Fintype.card (Faces K (d + 1)) : ℚ) * (d + 1).choose k = 0
  · rcases mul_eq_zero.mp h with hc | hk
    · have : IsEmpty (Faces K (d + 1)) := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hc)
      simp
    · have hk' : (d + 1).choose k = 0 := by exact_mod_cast hk
      have he : ∀ c : Faces K (d + 1), ¬ s.val ⊆ c.val := by
        intro c hsc
        have := Finset.card_le_card hsc
        rw [s.property.2, c.property.2] at this
        exact (Nat.choose_pos this).ne' hk'
      simp [he, h]
  · rw [← mul_assoc, mul_div_cancel₀ _ h]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp

private theorem transported_face_sum_le (A : SimplicialAction K Γ) [Fintype Γ]
    (d : ℕ) (pure : Pure K d)
    (transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, A.onFaces a (d + 1) c = c')
    (f : Faces K 3 → ℚ) (hf : ∀ t, 0 ≤ f t) (t : Faces K 3) :
    (∑ a : Γ, f (A.onFaces a 3 t)) ≤
      (Fintype.card Γ : ℚ) * (d + 1).choose 3 * ∑ s, weight K d 3 s * f s := by
  obtain ⟨c₀, htc⟩ := pure t.val t.property.1
  let F : Faces K (d + 1) → ℚ := fun c =>
    ∑ s : Faces K 3, if s.val ⊆ c.val then f s else 0
  have hpoint (a : Γ) : f (A.onFaces a 3 t) ≤ F (A.onFaces a (d + 1) c₀) := by
    have hs : (A.onFaces a 3 t).val ⊆ (A.onFaces a (d + 1) c₀).val :=
      Finset.smul_finset_subset_smul_finset htc
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun s : Faces K 3 => if s.val ⊆ (A.onFaces a (d + 1) c₀).val then f s else 0)
      (fun s _ => by split_ifs <;> simp [hf]) (Finset.mem_univ (A.onFaces a 3 t))
    simpa only [ite_eq_left hs] using h
  have hn : 0 < (Fintype.card (Faces K (d + 1)) : ℚ) := by
    let : Nonempty (Faces K (d + 1)) := ⟨c₀⟩
    exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ ≤ (Fintype.card (Faces K (d + 1)) : ℚ) * ∑ a : Γ, F (A.onFaces a (d + 1) c₀) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hpoint a)) hn.le
    _ = (Fintype.card Γ : ℚ) * ∑ c, F c := transitive_sum A d transitive F c₀
    _ = _ := by
      dsimp [F]
      rw [incidence_sum]
      ring

end Finite

/-- A native cone whose contraction count charges only genuine actual triangle moves. -/
structure Cone (K : PreAbstractSimplicialComplex V) (R : ℕ) where
  base : Vertex K
  path : (x : Vertex K) → FacePath K base x
  at_base : path base = .nil
  fills : ∀ (a b : Vertex K) (e : a ⟶ b), a ≠ b →
    ∃ n ≤ R, Deformation (((path a).comp e.toPath).comp (path b).reverse) .nil n

/-- An orientation-independent edge agreement predicate. -/
def EdgeGood {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (φ : Vertex K → H) (s : Faces K 2) : Prop :=
  ∀ a b, s.val = {a,b} → g a b = (φ a)⁻¹ * φ b

/-- An orientation-independent actual triangle flatness predicate. -/
def TriangleGood {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (s : Faces K 3) : Prop :=
  ∀ a b c, s.val = {a,b,c} → g a b * g b c * g c a = 1

/-- Edge disagreement is zero or one on each unordered actual edge. -/
def edgeError {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (φ : Vertex K → H) (s : Faces K 2) : ℚ :=
  if EdgeGood g φ s then 0 else 1

/-- Defect is zero or one on each unordered actual triangular face. -/
def triangleDefect {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (s : Faces K 3) : ℚ := if TriangleGood g s then 0 else 1

/-- The incidence-weighted edge error of one common vertex potential. -/
def error [Fintype (Vertex K)] {H : Type v} [Group H] (d : ℕ) (g : Vertex K → Vertex K → H)
    (φ : Vertex K → H) : ℚ := ∑ s : Faces K 2, weight K d 2 s * edgeError g φ s

/-- The incidence-weighted defect on unordered actual triangular faces. -/
def defect [Fintype (Vertex K)] {H : Type v} [Group H] (d : ℕ) (g : Vertex K → Vertex K → H) : ℚ :=
  ∑ s : Faces K 3, weight K d 3 s * triangleDefect g s

private def endpoints (s : Faces K 2) :
    {p : Vertex K × Vertex K // p.1 ≠ p.2 ∧ s.val = {p.1,p.2}} :=
  Classical.indefiniteDescription _ (show ∃ p : Vertex K × Vertex K, p.1 ≠ p.2 ∧ s.val = {p.1,p.2} by
    obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp s.property.2
    exact ⟨(a,b),hab,he⟩)

private def edgeArrow (s : Faces K 2) : (endpoints s).val.1 ⟶ (endpoints s).val.2 :=
  ⟨by simpa [(endpoints s).property.2] using s.property.1⟩

private def triangleFace (t : ActualTriangle K) : Faces K 3 :=
  ⟨{t.a,t.b,t.c}, by simpa using t.face, by simp [t.ab, t.ac, t.bc]⟩

private theorem triangle_good_iff {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    (t : ActualTriangle K) :
    TriangleGood g (triangleFace t) ↔ g t.a t.b * g t.b t.c * g t.c t.a = 1 := by
  constructor
  · intro h
    exact h t.a t.b t.c rfl
  · intro h x y z hxyz
    have edge (a b : Vertex K) (hab : a ≠ b) (ha : a ∈ (triangleFace t).val)
        (hb : b ∈ (triangleFace t).val) : (oneSkeleton K).Adj a b := by
      refine ⟨hab, (K.isRelLowerSet_faces t.face).2 ?_ (by simp)⟩
      simpa only [triangleFace, Finset.image_insert, Finset.image_singleton] using
        (Finset.image_subset_image (show ({a,b} : Finset (Vertex K)) ⊆ {t.a,t.b,t.c}
          by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨ha,hb⟩)
          : ({a,b} : Finset (Vertex K)).image Subtype.val ⊆ _)
    have rab := rev t.a t.b (edge _ _ t.ab (by simp [triangleFace]) (by simp [triangleFace]))
    have rbc := rev t.b t.c (edge _ _ t.bc (by simp [triangleFace]) (by simp [triangleFace]))
    have rca := rev t.c t.a (edge _ _ t.ac.symm (by simp [triangleFace]) (by simp [triangleFace]))
    have hca : g t.c t.a = (g t.a t.b * g t.b t.c)⁻¹ := by
      calc
        _ = (g t.a t.b * g t.b t.c)⁻¹ *
            (g t.a t.b * g t.b t.c * g t.c t.a) := by group
        _ = _ := by rw [h]; simp
    have hx : x = t.a ∨ x = t.b ∨ x = t.c := by
      have : x ∈ (triangleFace t).val := hxyz ▸ (by simp)
      simpa [triangleFace] using this
    have hy : y = t.a ∨ y = t.b ∨ y = t.c := by
      have : y ∈ (triangleFace t).val := hxyz ▸ (by simp)
      simpa [triangleFace] using this
    have hz : z = t.a ∨ z = t.b ∨ z = t.c := by
      have : z ∈ (triangleFace t).val := hxyz ▸ (by simp)
      simpa [triangleFace] using this
    have ha : t.a ∈ ({x,y,z} : Finset (Vertex K)) := hxyz ▸ (by simp [triangleFace])
    have hb : t.b ∈ ({x,y,z} : Finset (Vertex K)) := hxyz ▸ (by simp [triangleFace])
    have hc : t.c ∈ ({x,y,z} : Finset (Vertex K)) := hxyz ▸ (by simp [triangleFace])
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl
    all_goals first
      | solve | simp [t.ab, t.ac, t.bc, t.ab.symm, t.ac.symm, t.bc.symm] at ha hb hc
      | rw [rab, rbc, rca, hca]; group
      | rw [rab, rbc, hca]; group
      | rw [rab, rca, hca]; group
      | rw [rbc, rca, hca]; group
      | rw [hca]; group

private theorem edge_good_iff {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (φ : Vertex K → H)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    (s : Faces K 2) :
    EdgeGood g φ s ↔ g (endpoints s).val.1 (endpoints s).val.2 =
      (φ (endpoints s).val.1)⁻¹ * φ (endpoints s).val.2 := by
  let a := (endpoints s).val.1
  let b := (endpoints s).val.2
  have hab : a ≠ b := (endpoints s).property.1
  have hs : s.val = {a,b} := (endpoints s).property.2
  constructor
  · intro h
    exact h a b hs
  · intro h x y hxy
    change g a b = (φ a)⁻¹ * φ b at h
    have hx : x = a ∨ x = b := by
      have : x ∈ ({a,b} : Finset (Vertex K)) := hs ▸ hxy ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hy : y = a ∨ y = b := by
      have : y ∈ ({a,b} : Finset (Vertex K)) := hs ▸ hxy ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have := s.property.2
      rw [hxy] at this
      simp at this
    · exact h
    · rw [rev a b ⟨hab, by simpa [hs] using s.property.1⟩, h]
      group
    · have := s.property.2
      rw [hxy] at this
      simp at this

private theorem path_reverse_weight {H : Type v} [Group H]
    (g : Vertex K → Vertex K → H) (self : ∀ a, g a a = 1)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹)
    {a b : Vertex K} (p : FacePath K a b) :
    p.reverse.weightOfEPs g = (p.weightOfEPs g)⁻¹ := by
  induction p with
  | nil => simp [Path.weightOfEPs_nil]
  | @cons x y p e ih =>
    have he : g y x = (g x y)⁻¹ := by
      by_cases h : x = y
      · subst y; simp [self]
      · exact rev x y ⟨h,e.down⟩
    change ((reverse e).toPath.comp p.reverse).weightOfEPs g = _
    simp only [Path.weightOfEPs_comp, Hom.toPath, Path.weightOfEPs_cons,
      Path.weightOfEPs_nil, one_mul, ih, he, mul_inv_rev]

section Certificates
variable [LinearOrder V] {R : ℕ}

private theorem cone_certificate (C : Cone K R) (s : Faces K 2) :
    ∃ L : List (Occurrence K), L.length ≤ R ∧
      ∀ (H : Type v) [Group H] (g : Vertex K → Vertex K → H),
        (∀ a, g a a = 1) →
        (∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹) →
        (L.map (evaluatedFactor g)).prod =
          (C.path (endpoints s).val.1).weightOfEPs g *
          g (endpoints s).val.1 (endpoints s).val.2 *
          ((C.path (endpoints s).val.2).weightOfEPs g)⁻¹ := by
  obtain ⟨n, hn, hd⟩ := C.fills _ _ (edgeArrow s) (endpoints s).property.1
  obtain ⟨L,hl,_,he⟩ := signed_actual_face_factorization hd
  refine ⟨L, hl ▸ hn, ?_⟩
  intro H _ g self rev
  simpa only [Path.weightOfEPs_comp, Hom.toPath, Path.weightOfEPs_cons,
    Path.weightOfEPs_nil, one_mul, mul_one, inv_one, path_reverse_weight g self rev]
    using he H g self rev

private def certificates (C : Cone K R) (s : Faces K 2) : List (Occurrence K) :=
  Classical.choose (cone_certificate.{u,v} C s)

private theorem certificates_length (C : Cone K R) (s : Faces K 2) :
    (certificates.{u,v} C s).length ≤ R := (Classical.choose_spec (cone_certificate C s)).1

private theorem certificates_evaluate (C : Cone K R) (s : Faces K 2)
    {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (self : ∀ a, g a a = 1)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹) :
    ((certificates.{u,v} C s).map (evaluatedFactor g)).prod =
      (C.path (endpoints s).val.1).weightOfEPs g *
        g (endpoints s).val.1 (endpoints s).val.2 *
        ((C.path (endpoints s).val.2).weightOfEPs g)⁻¹ :=
  (Classical.choose_spec (cone_certificate C s)).2 H g self rev

private theorem certificate_error_le (C : Cone K R) (s : Faces K 2)
    {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (self : ∀ a, g a a = 1)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹) :
    edgeError g (fun x => (C.path x).weightOfEPs g) s ≤
      ((certificates.{u,v} C s).map (fun o => triangleDefect g (triangleFace o.triangle))).sum := by
  let L := certificates.{u,v} C s
  have hn (o : Occurrence K) : 0 ≤ triangleDefect g (triangleFace o.triangle) := by
    unfold triangleDefect
    split_ifs <;> norm_num
  by_cases hgood : EdgeGood g (fun x => (C.path x).weightOfEPs g) s
  · simp only [edgeError, ite_eq_left hgood]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hx
    exact hn o
  · have hprod : (L.map (evaluatedFactor g)).prod ≠ 1 := by
      intro hp
      apply hgood
      apply (edge_good_iff g _ rev s).mpr
      have he := certificates_evaluate C s g self rev
      change (L.map (evaluatedFactor g)).prod = _ at he
      rw [hp] at he
      calc
        _ = ((C.path (endpoints s).val.1).weightOfEPs g)⁻¹ *
            ((C.path (endpoints s).val.1).weightOfEPs g *
              g (endpoints s).val.1 (endpoints s).val.2 *
              ((C.path (endpoints s).val.2).weightOfEPs g)⁻¹) *
            (C.path (endpoints s).val.2).weightOfEPs g := by group
        _ = _ := by rw [← he]; group
    obtain ⟨x,hx,hxne⟩ := List.exists_mem_ne_one_of_prod_ne_one hprod
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hx
    have hbad : ¬ TriangleGood g (triangleFace o.triangle) := by
      intro ht
      have hz := (triangle_good_iff g rev o.triangle).mp ht
      apply hxne
      simp [evaluatedFactor, signed, hz]
    have hone : triangleDefect g (triangleFace o.triangle) = 1 := by
      simp [triangleDefect, hbad]
    simp only [edgeError, ite_eq_right hgood]
    rw [← hone]
    apply List.single_le_sum _ _ (List.mem_map.mpr ⟨o,ho,rfl⟩)
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact hn q

end Certificates

/-- The pullback observes one fixed labeling under a simplicial permutation. -/
def pullback {H : Type v} [Group H] (g : Vertex K → Vertex K → H) (a : Γ) :
    Vertex K → Vertex K → H := fun x y => g (a • x) (a • y)

/-- Forward evaluation of all paths of a fixed cone. -/
def potential {H : Type v} [Group H] {R : ℕ} (C : Cone K R)
    (g : Vertex K → Vertex K → H) (x : Vertex K) : H := (C.path x).weightOfEPs g

/-- The potential decoded from the transported cone paths, at every vertex simultaneously. -/
def decode {H : Type v} [Group H] {R : ℕ} (C : Cone K R)
    (g : Vertex K → Vertex K → H) (a : Γ) (x : Vertex K) : H :=
  potential C (pullback g a) (a⁻¹ • x)

private theorem action_adj (A : SimplicialAction K Γ) (a : Γ)
    {x y : Vertex K} (h : (oneSkeleton K).Adj x y) :
    (oneSkeleton K).Adj (a • x) (a • y) := by
  refine ⟨(MulAction.injective a).ne h.1, ?_⟩
  have he := A.preserves a {x,y} (by simpa using h.2)
  simpa only [Finset.smul_finset_insert, Finset.smul_finset_singleton,
    Finset.image_insert, Finset.image_singleton] using he

private theorem edge_error_pullback (A : SimplicialAction K Γ)
    {H : Type v} [Group H] {R : ℕ} (C : Cone K R)
    (g : Vertex K → Vertex K → H) (a : Γ) (s : Faces K 2) :
    edgeError g (decode C g a) (A.onFaces a 2 s) =
      edgeError (pullback g a) (potential C (pullback g a)) s := by
  have hh : EdgeGood g (decode C g a) (A.onFaces a 2 s) ↔
      EdgeGood (pullback g a) (potential C (pullback g a)) s := by
    constructor
    · intro h x y hxy
      have ht : (A.onFaces a 2 s).val = {a • x, a • y} := by
        simp [SimplicialAction.onFaces, hxy,
          Finset.smul_finset_insert, Finset.smul_finset_singleton]
      have hh := h (a • x) (a • y) ht
      change g (a • x) (a • y) =
        (potential C (pullback g a) (a⁻¹ • (a • x)))⁻¹ *
          potential C (pullback g a) (a⁻¹ • (a • y)) at hh
      rw [inv_smul_smul, inv_smul_smul] at hh
      exact hh
    · intro h x y hxy
      have ht : s.val = {a⁻¹ • x, a⁻¹ • y} := by
        have := congrArg (fun t : Finset (Vertex K) => a⁻¹ • t) hxy
        simpa [SimplicialAction.onFaces, Finset.smul_finset_insert,
          Finset.smul_finset_singleton] using this
      simpa only [decode, pullback, smul_inv_smul] using h (a⁻¹ • x) (a⁻¹ • y) ht
  simp only [edgeError, hh]

private theorem triangle_defect_pullback (A : SimplicialAction K Γ)
    {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (a : Γ) (s : Faces K 3) :
    triangleDefect (pullback g a) s = triangleDefect g (A.onFaces a 3 s) := by
  have hh : TriangleGood g (A.onFaces a 3 s) ↔ TriangleGood (pullback g a) s := by
    constructor
    · intro h x y z hxyz
      exact h (a • x) (a • y) (a • z) (by simp [SimplicialAction.onFaces, hxyz,
        Finset.smul_finset_insert, Finset.smul_finset_singleton])
    · intro h x y z hxyz
      have ht : s.val = {a⁻¹ • x,a⁻¹ • y,a⁻¹ • z} := by
        have := congrArg (fun t : Finset (Vertex K) => a⁻¹ • t) hxyz
        simpa [SimplicialAction.onFaces, Finset.smul_finset_insert,
          Finset.smul_finset_singleton] using this
      simpa only [pullback, smul_inv_smul] using h (a⁻¹ • x) (a⁻¹ • y) (a⁻¹ • z) ht
  simp only [triangleDefect, hh]

private theorem error_reindex [Fintype (Vertex K)] (A : SimplicialAction K Γ)
    {H : Type v} [Group H] {R : ℕ} (C : Cone K R)
    (d : ℕ) (g : Vertex K → Vertex K → H) (a : Γ) :
    error d g (decode C g a) =
      ∑ s : Faces K 2, weight K d 2 s *
        edgeError (pullback g a) (potential C (pullback g a)) s := by
  unfold error
  calc
    _ = ∑ s : Faces K 2, weight K d 2 (A.onFaces a 2 s) *
        edgeError g (decode C g a) (A.onFaces a 2 s) :=
      (Fintype.sum_equiv (A.onFaces a 2) _ _ (fun _ => rfl)).symm
    _ = _ := by simp_rw [weight_invariant, edge_error_pullback]

section JointEstimate
variable [Fintype (Vertex K)] [Fintype Γ] [LinearOrder V]
  {R d : ℕ}

private theorem occurrence_sum_le (A : SimplicialAction K Γ) (pure : Pure K d)
    (transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, A.onFaces a (d + 1) c = c')
    {H : Type v} [Group H] (g : Vertex K → Vertex K → H) (L : List (Occurrence K)) :
    (∑ a : Γ, (L.map (fun o =>
      triangleDefect (pullback g a) (triangleFace o.triangle))).sum) ≤
      (L.length : ℚ) * ((Fintype.card Γ : ℚ) * (d + 1).choose 3 * defect d g) := by
  induction L with
  | nil => simp
  | cons o L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib]
    have ht := transported_face_sum_le A d pure transitive (triangleDefect g)
      (fun t => by unfold triangleDefect; split_ifs <;> norm_num) (triangleFace o.triangle)
    simp_rw [triangle_defect_pullback A] at ⊢
    change (∑ a : Γ, triangleDefect g (A.onFaces a 3 (triangleFace o.triangle))) +
      (∑ a : Γ, (L.map (fun o => triangleDefect g
        (A.onFaces a 3 (triangleFace o.triangle)))).sum) ≤ _
    simp_rw [triangle_defect_pullback A] at ih
    dsimp [defect] at ⊢ ih
    linarith

/-- The joint estimate uses the same labeling, occurrence family and whole potential
for every edge. No edgewise choice of the group element occurs. -/
private theorem joint_weighted_error_sum_le (A : SimplicialAction K Γ) (hd : 2 ≤ d)
    (pure : Pure K d) [Nonempty (Faces K (d + 1))]
    (transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, A.onFaces a (d + 1) c = c')
    (C : Cone K R) {H : Type v} [Group H] (g : Vertex K → Vertex K → H)
    (self : ∀ a, g a a = 1)
    (rev : ∀ a b, (oneSkeleton K).Adj a b → g b a = (g a b)⁻¹) :
    (∑ a : Γ, error d g (decode C g a)) ≤
      (Fintype.card Γ : ℚ) * (d + 1).choose 3 * R * defect d g := by
  have hnonneg : 0 ≤ (Fintype.card Γ : ℚ) * (d + 1).choose 3 * defect d g := by
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (weight_nonneg d 3 t)
      (by unfold triangleDefect; split_ifs <;> norm_num)
  calc
    _ ≤ ∑ a : Γ, ∑ s : Faces K 2, weight K d 2 s *
        ((certificates.{u,v} C s).map (fun o =>
          triangleDefect (pullback g a) (triangleFace o.triangle))).sum := by
      apply Finset.sum_le_sum
      intro a _
      rw [error_reindex A C]
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg d 2 s)
      apply certificate_error_le C s (pullback g a)
      · intro x; exact self _
      · intro x y hxy
        exact rev _ _ (action_adj A a hxy)
    _ = ∑ s : Faces K 2, weight K d 2 s * ∑ a : Γ,
        ((certificates.{u,v} C s).map (fun o =>
          triangleDefect (pullback g a) (triangleFace o.triangle))).sum := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ s : Faces K 2, weight K d 2 s *
        ((R : ℚ) * ((Fintype.card Γ : ℚ) * (d + 1).choose 3 * defect d g)) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg d 2 s)
      exact (occurrence_sum_le A pure transitive g (certificates C s)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast certificates_length C s) hnonneg)
    _ = _ := by
      rw [← Finset.sum_mul, sum_weight d 2 (by omega) (by omega)]
      ring

end JointEstimate

/-- Edge data have values only on actual nondegenerate oriented edges. -/
structure EdgeLabeling (K : PreAbstractSimplicialComplex V) (H : Type v) [Group H] where
  value : (a b : Vertex K) → (oneSkeleton K).Adj a b → H
  reversal : ∀ a b (h : (oneSkeleton K).Adj a b), value b a h.symm = (value a b h)⁻¹

/-- Extend edge-only data by one on stutters and nonedges. -/
def EdgeLabeling.extend {H : Type v} [Group H] (g : EdgeLabeling K H)
    (a b : Vertex K) : H := if h : (oneSkeleton K).Adj a b then g.value a b h else 1

/-- A chamber-transitive finite pure actual complex with a bounded native cone admits
one common nonabelian reconstruction with the original incidence-weighted product bound.
The coefficient group can be infinite; `R=0` is included. -/
theorem exists_weighted_common_potential [Fintype (Vertex K)] [Finite Γ]
    (d : ℕ) (hd : 2 ≤ d) (A : SimplicialAction K Γ) (pure : Pure K d)
    [Nonempty (Faces K (d + 1))]
    (transitive : ∀ c c' : Faces K (d + 1), ∃ a : Γ, A.onFaces a (d + 1) c = c')
    (R : ℕ) (C : Cone K R) (H : Type v) [Group H] (g : EdgeLabeling K H) :
    ∃ φ : Vertex K → H,
      error d g.extend φ ≤ ((d + 1).choose 3 : ℚ) * R * defect d g.extend := by
  let : Fintype Γ := Fintype.ofFinite Γ
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  have self : ∀ a, g.extend a a = 1 := by
    intro a
    simp [EdgeLabeling.extend, oneSkeleton]
  have rev : ∀ a b, (oneSkeleton K).Adj a b → g.extend b a = (g.extend a b)⁻¹ := by
    intro a b h
    rw [EdgeLabeling.extend, dite_eq_left h.symm, EdgeLabeling.extend, dite_eq_left h]
    exact g.reversal a b h
  have hsum := joint_weighted_error_sum_le A hd pure transitive C g.extend self rev
  have havg : (𝔼 a : Γ, error d g.extend (decode C g.extend a)) ≤
      ((d + 1).choose 3 : ℚ) * R * defect d g.extend := by
    rw [Fintype.expect_eq_sum_div_card]
    apply (div_le_iff₀ (show 0 < (Fintype.card Γ : ℚ) by exact_mod_cast Fintype.card_pos)).mpr
    calc
      _ ≤ _ := hsum
      _ = _ := by ring
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty havg
  exact ⟨decode C g.extend a,ha⟩

#print axioms exists_weighted_common_potential

end
end D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
