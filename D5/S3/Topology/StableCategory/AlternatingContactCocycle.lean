/- GID: D5/S3/Topology/StableCategory/AlternatingContactCocycle
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AlternatingContactCocycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed edge cochains rule out alternating contacts under ordinary subdivision. -/

import D5.S3.Topology.BarycentricBaseRigidity
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation

/-! Closed edge cochains and the alternating-contact obstruction for Question 6.3. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AlternatingContactCocycle

open BarycentricGraphDistance (Face)
open BarycentricNeighborhoodIteration (iteratedAmbient)
open BarycentricBaseRigidity (sd)

universe u

noncomputable section

local instance classicalDecEq (X : Type u) : DecidableEq X := Classical.decEq X

variable {V : Type u} {K : PreAbstractSimplicialComplex V}

/-- Every symmetric, zero-diagonal edge cochain with zero sum on each triangle has
a vertex potential. The pair and triple tests allow repeated vertices. -/
def EdgeCochainExactness (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ (w : V → V → ZMod 2),
    (∀ x y, w x y = w y x) →
    (∀ x, w x x = 0) →
    (∀ x y z, ({x, y, z} : Finset V) ∈ K → w x y + w y z + w z x = 0) →
    ∃ g : V → ZMod 2, ∀ x y, ({x, y} : Finset V) ∈ K → w x y = g x + g y

private theorem eq_of_sum_zero {a b : ZMod 2} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self b)

/-- If adjoining `a` to any face of `K` gives another face, evaluation at `a`
gives a potential for every closed edge cochain. -/
theorem exactness_of_cone (a : V) (ha : ∀ s ∈ K, insert a s ∈ K) :
    EdgeCochainExactness K := by
  intro w hsymm _ htriangle
  refine ⟨w a, ?_⟩
  intro x y hxy
  have h := htriangle a x y (ha {x, y} hxy)
  rw [hsymm y a, add_comm (w a x) (w x y), add_assoc] at h
  exact eq_of_sum_zero h

private def vertexFace {S : Face K} {x : V} (hx : x ∈ S.val) : Face K :=
  ⟨{x}, (K.isRelLowerSet_faces S.property).2
    (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)⟩

private theorem vertexFace_le {S : Face K} {x : V} (hx : x ∈ S.val) :
    vertexFace hx ≤ S :=
  Finset.singleton_subset_iff.mpr hx

private theorem pair_mem (S : Face K) {x y : V} (hx : x ∈ S.val) (hy : y ∈ S.val) :
    ({x, y} : Finset V) ∈ K :=
  (K.isRelLowerSet_faces S.property).2
    (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
    (Finset.insert_nonempty x {y})

private theorem chain_triangle [DecidableEq (Face K)] {A B C : Face K} (hAB : A ≤ B) (hBC : B ≤ C) :
    ({A, B, C} : Finset (Face K)) ∈ sd K := by
  refine ⟨Finset.insert_nonempty _ _, ?_, fun F _ => F.property⟩
  simp only [Finset.coe_insert, Finset.coe_singleton]
  have hchain : IsChain (· < ·) ({B, C} : Set (Face K)) := by
    apply IsChain.singleton.insert
    intro F hF hne
    rw [Set.mem_singleton_iff.mp hF] at hne ⊢
    exact Or.inl (lt_of_le_of_ne hBC hne)
  apply hchain.insert
  intro F hF hne
  rcases Set.mem_insert_iff.mp hF with rfl | hF
  · exact Or.inl (lt_of_le_of_ne hAB hne)
  · rw [Set.mem_singleton_iff.mp hF] at hne ⊢
    exact Or.inl (lt_of_le_of_ne (hAB.trans hBC) hne)

private theorem chain_add [DecidableEq (Face K)] {w : Face K → Face K → ZMod 2}
    (hsymm : ∀ S T, w S T = w T S)
    (htriangle : ∀ A B C, ({A, B, C} : Finset (Face K)) ∈ sd K →
      w A B + w B C + w C A = 0)
    {A B C : Face K} (hAB : A ≤ B) (hBC : B ≤ C) :
    w A B + w B C = w A C := by
  have h := htriangle A B C (chain_triangle hAB hBC)
  rw [hsymm C A] at h
  exact eq_of_sum_zero h

/-- Exactness transfers from `K` to its ordinary barycentric subdivision. -/
theorem exactness_sd (hK : EdgeCochainExactness K) : EdgeCochainExactness (sd K) := by
  classical
  letI : DecidableEq (Face K) := classicalDecEq (Face K)
  intro w hsymm hdiag htriangle
  let w₀ (x y : V) : ZMod 2 :=
    if hxy : ({x, y} : Finset V) ∈ K then
      let E : Face K := ⟨{x, y}, hxy⟩
      w (vertexFace (S := E) (x := x) (Finset.mem_insert_self _ _)) E +
        w (vertexFace (S := E) (x := y)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) E
    else 0
  -- Either endpoint can reach a containing face through the face spanned by the pair.
  have w₀_on_face (S : Face K) {x y : V} (hx : x ∈ S.val) (hy : y ∈ S.val) :
      w₀ x y = w (vertexFace hx) S + w (vertexFace hy) S := by
    have hxy := pair_mem S hx hy
    let E : Face K := ⟨{x, y}, hxy⟩
    have hES : E ≤ S := Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hxE : x ∈ E.val := Finset.mem_insert_self _ _
    have hyE : y ∈ E.val := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hxchain := chain_add hsymm htriangle (vertexFace_le hxE) hES
    have hychain := chain_add hsymm htriangle (vertexFace_le hyE) hES
    calc
      w₀ x y = w (vertexFace hxE) E + w (vertexFace hyE) E := by
        simp only [w₀, dite_eq_left hxy, E]
      _ = (w (vertexFace hxE) S + w E S) + (w (vertexFace hyE) S + w E S) := by
        have cancel (u v : ZMod 2) : (u + v) + v = u := by
          rw [add_assoc, ZModModule.add_self, add_zero]
        simp only [← hxchain, ← hychain, cancel]
      _ = w (vertexFace hx) S + w (vertexFace hy) S := by
        rw [add_comm (w (vertexFace hyE) S) (w E S)]
        exact ZModModule.add_add_add_cancel (w (vertexFace hxE) S) (w E S) (w (vertexFace hyE) S)
  have hsymm₀ (x y : V) : w₀ x y = w₀ y x := by
    by_cases hxy : ({x, y} : Finset V) ∈ K
    · let E : Face K := ⟨{x, y}, hxy⟩
      have hx : x ∈ E.val := Finset.mem_insert_self _ _
      have hy : y ∈ E.val := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [w₀_on_face E hx hy, w₀_on_face E hy hx, add_comm]
    · have hyx : ¬ ({y, x} : Finset V) ∈ K := by
        rwa [Finset.pair_comm y x]
      simp only [w₀, dite_eq_right hxy, dite_eq_right hyx]
  have hdiag₀ (x : V) : w₀ x x = 0 := by
    by_cases hxx : ({x, x} : Finset V) ∈ K
    · let E : Face K := ⟨{x, x}, hxx⟩
      have hx : x ∈ E.val := Finset.mem_insert_self _ _
      exact (w₀_on_face E hx hx).trans (ZModModule.add_self _)
    · simp only [w₀, dite_eq_right hxx]
  have htriangle₀ (x y z : V) (hxyz : ({x, y, z} : Finset V) ∈ K) :
      w₀ x y + w₀ y z + w₀ z x = 0 := by
    let S : Face K := ⟨{x, y, z}, hxyz⟩
    have hx : x ∈ S.val := Finset.mem_insert_self _ _
    have hy : y ∈ S.val := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz : z ∈ S.val :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [w₀_on_face S hx hy, w₀_on_face S hy hz, w₀_on_face S hz hx]
    rw [ZModModule.add_add_add_cancel, add_comm (w (vertexFace hz) S) (w (vertexFace hx) S),
      ZModModule.add_self]
  obtain ⟨g, hg⟩ := hK w₀ hsymm₀ hdiag₀ htriangle₀
  let pick (S : Face K) : V := Classical.choose (K.isRelLowerSet_faces S.property).1
  have pick_mem (S : Face K) : pick S ∈ S.val :=
    Classical.choose_spec (K.isRelLowerSet_faces S.property).1
  let G (S : Face K) : ZMod 2 := g (pick S) + w (vertexFace (pick_mem S)) S
  -- The old potential makes the formula for G independent of the chosen vertex.
  have G_eq (S : Face K) {x : V} (hx : x ∈ S.val) :
      G S = g x + w (vertexFace hx) S := by
    have h := (hg (pick S) x (pair_mem S (pick_mem S) hx)).symm.trans
      (w₀_on_face S (pick_mem S) hx)
    apply eq_of_sum_zero
    change (g (pick S) + w (vertexFace (pick_mem S)) S) + (g x + w (vertexFace hx) S) = 0
    rw [add_add_add_comm, h, ZModModule.add_self]
  have hordered (S T : Face K) (hST : S ≤ T) : w S T = G S + G T := by
    have hS := pick_mem S
    have hT : pick S ∈ T.val := hST hS
    have hchain := chain_add hsymm htriangle (vertexFace_le hS) hST
    rw [G_eq S hS, G_eq T hT]
    change w S T = (g (pick S) + w (vertexFace hS) S) + (g (pick S) + w (vertexFace hS) T)
    rw [← hchain, add_add_add_comm, ZModModule.add_self, zero_add,
      ← add_assoc, ZModModule.add_self, zero_add]
  refine ⟨G, ?_⟩
  intro S T hST
  by_cases h : S = T
  · subst T
    rw [hdiag, ZModModule.add_self]
  · have hcomp : S < T ∨ T < S :=
      hST.2.1 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h
    rcases hcomp with hlt | hlt
    · exact hordered S T hlt.le
    · calc
        w S T = w T S := hsymm S T
        _ = G T + G S := hordered T S hlt.le
        _ = G S + G T := add_comm _ _

/-- Exactness survives any finite number of ordinary barycentric subdivisions. -/
theorem exactness_iteratedAmbient (hK : EdgeCochainExactness K) (n : ℕ) :
    EdgeCochainExactness (iteratedAmbient K n).2 := by
  induction n with
  | zero => exact hK
  | succ n ih => exact exactness_sd ih


end

/-- The alternating four contacts of Question 6.3 give a closed `ZMod 2` edge cochain
with no vertex potential on the ambient edges. -/
theorem exists_nonexact_of_alternating_contacts {V : Type*} (E A B : V → V → Prop)
    (Triangle : V → V → V → Prop) (a b : V → Bool)
    (hAE : ∀ ⦃x y⦄, A x y → E x y) (hBE : ∀ ⦃x y⦄, B x y → E x y)
    (symmA : ∀ ⦃x y⦄, A x y → A y x)
    (ha : ∀ ⦃x y⦄, A x y → a x = a y)
    (hb : ∀ ⦃x y⦄, B x y → b x = b y)
    (hTriangle : ∀ ⦃x y z⦄, Triangle x y z →
      (A x y ∧ A y z ∧ A z x) ∨ (B x y ∧ B y z ∧ B z x))
    (p00 p01 p11 p10 : V)
    (ha00 : a p00 = false) (hb00 : b p00 = false)
    (ha01 : a p01 = false) (hb01 : b p01 = true)
    (ha11 : a p11 = true) (hb11 : b p11 = true)
    (ha10 : a p10 = true) (hb10 : b p10 = false)
    (pathA00_01 : Relation.ReflTransGen A p00 p01)
    (pathB01_11 : Relation.ReflTransGen B p01 p11)
    (pathA11_10 : Relation.ReflTransGen A p11 p10)
    (pathB10_00 : Relation.ReflTransGen B p10 p00) :
    ∃ ω : V → V → ZMod 2,
      (∀ x, ω x x = 0) ∧ (∀ x y, ω x y = ω y x) ∧
      (∀ ⦃x y z⦄, Triangle x y z → ω x y + ω y z + ω z x = 0) ∧
      ¬ ∃ g : V → ZMod 2, ∀ ⦃x y⦄, E x y → ω x y = g x + g y := by
  have zeroNeOne : (0 : ZMod 2) ≠ 1 := by decide
  classical
  let ψ (v : V) : ZMod 2 := if a v = false ∧ b v = false then 1 else 0
  let ω (x y : V) : ZMod 2 := if A x y then 0 else ψ x + ψ y
  have twoZero : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have addSelf (s : ZMod 2) : s + s = 0 := by
    rw [← two_mul, twoZero, zero_mul]
  have omegaA ⦃x y⦄ (hxy : A x y) : ω x y = 0 := by
    simp only [ω, ite_eq_left hxy]
  have omegaB ⦃x y⦄ (hxy : B x y) : ω x y = ψ x + ψ y := by
    by_cases hAxy : A x y
    · have hpsi : ψ x = ψ y := by
        simp only [ψ, ha hAxy, hb hxy]
      rw [omegaA hAxy, hpsi, addSelf]
    · simp only [ω, ite_eq_right hAxy]
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : A x x
    · exact omegaA h
    · simp only [ω, ite_eq_right h, addSelf]
  · intro x y
    by_cases hxy : A x y
    · rw [omegaA hxy, omegaA (symmA hxy)]
    · have hyx : ¬ A y x := fun h => hxy (symmA h)
      simp only [ω, ite_eq_right hxy, ite_eq_right hyx]
      exact add_comm _ _
  · intro x y z hxyz
    rcases hTriangle hxyz with ⟨hxy, hyz, hzx⟩ | ⟨hxy, hyz, hzx⟩
    · simp only [omegaA hxy, omegaA hyz, omegaA hzx, add_zero]
    · rw [omegaB hxy, omegaB hyz, omegaB hzx]
      calc
        _ = (ψ x + ψ x) + (ψ y + ψ y) + (ψ z + ψ z) := by ac_rfl
        _ = 0 := by simp only [addSelf]
  · rintro ⟨g, hg⟩
    have eqOfSumZero {s t : ZMod 2} (h : s + t = 0) : s = t := by
      calc
        s = s + (t + t) := by rw [addSelf, add_zero]
        _ = (s + t) + t := (add_assoc s t t).symm
        _ = t := by rw [h, zero_add]
    have constantOnA : ∀ ⦃x y⦄, A x y → g x = g y := by
      intro x y hxy
      exact eqOfSumZero ((hg (hAE hxy)).symm.trans (omegaA hxy))
    have constantOnB : ∀ ⦃x y⦄, B x y → g x + ψ x = g y + ψ y := by
      intro x y hxy
      have hsum : g x + g y = ψ x + ψ y :=
        (hg (hBE hxy)).symm.trans (omegaB hxy)
      apply eqOfSumZero
      calc
        (g x + ψ x) + (g y + ψ y) = (g x + g y) + (ψ x + ψ y) := by ac_rfl
        _ = 0 := by rw [hsum, addSelf]
    have constantAlong (R : V → V → Prop) (f : V → ZMod 2)
        (hR : ∀ ⦃x y⦄, R x y → f x = f y) {x y : V}
        (path : Relation.ReflTransGen R x y) : f x = f y := by
      induction path with
      | refl => rfl
      | tail _ hedge ih => exact ih.trans (hR hedge)
    have psi00 : ψ p00 = 1 := by simp [ψ, ha00, hb00]
    have psi01 : ψ p01 = 0 := by simp [ψ, ha01, hb01]
    have psi11 : ψ p11 = 0 := by simp [ψ, ha11, hb11]
    have psi10 : ψ p10 = 0 := by simp [ψ, ha10, hb10]
    have step00_01 : g p00 = g p01 := constantAlong A g constantOnA pathA00_01
    have step01_11 : g p01 = g p11 := by
      simpa only [psi01, psi11, add_zero] using
        (constantAlong B (fun v => g v + ψ v) constantOnB pathB01_11)
    have step11_10 : g p11 = g p10 := constantAlong A g constantOnA pathA11_10
    have step10_00 : g p10 = g p00 + 1 := by
      simpa only [psi10, psi00, add_zero] using
        (constantAlong B (fun v => g v + ψ v) constantOnB pathB10_00)
    have hcycle : g p00 + 0 = g p00 + 1 := by
      calc
        g p00 + 0 = g p00 := add_zero _
        _ = g p01 := step00_01
        _ = g p11 := step01_11
        _ = g p10 := step11_10
        _ = g p00 + 1 := step10_00
    exact zeroNeOne (add_left_cancel hcycle)

noncomputable section

attribute [local instance] classicalDecEq

/-- A cover of an exact complex cannot keep both pairs of alternating contacts
in distinct components of their prescribed regions. -/
theorem no_alternating_contacts_of_exactness {V : Type u}
    {K A B : PreAbstractSimplicialComplex V} (hExact : EdgeCochainExactness K)
    (cover : K = A ⊔ B) (red blue : V → Bool)
    (hred : ∀ ⦃x y⦄, ({x, y} : Finset V) ∈ A → red x = red y)
    (hblue : ∀ ⦃x y⦄, ({x, y} : Finset V) ∈ B → blue x = blue y)
    (p00 p01 p11 p10 : V)
    (hred00 : red p00 = false) (hblue00 : blue p00 = false)
    (hred01 : red p01 = false) (hblue01 : blue p01 = true)
    (hred11 : red p11 = true) (hblue11 : blue p11 = true)
    (hred10 : red p10 = true) (hblue10 : blue p10 = false)
    (walkA₀ : Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ A) p00 p01)
    (walkB₁ : Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ B) p01 p11)
    (walkA₁ : Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ A) p11 p10)
    (walkB₀ : Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ B) p10 p00) :
    False := by
  let E (x y : V) := ({x, y} : Finset V) ∈ K
  let EA (x y : V) := ({x, y} : Finset V) ∈ A
  let EB (x y : V) := ({x, y} : Finset V) ∈ B
  let triangle (x y z : V) := ({x, y, z} : Finset V) ∈ K
  have triangle_edges {J : PreAbstractSimplicialComplex V} {x y z : V}
      (h : ({x, y, z} : Finset V) ∈ J) :
      ({x, y} : Finset V) ∈ J ∧ ({y, z} : Finset V) ∈ J ∧ ({z, x} : Finset V) ∈ J := by
    have lower {s : Finset V} (hs : s ⊆ ({x, y, z} : Finset V)) (hn : s.Nonempty) :=
      (J.isRelLowerSet_faces h).2 hs hn
    have hx : x ∈ ({x, y, z} : Finset V) := Finset.mem_insert_self _ _
    have hy : y ∈ ({x, y, z} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz : z ∈ ({x, y, z} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have pair {a b : V} (ha : a ∈ ({x, y, z} : Finset V))
        (hb : b ∈ ({x, y, z} : Finset V)) : ({a, b} : Finset V) ∈ J :=
      lower (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
        (Finset.insert_nonempty _ _)
    exact ⟨pair hx hy, pair hy hz, pair hz hx⟩
  have hA : ∀ ⦃x y⦄, EA x y → E x y := by
    intro x y h
    change ({x, y} : Finset V) ∈ K
    rw [cover]
    exact (le_sup_left : A ≤ A ⊔ B) h
  have hB : ∀ ⦃x y⦄, EB x y → E x y := by
    intro x y h
    change ({x, y} : Finset V) ∈ K
    rw [cover]
    exact (le_sup_right : B ≤ A ⊔ B) h
  have hsymm : ∀ ⦃x y⦄, EA x y → EA y x := by
    intro x y h
    change ({x, y} : Finset V) ∈ A at h
    change ({y, x} : Finset V) ∈ A
    rwa [Finset.pair_comm]
  have htri : ∀ ⦃x y z⦄, triangle x y z →
      (EA x y ∧ EA y z ∧ EA z x) ∨ (EB x y ∧ EB y z ∧ EB z x) := by
    intro x y z h
    change ({x, y, z} : Finset V) ∈ K at h
    rw [cover] at h
    exact h.elim (fun hA => Or.inl (triangle_edges hA)) (fun hB => Or.inr (triangle_edges hB))
  obtain ⟨w, hdiag, hwSymm, hclosed, hnonexact⟩ :=
    exists_nonexact_of_alternating_contacts E EA EB triangle red blue hA hB hsymm hred hblue
      htri p00 p01 p11 p10 hred00 hblue00 hred01 hblue01 hred11 hblue11 hred10 hblue10
      walkA₀ walkB₁ walkA₁ walkB₀
  apply hnonexact
  obtain ⟨g, hg⟩ := hExact w hwSymm hdiag (fun _ _ _ h => hclosed h)
  exact ⟨g, fun _ _ h => hg _ _ h⟩

end

end D5.S3.Topology.StableCategory.AlternatingContactCocycle
