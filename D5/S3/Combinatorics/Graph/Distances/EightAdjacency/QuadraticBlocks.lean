/- GID: D5/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EightAdjacency/QuadraticBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic interpolation lifts a six-point triple design to a transversal packing. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.EquivFin

/-! # Quadratic interpolation in six-point transversal blocks -/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace D5.S3.Combinatorics.Graph.Distances.EightAdjacency

variable {m : ℕ}

private theorem unitDifference (hm : Nat.Coprime 30 m) {i j : Fin 6} (h : i ≠ j) :
    IsUnit ((j.val : ZMod m) - i.val) := by
  have ascending (a b : Fin 6) (hab : a < b) : IsUnit ((b.val : ZMod m) - a.val) := by
    rw [← Nat.cast_sub (show a.val ≤ b.val from hab.le), ZMod.isUnit_iff_coprime]
    have h2 : Nat.Coprime 2 m := hm.of_dvd_left (by decide)
    have h60 : Nat.Coprime 60 m := h2.mul_left hm
    have hd : b.val - a.val ∣ 60 := by
      have hl : 1 ≤ b.val - a.val := by omega
      have hu : b.val - a.val ≤ 5 := by omega
      have hc : b.val - a.val = 1 ∨ b.val - a.val = 2 ∨ b.val - a.val = 3 ∨
          b.val - a.val = 4 ∨ b.val - a.val = 5 := by omega
      rcases hc with e | e | e | e | e <;> rw [e] <;> decide
    exact h60.of_dvd_left hd
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ascending i j hlt
  · simpa only [neg_sub] using (ascending j i hgt).neg

private def evaluate (p : Fin 3 → ZMod m) (i : Fin 6) : ZMod m :=
  ∑ j, (i.val : ZMod m) ^ j.val * p j

private theorem interpolate (hm : Nat.Coprime 30 m) (i : Fin 3 ↪ Fin 6) :
    Function.Bijective (fun (p : Fin 3 → ZMod m) k => evaluate p (i k)) := by
  let v (k : Fin 3) : ZMod m := (i k).val
  let A := vandermonde v
  have detA : A.det = (v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1) := by
    have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [det_vandermonde, Fin.prod_univ_three, h0, h1, h2]
    simp
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, detA]
    exact ((unitDifference hm (i.injective.ne (by decide : (0 : Fin 3) ≠ 1))).mul
      (unitDifference hm (i.injective.ne (by decide : (0 : Fin 3) ≠ 2)))).mul
      (unitDifference hm (i.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  change Function.Bijective A.mulVec
  exact ⟨mulVec_injective_of_isUnit hu, mulVec_surjective_iff_isUnit.mpr hu⟩

private theorem evaluate_constant (a : ZMod m) (i : Fin 6) :
    evaluate ![a, 0, 0] i = a := by
  simp [evaluate, Fin.sum_univ_three]

variable {G : Type*} [DecidableEq G]

/-- Lift a six-point design over the groups to six-point blocks with unique three-group
interpolation. The block labels consist of a master block and three coefficients. -/
theorem exists_quadratic_blocks (B : Finset (Finset G))
    (cardB : ∀ b ∈ B, (b : Finset G).card = 6)
    (coverB : ∀ t : Finset G, t.card = 3 → ∃! b, b ∈ B ∧ t ⊆ b)
    (coverGroups : ∀ g : G, ∃ b ∈ B, g ∈ b)
    (hm : Nat.Coprime 30 m) :
    ∃ blocks : (↥B × (Fin 3 → ZMod m)) → Finset (G × ZMod m),
      (∀ b, (blocks b).card = 6) ∧
      (∀ b, ∀ ⦃x y⦄, x ∈ blocks b → y ∈ blocks b → x.1 = y.1 → x = y) ∧
      (∀ x, ∃ b, x ∈ blocks b) ∧
      (∀ t : Finset (G × ZMod m), t.card = 3 → Set.InjOn Prod.fst (t : Set (G × ZMod m)) →
        ∃! b, t ⊆ blocks b) ∧
      (∀ ⦃b c⦄, b ≠ c → (blocks b ∩ blocks c).card ≤ 2) := by
  classical
  let e (b : ↥B) : Fin 6 ≃ ↥(b.val : Finset G) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (cardB b b.property))).symm
  let point (b : ↥B × (Fin 3 → ZMod m)) (i : Fin 6) : G × ZMod m :=
    ((e b.1 i).val, evaluate b.2 i)
  let blocks (b : ↥B × (Fin 3 → ZMod m)) := Finset.univ.image (point b)
  have injectiveFst (b : ↥B × (Fin 3 → ZMod m)) :
      Function.Injective (fun i => (point b i).1) :=
    fun _ _ h => (e b.1).injective (Subtype.ext h)
  have cardBlock (b : ↥B × (Fin 3 → ZMod m)) : (blocks b).card = 6 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => injectiveFst b (congrArg Prod.fst h))]
    simp
  have transverse (b : ↥B × (Fin 3 → ZMod m)) {x y : G × ZMod m}
      (hx : x ∈ blocks b) (hy : y ∈ blocks b) (h : x.1 = y.1) : x = y := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [injectiveFst b h]
  have coverPoints (x : G × ZMod m) : ∃ b, x ∈ blocks b := by
    obtain ⟨c, hc, hx⟩ := coverGroups x.1
    let b : ↥B := ⟨c, hc⟩
    let i := (e b).symm ⟨x.1, hx⟩
    refine ⟨(b, ![x.2, 0, 0]), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
    exact Prod.ext (congrArg Subtype.val ((e b).apply_symm_apply ⟨x.1, hx⟩))
      (evaluate_constant x.2 i)
  have uniqueLift (t : Finset (G × ZMod m)) (ht : t.card = 3)
      (hgroup : Set.InjOn Prod.fst (t : Set (G × ZMod m))) :
      ∃! b, t ⊆ blocks b := by
    have hgcard : (t.image Prod.fst).card = 3 :=
      (Finset.card_image_of_injOn hgroup).trans ht
    obtain ⟨c, ⟨hc, hct⟩, unique⟩ := coverB (t.image Prod.fst) hgcard
    let b : ↥B := ⟨c, hc⟩
    let x : Fin 3 ≃ ↥t := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ht)).symm
    have hx (k : Fin 3) : (x k).val.1 ∈ c :=
      hct (Finset.mem_image.mpr ⟨(x k).val, (x k).property, rfl⟩)
    let i : Fin 3 ↪ Fin 6 :=
      ⟨fun k => (e b).symm ⟨(x k).val.1, hx k⟩, fun k l h =>
        x.injective (Subtype.ext (hgroup (x k).property (x l).property
          (congrArg Subtype.val ((e b).symm.injective h))))⟩
    have groupAt (k : Fin 3) : (e b (i k)).val = (x k).val.1 :=
      congrArg Subtype.val ((e b).apply_symm_apply ⟨(x k).val.1, hx k⟩)
    obtain ⟨p, hp⟩ := (interpolate hm i).2 (fun k => (x k).val.2)
    refine ⟨(b, p), ?_, ?_⟩
    · intro y hy
      let k := x.symm ⟨y, hy⟩
      have hk : (x k).val = y := congrArg Subtype.val (x.apply_symm_apply ⟨y, hy⟩)
      refine Finset.mem_image.mpr ⟨i k, Finset.mem_univ _, ?_⟩
      exact (Prod.ext (groupAt k) (congrFun hp k)).trans hk
    · rintro ⟨c', q⟩ hsub
      have hc' : c' = b := by
        apply Subtype.ext
        refine unique c'.val ⟨c'.property, ?_⟩
        intro g hg
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
        exact (e c' j).property
      subst c'
      congr 1
      apply (interpolate hm i).1
      funext k
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub (x k).property)
      have hji : j = i k := injectiveFst (b, q) ((congrArg Prod.fst hj).trans (groupAt k).symm)
      subst j
      exact (congrArg Prod.snd hj).trans (congrFun hp k).symm
  refine ⟨blocks, cardBlock, transverse, coverPoints, uniqueLift, ?_⟩
  intro b c hbc
  by_contra! h
  have hthree : 3 ≤ (blocks b ∩ blocks c).card := by omega
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hthree
  have hb : t ⊆ blocks b := ht.trans Finset.inter_subset_left
  have hc : t ⊆ blocks c := ht.trans Finset.inter_subset_right
  obtain ⟨_, _, unique⟩ := uniqueLift t hcard
    (fun _ hx _ hy hxy => transverse b (hb hx) (hb hy) hxy)
  exact hbc ((unique b hb).trans (unique c hc).symm)

end D5.S3.Combinatorics.Graph.Distances.EightAdjacency
