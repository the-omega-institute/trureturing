/- GID: D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching
   mirror-E: none(waiver:symbolic-matching-incidences)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.VertexCover]
   utility: none
   digest: Matching incidence bounds for vertex covers of induced block graphs. -/

import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching

open scoped BigOperators

variable {X E B C : Type*}

/-- An indexed list of ordered representatives for pairwise disjoint edges.
Distinct indices may share neither endpoint. -/
def EdgePacking (G : SimpleGraph X) (u v : E → X) : Prop :=
  (∀ e, G.Adj (u e) (v e)) ∧
    Function.Injective u ∧ Function.Injective v ∧ ∀ e f, u e ≠ v f

/-- Number of indexed blocks containing both endpoints. -/
noncomputable def incidence [Fintype B] (blocks : B → Finset X) (x y : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun b => x ∈ blocks b ∧ y ∈ blocks b).card

/-- Retained subset of edge indices present with both endpoints in a block. -/
noncomputable def present [Fintype E] (block : Finset X) (u v : E → X) : Finset E := by
  classical
  exact Finset.univ.filter fun e => u e ∈ block ∧ v e ∈ block

private theorem mem_present [Fintype E] (block : Finset X) (u v : E → X) (e : E) :
    e ∈ present block u v ↔ u e ∈ block ∧ v e ∈ block := by
  classical
  simp [present]

/-- A cover of the graph induced by a block contains at least as many
vertices as there are packed edges in that block. -/
private theorem local_lower [Fintype E] (G : SimpleGraph X) (u v : E → X)
    (h : EdgePacking G u v) (block misses : Finset X)
    (cover : (G.induce (block : Set X)).IsVertexCover {x | x.val ∈ misses}) :
    (present block u v).card ≤ misses.card := by
  classical
  let chooseEndpoint (e : E) := if u e ∈ misses then u e else v e
  apply Finset.card_le_card_of_injOn chooseEndpoint
  · intro e he
    obtain ⟨hu,hv⟩ := (mem_present block u v e).mp he
    have hc := cover (v := ⟨u e,hu⟩) (w := ⟨v e,hv⟩) (h.1 e)
    rcases hc with hc | hc
    · change u e ∈ misses at hc
      simp [chooseEndpoint,hc]
    · change v e ∈ misses at hc
      by_cases hu' : u e ∈ misses
      · simp [chooseEndpoint,hu']
      · simp [chooseEndpoint,hu',hc]
  · intro e _ f _ he
    dsimp [chooseEndpoint] at he
    by_cases ha : u e ∈ misses <;> by_cases hb : u f ∈ misses <;>
      simp only [ha,hb,ite_true,ite_false] at he
    · exact h.2.1 he
    · exact (h.2.2.2 e f he).elim
    · exact (h.2.2.2 f e he.symm).elim
    · exact h.2.2.1 he

private theorem sum_present [Fintype E] [Fintype B] (blocks : B → Finset X)
    (u v : E → X) :
    ∑ b, (present (blocks b) u v).card = ∑ e, incidence blocks (u e) (v e) := by
  classical
  unfold present incidence
  calc
    _ = ∑ b, ∑ e, (if u e ∈ blocks b ∧ v e ∈ blocks b then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro b _
      exact (Finset.sum_boole (R := ℕ) _ _).symm
    _ = ∑ e, ∑ b, (if u e ∈ blocks b ∧ v e ∈ blocks b then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_boole (R := ℕ) _ _

/-- An edge packing supplies a lower bound on the sum of the blockwise
cover sizes, with each edge charged once per indexed occurrence. If it
contains every edge visible in a block, the bound is attained. -/
theorem incidence_bound [Fintype E] [Fintype B] (G : SimpleGraph X) (u v : E → X)
    (h : EdgePacking G u v) (blocks : B → Finset X) :
    (∀ misses : B → Finset X,
      (∀ b, (G.induce (blocks b : Set X)).IsVertexCover
        {x | x.val ∈ misses b}) →
      ∑ e, incidence blocks (u e) (v e) ≤ ∑ b, (misses b).card) ∧
    ((∀ b ⦃x y⦄, x ∈ blocks b → y ∈ blocks b → G.Adj x y →
      ∃ e, x = u e ∧ y = v e ∨ y = u e ∧ x = v e) →
      ∃ misses : B → Finset X,
        (∀ b, misses b ⊆ blocks b ∧ (G.induce (blocks b : Set X)).IsVertexCover
          {x | x.val ∈ misses b}) ∧
        ∑ b, (misses b).card = ∑ e, incidence blocks (u e) (v e)) := by
  classical
  constructor
  · intro misses hm
    rw [← sum_present]
    exact Finset.sum_le_sum fun b _ =>
      local_lower G u v h (blocks b) (misses b) (hm b)
  · intro complete
    let misses (b : B) := (present (blocks b) u v).image u
    refine ⟨misses,fun b => ⟨?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact ((mem_present (blocks b) u v e).mp he).1
    · intro x y adj
      have adj' : G.Adj x.val y.val := adj
      obtain ⟨e,⟨hex,hey⟩|⟨hey,hex⟩⟩ := complete b x.property y.property adj'
      · left
        exact Finset.mem_image.mpr ⟨e,(mem_present (blocks b) u v e).mpr
          ⟨hex ▸ x.property,hey ▸ y.property⟩,hex.symm⟩
      · right
        exact Finset.mem_image.mpr ⟨e,(mem_present (blocks b) u v e).mpr
          ⟨hey ▸ y.property,hex ▸ x.property⟩,hey.symm⟩
    · simp only [misses,Finset.card_image_of_injOn h.2.1.injOn]
      exact sum_present blocks u v

/-- The union of all columnwise disagreeing pairs in involution orbits. -/
def involutionGraph (sw : C → X → X) (inv : ∀ c, Function.Involutive (sw c))
    (truth : C → X → Bool) : SimpleGraph X where
  Adj x y := ∃ c, sw c x = y ∧ truth c x ≠ truth c y
  symm := ⟨by
    rintro x y ⟨c,rfl,he⟩
    exact ⟨c,inv c x,he.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨c,_,he⟩
    exact he rfl⟩

private theorem even_both_true [Fintype X] (sw : X → X) (inv : Function.Involutive sw)
    (truth : X → Bool) (free : ∀ x, truth x = true → sw x ≠ x) :
    Even ((Finset.univ.filter fun x => truth x = true ∧ truth (sw x) = true).card) := by
  classical
  let S : Finset X := Finset.univ.filter fun x => truth x = true ∧ truth (sw x) = true
  let restrict : Function.End S := fun x => ⟨sw x.val, by
    have hx := (Finset.mem_filter.mp x.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.2,by rw [inv x.val]; exact hx.1⟩⟩
  have hpow : restrict ^ (2 ^ 1 : ℕ) = 1 := by
    funext x
    exact Subtype.ext (inv _)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hempty : IsEmpty (Function.fixedPoints restrict) := ⟨fun x =>
    free x.val.val (Finset.mem_filter.mp x.val.property).2.1
      (congrArg Subtype.val x.property)⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hpow
  rw [Fintype.card_of_isEmpty (α := Function.fixedPoints restrict),Fintype.card_coe] at hmod
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hmod)

private theorem even_mixed_true [Fintype X] (sw : X → X) (inv : Function.Involutive sw)
    (truth : X → Bool) (free : ∀ x, truth x = true → sw x ≠ x)
    (he : Even ((Finset.univ.filter fun x => truth x = true).card)) :
    Even ((Finset.univ.filter fun x => truth x = true ∧ truth (sw x) = false).card) := by
  classical
  let T : Finset X := Finset.univ.filter fun x => truth x = true
  have h := Finset.card_filter_add_card_filter_not (s := T) (fun x => truth (sw x) = true)
  have h₁ : T.filter (fun x => truth (sw x) = true) =
      Finset.univ.filter (fun x => truth x = true ∧ truth (sw x) = true) := by
    ext x
    simp [T]
  have h₂ : T.filter (fun x => ¬truth (sw x) = true) =
      Finset.univ.filter (fun x => truth x = true ∧ truth (sw x) = false) := by
    ext x
    simp [T]
  rw [h₁,h₂] at h
  have he' := even_both_true sw inv truth free
  rw [← h, Nat.even_add] at he
  exact he.mp he'

/-- A violating column with even true support and no fixed true point gives
two disjoint disagreeing pairs. -/
theorem exists_two_conflicts [Fintype X] (sw : C → X → X)
    (inv : ∀ c, Function.Involutive (sw c)) (truth : C → X → Bool)
    (hne : ∃ c, Even ((Finset.univ.filter fun x => truth c x = true).card) ∧
      (∀ x, truth c x = true → sw c x ≠ x) ∧ ∃ x, truth c x ≠ truth c (sw c x)) :
    ∃ (c : C) (u : Fin 2 → X), EdgePacking (involutionGraph sw inv truth) u (sw c ∘ u) ∧
      ∀ i, truth c (u i) = true ∧ truth c (sw c (u i)) = false := by
  classical
  obtain ⟨c,he,free,x,hx⟩ := hne
  let S := Finset.univ.filter fun i => truth c i = true ∧ truth c (sw c i) = false
  have heven : Even S.card := even_mixed_true (sw c) (inv c) (truth c) free he
  have hpos : S.Nonempty := by
    cases ha : truth c x <;> cases hb : truth c (sw c x)
    · exact (hx (ha.trans hb.symm)).elim
    · exact ⟨sw c x,by simp [S,ha,hb, inv c x]⟩
    · exact ⟨x,by simp [S,ha,hb]⟩
    · exact (hx (ha.trans hb.symm)).elim
  have hcard : 1 < S.card := by
    have hpos := Finset.card_pos.mpr hpos
    rw [Nat.even_iff] at heven
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hcard
  let u : Fin 2 → X := fun i => if i = 0 then a else b
  have hu : Function.Injective u := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp [u,hab,Ne.symm hab] at hh ⊢
  have hm (i : Fin 2) : u i ∈ S := by
    fin_cases i <;> simp [u,ha,hb]
  have labels (i : Fin 2) := (Finset.mem_filter.mp (hm i)).2
  refine ⟨c,u,⟨?_,hu,(inv c).injective.comp hu,?_⟩,labels⟩
  · intro i
    have ht := labels i
    exact ⟨c,rfl,by simp [ht.1,ht.2]⟩
  · intro i j hij
    have ht := (labels i).1
    have hf := (labels j).2
    rw [hij] at ht
    exact Bool.false_ne_true (hf.symm.trans ht)


end D5.S3.Combinatorics.Graph.ComponentPacking.BlockConflictMatching
