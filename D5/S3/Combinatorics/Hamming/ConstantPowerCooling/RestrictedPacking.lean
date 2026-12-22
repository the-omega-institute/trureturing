/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/RestrictedPacking
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact packing with unrestricted vertices. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Disjoint
import Mathlib.Tactic.Choose

/-! For a graph take q e to be the endpoints of e outside the unrestricted set.
The proof works for arbitrary finite sets of restricted endpoints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.RestrictedPacking

open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable (q : E → Finset V)

def feasible (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, ∀ v ∈ q e, v ∈ q f → e = f

def optimal (G S : Finset E) : Prop :=
  S ⊆ G ∧ feasible q S ∧ ∀ T ⊆ G, feasible q T → T.card ≤ S.card

def freeEdges (G : Finset E) := G.filter fun e => q e = ∅

def boundary (G : Finset E) :=
  (G.filter fun e => (q e).card = 1).biUnion q

def interior (G : Finset E) :=
  G.filter fun e => q e ≠ ∅ ∧ Disjoint (q e) (boundary q G)

private theorem single (G : Finset E) (v : V) (hv : v ∈ boundary q G) :
    ∃ e ∈ G, q e = {v} := by
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
  obtain ⟨eg,h⟩ := mem_filter.mp he
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  rw [hx,mem_singleton] at hv
  exact ⟨e,eg,by rw [hv,hx]⟩

private theorem upper (G M S : Finset E) (hm : optimal q (interior q G) M)
    (sg : S ⊆ G) (hs : feasible q S) :
    S.card ≤ (freeEdges q G).card + (boundary q G).card + M.card := by
  let U := S.filter fun e => ¬ Disjoint (q e) (boundary q G)
  have pick : ∀ e : ↥U, ∃ v ∈ q e.val, v ∈ boundary q G :=
    fun e => not_disjoint_iff.mp (mem_filter.mp e.property).2
  choose f hf hb using pick
  have inj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (hs _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1
      _ (hf i) (by rw [h]; exact hf j))
  have ub : U.card ≤ (boundary q G).card := by
    have sub : U.attach.image f ⊆ boundary q G := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact hb i
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, card_attach] at h
    exact h
  have sub : S ⊆ freeEdges q G ∪ U ∪ (S ∩ interior q G) := by
    intro e he
    by_cases h : q e = ∅
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨sg he,h⟩))
    by_cases d : Disjoint (q e) (boundary q G)
    · exact mem_union_right _ (mem_inter.mpr ⟨he,mem_filter.mpr ⟨sg he,h,d⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,d⟩))
  have im := hm.2.2 (S ∩ interior q G) inter_subset_right
    (fun e he f hf => hs e (mem_inter.mp he).1 f (mem_inter.mp hf).1)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) ub)) im))

private theorem combine (A B : Finset E) (ha : feasible q A) (hb : feasible q B)
    (cross : ∀ e ∈ A, ∀ f ∈ B, Disjoint (q e) (q f)) :
    feasible q (A ∪ B) := by
  intro e he f hf v ve vf
  rcases mem_union.mp he with h | h <;> rcases mem_union.mp hf with k | k
  · exact ha e h f k v ve vf
  · exact (disjoint_left.mp (cross e h f k) ve vf).elim
  · exact (disjoint_left.mp (cross f k e h) vf ve).elim
  · exact hb e h f k v ve vf

theorem exact_capacity (G M : Finset E) (hm : optimal q (interior q G) M) :
    ∃ S, M ⊆ S ∧ optimal q G S ∧
      S.card = (freeEdges q G).card + (boundary q G).card + M.card := by
  let B := boundary q G
  choose f hf hq using fun v : ↥B => single q G v.val v.property
  let T := B.attach.image f
  let A := freeEdges q G
  have sz : T.card = B.card := by
    have inj : Function.Injective f := by
      intro i j h
      have he := hq i
      rw [h,hq j] at he
      exact Subtype.ext (singleton_inj.mp he.symm)
    exact (card_image_of_injective _ inj).trans card_attach
  have tc : ∀ e ∈ T, q e ≠ ∅ ∧ q e ⊆ B := by
    intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    rw [hq]
    exact ⟨singleton_ne_empty _,singleton_subset_iff.mpr v.property⟩
  have ft : feasible q T := by
    intro e he g hg v ve vg
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    rw [hq,mem_singleton] at ve vg
    exact congrArg f (Subtype.ext (ve.symm.trans vg))
  have af : ∀ e ∈ A, q e = ∅ := fun _ h => (mem_filter.mp h).2
  have fa : feasible q A := by
    intro e he g hg v ve
    rw [af e he] at ve
    exact (notMem_empty _ ve).elim
  have mi : ∀ e ∈ M, q e ≠ ∅ ∧ Disjoint (q e) B :=
    fun _ h => (mem_filter.mp (hm.1 h)).2
  have dt : Disjoint T M := by
    refine disjoint_left.mpr fun {e} ht h => ?_
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (tc e ht).1
    exact disjoint_left.mp (mi e h).2 hv ((tc e ht).2 hv)
  have da : Disjoint A (T ∪ M) := by
    refine disjoint_left.mpr fun {e} he h => ?_
    rcases mem_union.mp h with ht | hm'
    · exact (tc e ht).1 (af e he)
    · exact (mi e hm').1 (af e he)
  have ok : feasible q (A ∪ (T ∪ M)) := by
    apply combine q A _ fa
    · exact combine q T M ft hm.2.1 (fun e he g hg =>
        Disjoint.mono_left (tc e he).2 (mi g hg).2.symm)
    · intro e he g _
      rw [af e he]
      exact disjoint_empty_left _
  have size : (A ∪ (T ∪ M)).card = A.card + B.card + M.card := by
    rw [card_union_of_disjoint da,card_union_of_disjoint dt,sz,Nat.add_assoc]
  refine ⟨A ∪ (T ∪ M),fun _ h => mem_union_right _ (mem_union_right _ h),
    ⟨?_,ok,?_⟩,size⟩
  · intro e he
    rcases mem_union.mp he with a | t
    · exact (mem_filter.mp a).1
    rcases mem_union.mp t with t | m
    · obtain ⟨v,_,rfl⟩ := mem_image.mp t
      exact hf v
    exact (mem_filter.mp (hm.1 m)).1
  · intro S sg hs
    rw [size]
    exact upper q G M S hm sg hs

end CPECCBridge.Biplane.RestrictedPacking
