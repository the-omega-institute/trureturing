/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjoin one marker of activity minus one for each variable or clause block. Independent marker subsets cancel unless all blocks are covered, giving the weighted satisfying-assignment sum in one augmented graph partition. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCoefficient

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedBlocks
open Complexity.SAT Finset KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueGraph
open KleinOctantSATFirstTrueBijection KleinOctantSATFirstTrueWeights
open KleinOctantSATPathIndependentQuota (size)
open scoped Classical
set_option autoImplicit false
variable (f : CNF)

abbrev BaseSet := {s : Vertex f → Bool // Independent f s}
abbrev Augmented := Vertex f ⊕ Block f
def edge : Augmented f → Augmented f → Prop
  | .inl x,.inl y => adjacent f x y
  | .inl x,.inr b | .inr b,.inl x => block f x=b
  | .inr _,.inr _ => False

def select (s : Vertex f → Bool) (m : Finset (Block f)) : Augmented f → Bool :=
  Sum.elim s (fun b => decide (b∈m))
def free (s : Vertex f → Bool) := univ.filter (fun b : Block f => ∀ x, s x=true → block f x≠b)

theorem independent_iff (s : Vertex f → Bool) (m : Finset (Block f)) :
    (∀ x y, select f s m x=true → select f s m y=true → ¬edge f x y) ↔
      Independent f s ∧ m ∈ (free f s).powerset := by
  constructor
  · intro h
    refine ⟨fun x y => h (.inl x) (.inl y),mem_powerset.mpr ?_⟩
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,fun x hx => h (.inl x) (.inr b) hx (decide_eq_true hb)⟩
  · rintro ⟨ind,sub⟩
    have unused (b : Block f) (hb : decide (b∈m)=true) (x : Vertex f) (hx : s x=true) :
        block f x≠b := (mem_filter.mp (mem_powerset.mp sub (of_decide_eq_true hb))).2 x hx
    rintro (x|b) (y|c) hx hy
    · exact ind x y hx hy
    · exact unused c hy x hx
    · exact unused b hx y hy
    · exact id

theorem coverage (s : BaseSet f) :
    free f s.val=∅ ↔ Fintype.card (Block f) ≤ size s.val := by
  let group (x : Selected f s.val) := block f x.val
  have onto : free f s.val=∅ ↔ Function.Surjective group := by
    constructor
    · intro h b
      by_contra missing
      have mem : b∈free f s.val := mem_filter.mpr ⟨mem_univ _,fun x hx eq => missing ⟨⟨x,hx⟩,eq⟩⟩
      rw [h] at mem
      exact notMem_empty _ mem
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨x,eq⟩ := h b
      exact (mem_filter.mp hb).2 x.val x.property eq
  have inj : Function.Injective group := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    exact s.property _ _ x.property y.property (same_block f eq ne)
  have card : Fintype.card (Selected f s.val)=size s.val := Fintype.card_subtype _
  rw [onto,←card]
  constructor
  · exact Fintype.card_le_of_surjective group
  · intro le
    exact ((Fintype.bijective_iff_injective_and_card group).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective group inj) le⟩).2

variable {R : Type} [CommRing R]
def activity (w : Var f → Bool → R) : Augmented f → R := Sum.elim (weight f w) (fun _ => -1)

theorem extension_weight (w : Var f → Bool → R) (s : Vertex f → Bool) (m : Finset (Block f)) :
    (∏ x, if select f s m x then activity f w x else 1) =
      (∏ x, if s x then weight f w x else 1) * ∏ _b ∈ m, (-1:R) := by
  rw [Fintype.prod_sum_type]
  apply congrArg (fun z => (∏ x, if s x then weight f w x else 1) * z)
  simp [select,activity]

theorem signed_fiber (s : BaseSet f) :
    (∑ m ∈ (free f s.val).powerset, ∏ _b ∈ m, (-1:R)) =
      if Fintype.card (Block f) ≤ size s.val then 1 else 0 := by
  rw [←Finset.prod_one_add]
  simp only [←propext (coverage f s)]
  by_cases h : free f s.val=∅
  · simp [h]
  · have nz := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    simp [h,nz]

noncomputable def partition (w : Var f → Bool → R) :=
  ∑ s : BaseSet f, ∑ m ∈ (free f s.val).powerset, ∏ x, if select f s.val m x then activity f w x else 1

theorem weighted_models (w : Var f → Bool → R) : partition f w = ∑ a : Sat f, ∏ v, w v (a.val v) := by
  let mass (s : Vertex f → Bool) := ∏ x, if s x then weight f w x else 1
  have per (s : BaseSet f) :
      (∑ m ∈ (free f s.val).powerset, ∏ x, if select f s.val m x then activity f w x else 1) =
        if Fintype.card (Block f) ≤ size s.val then mass s.val else 0 := by
    simp_rw [extension_weight]
    rw [←Finset.mul_sum,signed_fiber]
    split <;> simp [mass]
  unfold partition
  simp_rw [per]
  rw [←sum_filter]
  let q (s : BaseSet f) := Fintype.card (Block f) ≤ size s.val
  let good := univ.filter q
  change (∑ s ∈ good,mass s.val) = _
  rw [sum_subtype good (p:=q) (fun s => by simp [good])]
  let e : {s : BaseSet f // q s} ≃ QuotaSet f :=
    Equiv.subtypeSubtypeEquivSubtypeInter (Independent f) (fun s => Fintype.card (Block f) ≤ size s)
  calc
    _ = ∑ s : QuotaSet f,mass s.val := e.sum_comp (fun s : QuotaSet f => mass s.val)
    _ = _ := by
      rw [←(KleinOctantSATFirstTrueBijection.equiv f).sum_comp]
      exact sum_congr rfl (fun a _ => marked_product f w a.val)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedBlocks
