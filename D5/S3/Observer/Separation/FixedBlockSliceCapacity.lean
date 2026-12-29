/- GID: D5/S3/Observer/Separation/FixedBlockSliceCapacity
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockSliceCapacity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Card, mathlib/module/Mathlib.Data.Fintype.Pi, mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Arbitrary fixed-block capacities are exactly full cofactor counts; one-hole compatible labels are the intersection of observed axis tests, and two tight axes force the observed corner. -/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Fixed-block cofactor capacities and exact single-hole completion

The protected FixedBlockBoolean module (merged #46744) uses arbitrary
Boolean block summaries over the entire dependent Cartesian product.
Here the capacity of each block is an arbitrary finite natural number.
The Boolean bridge below is explicitly the same existence predicate
as its evaluate/Realized interface. No active-block assumption is needed.

The ordinary full-table cofactor principle is classical functional
decomposition. The new scope is the simultaneous exact one-hole test for
a given complete punctured observation table, and the forced observed
rectangle corner when two distinct axes are tight. This is not the
sparse-sample four-point problem owned separately by #47812. It makes
no assertion about arbitrary non-Cartesian multiple-hole patterns.

A total observation carrier stores an irrelevant dummy at the sole missing
tuple, and Compatible quantifies over all actual realizable total tables
agreeing away from it. The output type need not be finite.
-/


set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockSliceCapacity

open Function Finset
universe u v w
variable {I : Type u} {X : I → Type v} {Y : Type w}

noncomputable local instance : DecidableEq (((i : I) → X i) → Y) := Classical.decEq _

/-- Arbitrary independent capacities for the same fixed Cartesian-product
composition model as FixedBlockBoolean. -/
def Realizable (k : I → ℕ) (F : ((i : I) → X i) → Y) : Prop :=
  ∃ b : ∀ i, X i → Fin (k i), ∃ H : ((i : I) → Fin (k i)) → Y,
    ∀ x, F x = H (fun i => b i (x i))

/-- A full cofactor keeps one coordinate fixed and ranges over all contexts. -/
def slice [DecidableEq I] (F : ((i : I) → X i) → Y) (i : I)
    (a : X i) : ((j : I) → X j) → Y :=
  fun x => F (Function.update x i a)

/-- Finite set of distinct full cofactors, not a multiset of coordinate values. -/
noncomputable def sliceTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (i : I) :
    Finset (((j : I) → X j) → Y) := by
  classical
  exact Finset.univ.image (slice F i)

theorem mem_sliceTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (i : I) (f : ((j : I) → X j) → Y) :
    f ∈ sliceTypes F i ↔ ∃ a : X i, slice F i a = f := by
  classical
  simp [sliceTypes]

theorem slice_capacity_necessary [DecidableEq I] [∀ i, Fintype (X i)]
    (k : I → ℕ) (F : ((i : I) → X i) → Y) (hf : Realizable k F) :
    ∀ i, (sliceTypes F i).card ≤ k i := by
  classical
  obtain ⟨b,H,hH⟩ := hf
  intro i
  let g : Fin (k i) → (((j : I) → X j) → Y) :=
    fun c x => H (Function.update (fun j => b j (x j)) i c)
  have hsub : sliceTypes F i ⊆ Finset.univ.image g := by
    intro f hf
    obtain ⟨a,rfl⟩ := (mem_sliceTypes F i f).mp hf
    apply Finset.mem_image.mpr
    refine ⟨b i a, Finset.mem_univ _, ?_⟩
    funext x
    unfold g slice
    rw [hH]
    apply congrArg H
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  calc
    (sliceTypes F i).card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (k i))).card := Finset.card_image_le
    _ = k i := by simp

/-- Replace all coordinates that agree in their full cofactor, one at a
time. This does not require an outer table or any surjectivity assumption. -/
theorem equal_slices_force_equal [DecidableEq I] [Fintype I]
    (F : ((i : I) → X i) → Y) (x y : (i : I) → X i)
    (h : ∀ i, slice F i (x i) = slice F i (y i)) : F x = F y := by
  classical
  let mix : Finset I → ((i : I) → X i) := fun s i => if i ∈ s then y i else x i
  have hmix (s : Finset I) : F x = F (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      refine ih.trans ?_
      have h₁ : Function.update (mix s) i (x i) = mix s := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [mix, hi]
        · simp [Function.update_of_ne hj]
      have h₂ : Function.update (mix s) i (y i) = mix (insert i s) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [mix]
        · simp [mix, hj]
      have hh := congrFun (h i) (mix s)
      simpa only [slice, h₁, h₂] using hh
  simpa [mix] using hmix Finset.univ

/-- Full-table characterization via independent cofactor cardinalities. -/
theorem realizable_iff_slice_capacity [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (x₀ : (i : I) → X i)
    (k : I → ℕ) (F : ((i : I) → X i) → Y) :
    Realizable k F ↔ ∀ i, (sliceTypes F i).card ≤ k i := by
  classical
  refine ⟨slice_capacity_necessary k F, ?_⟩
  intro hk
  have hinj (i : I) : ∃ e : ↑(sliceTypes F i) → Fin (k i), Injective e := by
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↑(sliceTypes F i)
    have hn : n = (sliceTypes F i).card := by
      have hc := Nat.card_congr e
      simpa [Nat.card_eq_fintype_card] using hc.symm
    refine ⟨fun a => ⟨(e a).val, Nat.lt_of_lt_of_le (e a).isLt (hn.trans_le (hk i))⟩, ?_⟩
    intro a b hab
    apply e.injective
    exact Fin.ext (congrArg (fun j : Fin (k i) => j.val) hab)
  choose e he using hinj
  let b : ∀ i, X i → Fin (k i) := fun i a =>
    e i ⟨slice F i a, (mem_sliceTypes _ _ _).mpr ⟨a,rfl⟩⟩
  let code : ((i : I) → X i) → (i : I) → Fin (k i) := fun x i => b i (x i)
  have fact : Function.FactorsThrough F code := by
    intro x y hh
    apply equal_slices_force_equal F x y
    intro i
    have hi := he i (congrFun hh i)
    exact congrArg Subtype.val hi
  let : Nonempty Y := ⟨F x₀⟩
  obtain ⟨H,hH⟩ := (Function.factorsThrough_iff F).mp fact
  exact ⟨b,H,fun x => congrFun hH x⟩

/-- Fill a single unobserved tuple with a proposed label; the old value
stored there in the observed carrier is irrelevant. -/
noncomputable def fill (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (z : Y) : ((i : I) → X i) → Y := by
  classical
  exact fun x => if x = x₀ then z else F x

@[simp] theorem fill_at_hole (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (z : Y) : fill F x₀ z x₀ = z := by
  classical
  simp [fill]

theorem fill_off_hole (F : ((i : I) → X i) → Y)
    (x₀ x : (i : I) → X i) (z : Y) (hx : x ≠ x₀) :
    fill F x₀ z x = F x := by
  classical
  simp [fill, hx]

/-- Full observed slices along axis i come from values other than x₀ i. -/
noncomputable def completeTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (i : I) :
    Finset (((j : I) → X j) → Y) := by
  classical
  exact (Finset.univ.filter (fun a : X i => a ≠ x₀ i)).image (slice F i)

theorem mem_completeTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (i : I)
    (f : ((j : I) → X j) → Y) :
    f ∈ completeTypes F x₀ i ↔ ∃ a : X i, a ≠ x₀ i ∧ slice F i a = f := by
  classical
  simp [completeTypes]

theorem update_ne_hole [DecidableEq I] (x₀ x : (i : I) → X i)
    (i : I) (a : X i) (ha : a ≠ x₀ i) : Function.update x i a ≠ x₀ := by
  intro hh
  apply ha
  simpa using (congrFun hh i)

theorem complete_slice_unchanged [DecidableEq I] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (z : Y) (i : I) (a : X i) (ha : a ≠ x₀ i) :
    slice (fill F x₀ z) i a = slice F i a := by
  funext x
  exact fill_off_hole F x₀ _ z (update_ne_hole x₀ x i a ha)

/-- All full slice types after filling are the observed complete types plus
one candidate-dependent slice. -/
theorem sliceTypes_fill [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (z : Y) (i : I) :
    sliceTypes (fill F x₀ z) i =
      insert (slice (fill F x₀ z) i (x₀ i)) (completeTypes F x₀ i) := by
  classical
  ext f
  rw [mem_sliceTypes, Finset.mem_insert, mem_completeTypes]
  constructor
  · rintro ⟨a,ha⟩
    rcases eq_or_ne a (x₀ i) with rfl | hne
    · exact Or.inl ha.symm
    · exact Or.inr ⟨a,hne,(complete_slice_unchanged F x₀ z i a hne).symm.trans ha⟩
  · rintro (rfl | ⟨a,hne,ha⟩)
    · exact ⟨x₀ i,rfl⟩
    · exact ⟨a,(complete_slice_unchanged F x₀ z i a hne).trans ha⟩

/-- Matching the incomplete slice means equality at every observed entry
on its axis hyperplane; no comparison reads the value at the hole. -/
def Matches [DecidableEq I] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (i : I) (a : X i) : Prop :=
  a ≠ x₀ i ∧ ∀ x, x i = x₀ i → x ≠ x₀ →
    F x = F (Function.update x i a)

/-- A match supplies exactly the missing label in its complete cofactor. -/
theorem fill_slice_eq_iff_match [DecidableEq I] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (z : Y) (i : I) (a : X i) (ha : a ≠ x₀ i) :
    slice (fill F x₀ z) i (x₀ i) = slice F i a ↔
      Matches F x₀ i a ∧ z = F (Function.update x₀ i a) := by
  constructor
  · intro he
    refine ⟨⟨ha,?_⟩,?_⟩
    · intro x hx hne
      have hu : Function.update x i (x₀ i) = x := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simpa using hx.symm
        · simp [Function.update_of_ne hj]
      have hh := congrFun he x
      simpa only [slice, hu, fill_off_hole F x₀ x z hne] using hh
    · have hu : Function.update x₀ i (x₀ i) = x₀ := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [Function.update_of_ne hj]
      have hh := congrFun he x₀
      simpa only [slice, hu, fill_at_hole] using hh
  · rintro ⟨hm,hz⟩
    funext x
    let v := Function.update x i (x₀ i)
    have hv : Function.update v i a = Function.update x i a := Function.update_idem _ _ _
    change fill F x₀ z v = F (Function.update x i a)
    by_cases hv0 : v = x₀
    · rw [← hv, hv0, fill_at_hole, hz]
    · rw [← hv, fill_off_hole F x₀ v z hv0]
      exact hm.2 v (by simp [v]) hv0

/-- Candidate label test: over-cap is impossible; slack is unrestricted;
at a tight capacity a complete matching slice must supply the same label. -/
theorem one_hole_iff [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y) :
    Realizable k (fill F x₀ z) ↔
      ∀ i, (completeTypes F x₀ i).card ≤ k i ∧
        ((completeTypes F x₀ i).card = k i →
          ∃ a : X i, Matches F x₀ i a ∧ z = F (Function.update x₀ i a)) := by
  classical
  rw [realizable_iff_slice_capacity x₀]
  apply forall_congr'
  intro i
  rw [sliceTypes_fill]
  let v := slice (fill F x₀ z) i (x₀ i)
  let S := completeTypes F x₀ i
  have hm : v ∈ S ↔
      ∃ a : X i, Matches F x₀ i a ∧ z = F (Function.update x₀ i a) := by
    rw [mem_completeTypes]
    constructor
    · rintro ⟨a,ha,he⟩
      exact ⟨a,(fill_slice_eq_iff_match F x₀ z i a ha).mp he.symm⟩
    · rintro ⟨a,ha,hz⟩
      exact ⟨a,ha.1,((fill_slice_eq_iff_match F x₀ z i a ha.1).mpr ⟨ha,hz⟩).symm⟩
  change (insert v S).card ≤ k i ↔
    S.card ≤ k i ∧ (S.card = k i → _)
  rw [← hm]
  by_cases hv : v ∈ S
  · rw [Finset.card_insert_of_mem hv]
    simp [hv]
  · rw [Finset.card_insert_of_notMem hv]
    simp only [hv, imp_false]
    omega

/-- Explicit bridge to the Boolean fixed-block evaluation convention:
the right-hand side is exactly the existence predicate of
FixedBlockBoolean.Realized, with equality oriented toward F. -/
theorem boolean_capacity_iff (F : ((i : I) → X i) → Y) :
    Realizable (fun _ => 2) F ↔
      ∃ b : ∀ i, X i → Bool, ∃ H : (I → Bool) → Y,
        (fun x => H (fun i => b i (x i))) = F := by
  classical
  let e : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  constructor
  · rintro ⟨b,H,hH⟩
    refine ⟨fun i x => e.symm (b i x), fun q => H (fun i => e (q i)), ?_⟩
    funext x
    simp [hH]
  · rintro ⟨b,H,hH⟩
    refine ⟨fun i x => e (b i x), fun q => H (fun i => e.symm (q i)), ?_⟩
    intro x
    simpa using (congrFun hH x).symm

/-- Compatibility refers to any total realization agreeing with the given
observations and taking the candidate label at the hole. -/
def Compatible (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y) : Prop :=
  ∃ G : ((i : I) → X i) → Y, Realizable k G ∧
    (∀ x, x ≠ x₀ → G x = F x) ∧ G x₀ = z

theorem compatible_iff_fill (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y) :
    Compatible F x₀ k z ↔ Realizable k (fill F x₀ z) := by
  classical
  constructor
  · rintro ⟨G,hG,hoff,hz⟩
    have he : G = fill F x₀ z := by
      funext x
      by_cases hx : x = x₀
      · subst x
        simpa only [fill_at_hole] using hz
      · rw [fill_off_hole F x₀ x z hx, hoff x hx]
    simpa only [he] using hG
  · intro h
    exact ⟨fill F x₀ z,h,fun x hx => fill_off_hole F x₀ x z hx,fill_at_hole F x₀ z⟩

/-- Exact all-completions answer for a literal punctured observation table. -/
theorem compatible_iff_capacity_and_matches [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y) :
    Compatible F x₀ k z ↔
      ∀ i, (completeTypes F x₀ i).card ≤ k i ∧
        ((completeTypes F x₀ i).card = k i →
          ∃ a : X i, Matches F x₀ i a ∧ z = F (Function.update x₀ i a)) := by
  rw [compatible_iff_fill, one_hole_iff]

/-- A single over-capacity observed axis refutes every completion. -/
theorem over_capacity_no_completion [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (i : I)
    (hi : k i < (completeTypes F x₀ i).card) (z : Y) :
    ¬ Compatible F x₀ k z := by
  intro h
  have := ((compatible_iff_capacity_and_matches F x₀ k z).mp h i).1
  omega

/-- If every observed axis has slack, every proposed label is attainable. -/
theorem slack_all_labels [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ)
    (hk : ∀ i, (completeTypes F x₀ i).card < k i) (z : Y) :
    Compatible F x₀ k z := by
  apply (compatible_iff_capacity_and_matches F x₀ k z).mpr
  intro i
  have := hk i
  exact ⟨by omega,fun he => by omega⟩

/-- Two matching axes make the three observed rectangle corners equal.
All of these corners differ from the missing tuple. -/
theorem matching_axes_corner [DecidableEq I] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (i j : I) (hij : i ≠ j) (a : X i) (b : X j)
    (ha : Matches F x₀ i a) (hb : Matches F x₀ j b) :
    F (Function.update x₀ i a) = F (Function.update (Function.update x₀ i a) j b) ∧
    F (Function.update x₀ j b) = F (Function.update (Function.update x₀ i a) j b) ∧
    Function.update (Function.update x₀ i a) j b ≠ x₀ := by
  constructor
  · apply hb.2
    · simp [Function.update_of_ne (Ne.symm hij)]
    · exact update_ne_hole x₀ x₀ i a ha.1
  constructor
  · rw [Function.update_comm hij]
    apply ha.2
    · simp [Function.update_of_ne hij]
    · exact update_ne_hole x₀ x₀ j b hb.1
  · exact update_ne_hole x₀ _ j b hb.1

/-- Two tight axes with compatible data force the unknown answer to the
observed opposite corner; no uniqueness assumption on their matches. -/
theorem two_tight_corner [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y)
    (i j : I) (hij : i ≠ j) (hi : (completeTypes F x₀ i).card = k i)
    (hj : (completeTypes F x₀ j).card = k j)
    (hc : Compatible F x₀ k z) :
    ∃ a : X i, ∃ b : X j, Matches F x₀ i a ∧ Matches F x₀ j b ∧
      z = F (Function.update (Function.update x₀ i a) j b) ∧
      Function.update (Function.update x₀ i a) j b ≠ x₀ := by
  have H := (compatible_iff_capacity_and_matches F x₀ k z).mp hc
  obtain ⟨a,ha,hza⟩ := (H i).2 hi
  obtain ⟨b,hb,_⟩ := (H j).2 hj
  have hh := matching_axes_corner F x₀ i j hij a b ha hb
  exact ⟨a,b,ha,hb,hza.trans hh.1,hh.2.2⟩

/-- If two different axes are tight, the set of compatible labels is
empty or a singleton. -/
theorem two_tight_unique [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (k : I → ℕ)
    (i j : I) (hij : i ≠ j) (hi : (completeTypes F x₀ i).card = k i)
    (hj : (completeTypes F x₀ j).card = k j) (z w : Y)
    (hz : Compatible F x₀ k z) (hw : Compatible F x₀ k w) : z = w := by
  have H := (compatible_iff_capacity_and_matches F x₀ k z).mp hz
  have G := (compatible_iff_capacity_and_matches F x₀ k w).mp hw
  obtain ⟨a,ha,hza⟩ := (H i).2 hi
  obtain ⟨b,hb,hwb⟩ := (G j).2 hj
  have hh := matching_axes_corner F x₀ i j hij a b ha hb
  exact hza.trans (hh.1.trans (hh.2.1.symm.trans hwb.symm))

/-- The stored dummy at the hole cannot affect any compatible answer. -/
theorem compatible_observation_congr (F G : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) (z : Y)
    (he : ∀ x, x ≠ x₀ → F x = G x) :
    Compatible F x₀ k z ↔ Compatible G x₀ k z := by
  constructor
  · rintro ⟨H,hH,hoff,hz⟩
    exact ⟨H,hH,fun x hx => (hoff x hx).trans (he x hx),hz⟩
  · rintro ⟨H,hH,hoff,hz⟩
    exact ⟨H,hH,fun x hx => (hoff x hx).trans (he x hx).symm,hz⟩

/-- A single axis's permitted labels; empty for overflow, unrestricted for
slack, and exactly the matching complete-cofactor labels for equality. -/
def axisAllowed [DecidableEq I] [∀ i, Fintype (X i)]
    (F : ((i : I) → X i) → Y) (x₀ : (i : I) → X i) (k : I → ℕ)
    (i : I) : Set Y :=
  {z | (completeTypes F x₀ i).card ≤ k i ∧
    ((completeTypes F x₀ i).card = k i →
      ∃ a : X i, Matches F x₀ i a ∧ z = F (Function.update x₀ i a))}

/-- The complete compatible-label set is the intersection of all axis
sets, including the empty-index family for which the intersection is all Y. -/
theorem all_completions_eq_intersection [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (F : ((i : I) → X i) → Y)
    (x₀ : (i : I) → X i) (k : I → ℕ) :
    {z | Compatible F x₀ k z} = ⋂ i, axisAllowed F x₀ k i := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, axisAllowed]
  exact compatible_iff_capacity_and_matches F x₀ k z

/-- Boolean-capacity specialization directly matches the protected fixed
Boolean block existence predicate without an active-support assumption. -/
theorem boolean_realizable_iff_two_slices [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (x₀ : (i : I) → X i)
    (F : ((i : I) → X i) → Y) :
    (∃ b : ∀ i, X i → Bool, ∃ H : (I → Bool) → Y,
      (fun x => H (fun i => b i (x i))) = F) ↔
      ∀ i, (sliceTypes F i).card ≤ 2 := by
  rw [← boolean_capacity_iff, realizable_iff_slice_capacity x₀]

#print axioms mem_sliceTypes
#print axioms slice_capacity_necessary
#print axioms equal_slices_force_equal
#print axioms realizable_iff_slice_capacity
#print axioms fill_at_hole
#print axioms fill_off_hole
#print axioms mem_completeTypes
#print axioms update_ne_hole
#print axioms complete_slice_unchanged
#print axioms sliceTypes_fill
#print axioms fill_slice_eq_iff_match
#print axioms one_hole_iff
#print axioms boolean_capacity_iff
#print axioms compatible_iff_fill
#print axioms compatible_iff_capacity_and_matches
#print axioms over_capacity_no_completion
#print axioms slack_all_labels
#print axioms matching_axes_corner
#print axioms two_tight_corner
#print axioms two_tight_unique
#print axioms compatible_observation_congr
#print axioms all_completions_eq_intersection
#print axioms boolean_realizable_iff_two_slices

end D5.S3.Observer.Separation.FixedBlockSliceCapacity
