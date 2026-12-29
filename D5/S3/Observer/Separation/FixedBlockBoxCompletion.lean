/- GID: D5/S3/Observer/Separation/FixedBlockBoxCompletion
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockBoxCompletion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cartesian-box partial tables admit exact fixed-block completion precisely when outside full plus unmatched inside partial cofactor types fit each independent capacity; candidate labels at missing points are characterized by saturated matching axes. -/

import D5.S3.Observer.Separation.FixedBlockSliceCapacity

/-!
# Exact fixed-block completion on the complement of a Cartesian box

This extends FixedBlockSliceCapacity from one omitted tuple to an arbitrary
Cartesian missing box. Observed means that at least one coordinate lies
outside its prescribed hole-coordinate set. No finite output-type hypothesis
is needed. At each axis all complete outside types require distinct tags,
while each unmatched inside partial restriction requires one new tag.
An inside partial restriction matching an outside complete type may reuse it.

The key sufficiency lemma is path constancy on the observed complement:
for two same-code observed tuples, first install an outside coordinate of
the target and then change all remaining coordinates preserving that witness.
This makes the independent local color conditions globally sufficient.

For a prescribed missing point, an axis is forced precisely when its
required tag count fills the capacity and its partial restriction has an
outside match. A slack axis can assign the target a fresh tag; an unmatched
partial type already has an inside-only tag. On forced axes choose a matching
outside cofactor supplying the proposed label. The pointwise label test is
necessary and sufficient. As in the one-hole theorem, two forced axes make
the adjacent observed corner labels agree with their common opposite corner.
The result does not cover arbitrary non-Cartesian missing subsets or
simultaneous prescribed values at several missing points.
-/


set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockBoxCompletion

open Function Finset
open D5.S3.Observer.Separation.FixedBlockSliceCapacity
universe u v w
variable {I : Type u} {X : I → Type v} {Y : Type w}

/-- Observed points are precisely the complement of a Cartesian hole. -/
def Observed (H : (i : I) → Set (X i)) (x : (i : I) → X i) : Prop :=
  ∃ i, x i ∉ H i

def OtherObserved (H : (i : I) → Set (X i)) (i : I) (x : (i : I) → X i) : Prop :=
  ∃ j, j ≠ i ∧ x j ∉ H j

/-- The part of any slice visible even when its own coordinate lies
inside the missing Cartesian box. -/
def partialKey [DecidableEq I] (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (i : I) (a : X i) :
    {x : ((j : I) → X j) // OtherObserved H i x} → Y :=
  fun x => slice F i a x.val

/-- An axis coloring must preserve partial cofactors, and full cofactors
when comparing two outside coordinate values. -/
def ColorAdmissible [DecidableEq I] (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (b : ∀ i, X i → Fin (k i)) : Prop :=
  ∀ i a a', b i a = b i a' →
    partialKey H F i a = partialKey H F i a' ∧
      (a ∉ H i → a' ∉ H i → slice F i a = slice F i a')

def BoxCompatible (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (k : I → ℕ) : Prop :=
  ∃ G : ((i : I) → X i) → Y, Realizable k G ∧
    ∀ x, Observed H x → G x = F x

theorem admissible_of_realization [DecidableEq I] (H : (i : I) → Set (X i))
    (F G : ((i : I) → X i) → Y) (k : I → ℕ)
    (b : ∀ i, X i → Fin (k i)) (K : ((i : I) → Fin (k i)) → Y)
    (hG : ∀ x, G x = K (fun i => b i (x i)))
    (hobs : ∀ x, Observed H x → G x = F x) :
    ColorAdmissible H F k b := by
  intro i a a' he
  have hs (x : (j : I) → X j) : G (Function.update x i a) =
      G (Function.update x i a') := by
    rw [hG,hG]
    apply congrArg K
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [he]
    · simp [Function.update_of_ne hj]
  constructor
  · funext x
    obtain ⟨j,hji,hj⟩ := x.property
    have h₁ : Observed H (Function.update x.val i a) := ⟨j,by simpa [Function.update_of_ne hji]⟩
    have h₂ : Observed H (Function.update x.val i a') := ⟨j,by simpa [Function.update_of_ne hji]⟩
    simpa only [partialKey,slice, hobs _ h₁, hobs _ h₂] using hs x.val
  · intro ha ha'
    funext x
    have h₁ : Observed H (Function.update x i a) := ⟨i,by simpa⟩
    have h₂ : Observed H (Function.update x i a') := ⟨i,by simpa⟩
    simpa only [slice,hobs _ h₁,hobs _ h₂] using hs x

theorem update_own [DecidableEq I] (x : (i : I) → X i) (i : I) :
    Function.update x i (x i) = x := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Function.update_of_ne hj]

/-- Once two observed points share an outside coordinate value, every
coordinate replacement can keep that witness outside. -/
theorem same_code_common_outside [DecidableEq I] [Fintype I]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (b : ∀ i, X i → Fin (k i)) (hb : ColorAdmissible H F k b)
    (x y : (i : I) → X i) (hc : ∀ i, b i (x i) = b i (y i))
    (j : I) (hxj : x j = y j) (hj : x j ∉ H j) : F x = F y := by
  classical
  let mix : Finset I → ((i : I) → X i) := fun s i => if i ∈ s then y i else x i
  have hmix (s : Finset I) : F x = F (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      refine ih.trans ?_
      have h₁ : Function.update (mix s) i (x i) = mix s := by
        funext z
        rcases eq_or_ne z i with rfl | hz
        · simp [mix,hi]
        · simp [Function.update_of_ne hz]
      have h₂ : Function.update (mix s) i (y i) = mix (insert i s) := by
        funext z
        rcases eq_or_ne z i with rfl | hz
        · simp [mix]
        · simp [mix,hz]
      by_cases hij : i = j
      · subst i
        rw [← h₁, ← h₂, hxj]
      · have hother : OtherObserved H i (mix s) := ⟨j,Ne.symm hij,by simp [mix,← hxj,hj]⟩
        have he := congrFun (hb i _ _ (hc i)).1 ⟨mix s,hother⟩
        simpa only [partialKey,slice,h₁,h₂] using he
  simpa [mix] using hmix Finset.univ

/-- Two observed points of identical code have identical outputs. If
their outside witnesses differ, first install the target witness. -/
theorem same_code_observed [DecidableEq I] [Fintype I]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (b : ∀ i, X i → Fin (k i)) (hb : ColorAdmissible H F k b)
    (x y : (i : I) → X i) (hc : ∀ i, b i (x i) = b i (y i))
    (hx : Observed H x) (hy : Observed H y) : F x = F y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  let p := Function.update x j (y j)
  have hxp : F x = F p := by
    by_cases hij : i = j
    · subst i
      have hh := congrFun ((hb j _ _ (hc j)).2 hi hj) x
      simpa only [slice,update_own,p] using hh
    · have hother : OtherObserved H j x := ⟨i,hij,hi⟩
      have hh := congrFun ((hb j _ _ (hc j)).1) ⟨x,hother⟩
      simpa only [partialKey,slice,update_own,p] using hh
  refine hxp.trans (same_code_common_outside H F k b hb p y ?_ j (by simp [p]) (by simp [p,hj]))
  intro z
  rcases eq_or_ne z j with rfl | hz
  · simp [p]
  · simpa [p,Function.update_of_ne hz] using hc z

/-- Exact factorization criterion on a Cartesian puncture, without
enumerating possible completions. -/
theorem box_compatible_iff_admissible [DecidableEq I] [Fintype I]
    (x₀ : (i : I) → X i) (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (k : I → ℕ) :
    BoxCompatible H F k ↔
      ∃ b : ∀ i, X i → Fin (k i), ColorAdmissible H F k b := by
  classical
  constructor
  · rintro ⟨G,⟨b,K,hG⟩,hobs⟩
    exact ⟨b,admissible_of_realization H F G k b K hG hobs⟩
  · rintro ⟨b,hb⟩
    let code : {x : ((i : I) → X i) // Observed H x} → (i : I) → Fin (k i) :=
      fun x i => b i (x.val i)
    have fact : Function.FactorsThrough (fun x => F x.val) code := by
      intro x y he
      exact same_code_observed H F k b hb x.val y.val (congrFun he) x.property y.property
    let : Nonempty Y := ⟨F x₀⟩
    obtain ⟨K,hK⟩ := (Function.factorsThrough_iff _).mp fact
    refine ⟨fun x => K (fun i => b i (x i)),⟨b,K,fun _ => rfl⟩,?_⟩
    intro x hx
    exact (congrFun hK ⟨x,hx⟩).symm

/-- Distinct fully observed outside cofactors. -/
noncomputable def outsideFullTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    Finset (((j : I) → X j) → Y) := by
  classical
  exact (Finset.univ.filter (fun a : X i => a ∉ H i)).image (slice F i)

/-- Restrictions of the outside full cofactors to contexts observed even
when the coordinate lies inside. -/
noncomputable def outsidePartialTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    Finset ({x : ((j : I) → X j) // OtherObserved H i x} → Y) := by
  classical
  exact (Finset.univ.filter (fun a : X i => a ∉ H i)).image (partialKey H F i)

/-- New partial types: inside cofactors whose observed restriction is not
already represented by any complete outside cofactor. -/
noncomputable def unmatchedPartialTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    Finset ({x : ((j : I) → X j) // OtherObserved H i x} → Y) := by
  classical
  exact ((Finset.univ.filter (fun a : X i => a ∈ H i)).image
    (partialKey H F i)).filter (fun p => p ∉ outsidePartialTypes H F i)

theorem mem_outsideFullTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (f : ((j : I) → X j) → Y) :
    f ∈ outsideFullTypes H F i ↔ ∃ a : X i, a ∉ H i ∧ slice F i a = f := by
  classical
  simp [outsideFullTypes]

theorem mem_outsidePartialTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (f : {x : ((j : I) → X j) // OtherObserved H i x} → Y) :
    f ∈ outsidePartialTypes H F i ↔ ∃ a : X i, a ∉ H i ∧ partialKey H F i a = f := by
  classical
  simp [outsidePartialTypes]

theorem mem_unmatchedPartialTypes [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (f : {x : ((j : I) → X j) // OtherObserved H i x} → Y) :
    f ∈ unmatchedPartialTypes H F i ↔
      (∃ a : X i, a ∈ H i ∧ partialKey H F i a = f) ∧ f ∉ outsidePartialTypes H F i := by
  classical
  simp [unmatchedPartialTypes]

/-- Disjoint class tags: every complete type is distinct, and every new
partial type requires its own extra tag. -/
abbrev AxisClass [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :=
  ↑(outsideFullTypes H F i) ⊕ ↑(unmatchedPartialTypes H F i)

noncomputable def outsideRep [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (s : ↑(outsideFullTypes H F i)) : X i :=
  Classical.choose ((mem_outsideFullTypes H F i s.val).mp s.property)

theorem outsideRep_spec [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (s : ↑(outsideFullTypes H F i)) :
    outsideRep H F i s ∉ H i ∧ slice F i (outsideRep H F i s) = s.val :=
  Classical.choose_spec ((mem_outsideFullTypes H F i s.val).mp s.property)

noncomputable def unmatchedRep [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (s : ↑(unmatchedPartialTypes H F i)) : X i :=
  Classical.choose ((mem_unmatchedPartialTypes H F i s.val).mp s.property).1

theorem unmatchedRep_spec [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (s : ↑(unmatchedPartialTypes H F i)) :
    unmatchedRep H F i s ∈ H i ∧ partialKey H F i (unmatchedRep H F i s) = s.val :=
  Classical.choose_spec ((mem_unmatchedPartialTypes H F i s.val).mp s.property).1

/-- Local axis color condition, written without a whole code family. -/
def AxisAdmissible [DecidableEq I] (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (i : I) {n : ℕ} (b : X i → Fin n) : Prop :=
  ∀ a a', b a = b a' →
      partialKey H F i a = partialKey H F i a' ∧
      (a ∉ H i → a' ∉ H i → slice F i a = slice F i a')

noncomputable def axisRepresentative [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    AxisClass H F i → X i :=
  Sum.elim (outsideRep H F i) (unmatchedRep H F i)

/-- The disjoint class tags inject into every admissible coordinate code. -/
theorem axisClassCode_injective [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) {n : ℕ}
    (b : X i → Fin n) (hb : AxisAdmissible H F i b) :
    Injective (b ∘ axisRepresentative H F i) := by
  classical
  have cross (p : ↑(outsideFullTypes H F i)) (q : ↑(unmatchedPartialTypes H F i)) :
      b (outsideRep H F i p) ≠ b (unmatchedRep H F i q) := by
    intro he
    have hp := outsideRep_spec H F i p
    have hq := unmatchedRep_spec H F i q
    have hh := (hb _ _ he).1
    apply ((mem_unmatchedPartialTypes H F i q.val).mp q.property).2
    exact (mem_outsidePartialTypes H F i q.val).mpr
      ⟨outsideRep H F i p,hp.1,hh.trans hq.2⟩
  intro p q he
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have hp := outsideRep_spec H F i p
      have hq := outsideRep_spec H F i q
      have hh := (hb _ _ he).2 hp.1 hq.1
      exact congrArg Sum.inl (Subtype.ext (hp.2.symm.trans (hh.trans hq.2)))
    | inr q => exact False.elim (cross p q he)
  | inr p =>
    cases q with
    | inl q => exact False.elim (cross q p he.symm)
    | inr q =>
      have hp := unmatchedRep_spec H F i p
      have hq := unmatchedRep_spec H F i q
      have hh := (hb _ _ he).1
      exact congrArg Sum.inr (Subtype.ext (hp.2.symm.trans (hh.trans hq.2)))

theorem admissible_axis_capacity_necessary [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (b : ∀ i, X i → Fin (k i)) (hb : ColorAdmissible H F k b) (i : I) :
    (outsideFullTypes H F i).card + (unmatchedPartialTypes H F i).card ≤ k i := by
  classical
  have hc := Fintype.card_le_of_injective _ (axisClassCode_injective H F i (b i) (hb i))
  simpa [AxisClass] using hc

/-- Assign each coordinate value to its complete type, to one existing
complete type with matching partial restriction, or to a new partial type. -/
noncomputable def axisKey [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) (a : X i) :
    AxisClass H F i := by
  classical
  exact if ha : a ∉ H i then
    Sum.inl ⟨slice F i a,(mem_outsideFullTypes H F i _).mpr ⟨a,ha,rfl⟩⟩
  else if hp : partialKey H F i a ∈ outsidePartialTypes H F i then
    let q := Classical.choose ((mem_outsidePartialTypes H F i _).mp hp)
    let hq := Classical.choose_spec ((mem_outsidePartialTypes H F i _).mp hp)
    Sum.inl ⟨slice F i q,(mem_outsideFullTypes H F i _).mpr ⟨q,hq.1,rfl⟩⟩
  else
    Sum.inr ⟨partialKey H F i a,(mem_unmatchedPartialTypes H F i _).mpr
      ⟨⟨a,by by_contra hz; exact ha hz,rfl⟩,hp⟩⟩

def classPartial [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    AxisClass H F i → ({x : ((j : I) → X j) // OtherObserved H i x} → Y)
  | Sum.inl p => fun x => p.val x.val
  | Sum.inr p => p.val

theorem classPartial_axisKey [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) (a : X i) :
    classPartial H F i (axisKey H F i a) = partialKey H F i a := by
  classical
  unfold axisKey
  split
  · rfl
  · split
    · rename_i h hp
      exact (Classical.choose_spec ((mem_outsidePartialTypes H F i _).mp hp)).2
    · rfl

theorem axisKey_equal_outside [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) (a a' : X i)
    (he : axisKey H F i a = axisKey H F i a') (ha : a ∉ H i) (ha' : a' ∉ H i) :
    slice F i a = slice F i a' := by
  classical
  simpa [axisKey,ha,ha'] using he

/-- The explicit class coloring fits in the stated capacities. -/
theorem admissible_of_axis_capacity [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (hk : ∀ i, (outsideFullTypes H F i).card + (unmatchedPartialTypes H F i).card ≤ k i) :
    ∃ b : ∀ i, X i → Fin (k i), ColorAdmissible H F k b := by
  classical
  have hinj (i : I) : ∃ e : AxisClass H F i → Fin (k i), Injective e := by
    let e := Fintype.equivFin (AxisClass H F i)
    have hc : Fintype.card (AxisClass H F i) ≤ k i := by simpa [AxisClass] using hk i
    refine ⟨fun a => ⟨(e a).val,Nat.lt_of_lt_of_le (e a).isLt hc⟩,?_⟩
    intro a b he
    exact e.injective (Fin.ext (congrArg (fun t : Fin (k i) => t.val) he))
  choose e he using hinj
  refine ⟨fun i a => e i (axisKey H F i a),?_⟩
  intro i a a' h
  have hh := he i h
  constructor
  · have hp := congrArg (classPartial H F i) hh
    simpa only [classPartial_axisKey] using hp
  · exact axisKey_equal_outside H F i a a' hh

/-- Exact Cartesian-box completion criterion: the complete outside slice
types plus the unmatched inside partial types fit each independent cap. -/
theorem box_compatible_iff_axis_capacity [DecidableEq I] [Fintype I]
    [∀ i, Fintype (X i)] (x₀ : (i : I) → X i)
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ) :
    BoxCompatible H F k ↔
      ∀ i, (outsideFullTypes H F i).card + (unmatchedPartialTypes H F i).card ≤ k i := by
  rw [box_compatible_iff_admissible x₀]
  constructor
  · rintro ⟨b,hb⟩
    exact admissible_axis_capacity_necessary H F k b hb
  · exact admissible_of_axis_capacity H F k

/-- Capacity use of an axis, counting complete and new partial types. -/
noncomputable def axisCount [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) : ℕ :=
  (outsideFullTypes H F i).card + (unmatchedPartialTypes H F i).card

theorem card_axisClass [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I) :
    Fintype.card (AxisClass H F i) = axisCount H F i := by
  simp [AxisClass,axisCount]

/-- At a proposed missing point only a saturated axis with a partial type
already represented outside is forced to share an outside code. -/
def Forced [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) : Prop :=
  axisCount H F i = k i ∧ partialKey H F i (x i) ∈ outsidePartialTypes H F i

/-- A local code is point-safe for z exactly when any outside value
sharing the missing coordinate code supplies the observed label z. -/
def AxisPointSafe [DecidableEq I] (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (x : (i : I) → X i) (i : I)
    (z : Y) {n : ℕ} (b : X i → Fin n) : Prop :=
  ∀ a, a ∉ H i → b a = b (x i) → z = F (Function.update x i a)

/-- Saturation forces a matching outside representative for every
matched partial type. -/
theorem forced_outside_collision [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) (b : X i → Fin (k i))
    (hb : AxisAdmissible H F i b) (hf : Forced H F k x i) :
    ∃ a : X i, a ∉ H i ∧ b a = b (x i) ∧
      partialKey H F i a = partialKey H F i (x i) := by
  classical
  have hinj := axisClassCode_injective H F i b hb
  have hcard : Fintype.card (AxisClass H F i) = Fintype.card (Fin (k i)) := by
    rw [card_axisClass,Fintype.card_fin]
    exact hf.1
  have hsurj := ((Fintype.bijective_iff_injective_and_card
      (b ∘ axisRepresentative H F i)).mpr ⟨hinj,hcard⟩).2
  obtain ⟨p,hp⟩ := hsurj (b (x i))
  cases p with
  | inl p =>
    exact ⟨outsideRep H F i p,(outsideRep_spec H F i p).1,hp,(hb _ _ hp).1⟩
  | inr p =>
    have hspec := unmatchedRep_spec H F i p
    have hh := (hb _ _ hp).1
    have hmatch : p.val = partialKey H F i (x i) := hspec.2.symm.trans hh
    exact False.elim (((mem_unmatchedPartialTypes H F i p.val).mp p.property).2
      (hmatch ▸ hf.2))

/-- Equal explicit tags imply local admissibility. This form also allows
one matched inside value to choose a different compatible full type. -/
theorem admissible_of_tagging [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (i : I)
    (tag : X i → AxisClass H F i)
    (hp : ∀ a, classPartial H F i (tag a) = partialKey H F i a)
    (ho : ∀ a, a ∉ H i → tag a = axisKey H F i a)
    {n : ℕ} (e : AxisClass H F i → Fin n) (he : Injective e) :
    AxisAdmissible H F i (e ∘ tag) := by
  intro a a' hh
  have hkey := he hh
  constructor
  · have hpartial := congrArg (classPartial H F i) hkey
    simpa only [hp] using hpartial
  · intro ha ha'
    rw [ho a ha,ho a' ha'] at hkey
    exact axisKey_equal_outside H F i a a' hkey ha ha'

/-- If an axis capacity has slack, allocate a fresh color to the target
coordinate; it cannot collide with any outside coordinate. -/
theorem slack_axis_point_safe [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) (hx : x i ∈ H i) (z : Y)
    (hs : axisCount H F i < k i) :
    ∃ b : X i → Fin (k i), AxisAdmissible H F i b ∧ AxisPointSafe H F x i z b := by
  classical
  let e := Fintype.equivFin (AxisClass H F i)
  have hsize : Fintype.card (AxisClass H F i) < k i := by simpa only [card_axisClass] using hs
  let enc : AxisClass H F i → Fin (k i) :=
    fun p => Fin.castLE (Nat.le_of_lt hsize) (e p)
  let fresh : Fin (k i) := ⟨Fintype.card (AxisClass H F i),hsize⟩
  have henc : Injective enc := by
    intro a b hh
    exact e.injective (Fin.ext (congrArg (fun t : Fin (k i) => t.val) hh))
  have hfresh (p : AxisClass H F i) : enc p ≠ fresh := by
    intro hh
    have he := congrArg (fun t : Fin (k i) => t.val) hh
    have hn := (e p).isLt
    change (e p).val = Fintype.card (AxisClass H F i) at he
    omega
  let b : X i → Fin (k i) := fun a => if a = x i then fresh else enc (axisKey H F i a)
  have hbase := admissible_of_tagging H F i (axisKey H F i)
    (classPartial_axisKey H F i) (fun _ _ => rfl) enc henc
  refine ⟨b,?_,?_⟩
  · intro a a' hh
    by_cases ha : a = x i
    · by_cases ha' : a' = x i
      · subst a
        subst a'
        exact ⟨rfl,fun _ _ => rfl⟩
      · have hneq : fresh = enc (axisKey H F i a') := by simpa [b,ha,ha'] using hh
        exact False.elim (hfresh _ hneq.symm)
    · by_cases ha' : a' = x i
      · have hneq : enc (axisKey H F i a) = fresh := by simpa [b,ha,ha'] using hh
        exact False.elim (hfresh _ hneq)
      · apply hbase
        simpa [Function.comp_def,b,ha,ha'] using hh
  · intro a ha hh
    have hne : a ≠ x i := fun h => ha (h.symm ▸ hx)
    have heq : enc (axisKey H F i a) = fresh := by simpa [b,hne] using hh
    exact False.elim (hfresh _ heq)

/-- An unmatched target partial type has its own new class among the
required tags and hence no outside collision. -/
theorem unmatched_axis_point_safe [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) (hx : x i ∈ H i) (z : Y)
    (hs : axisCount H F i ≤ k i)
    (hu : partialKey H F i (x i) ∉ outsidePartialTypes H F i) :
    ∃ b : X i → Fin (k i), AxisAdmissible H F i b ∧ AxisPointSafe H F x i z b := by
  classical
  let e := Fintype.equivFin (AxisClass H F i)
  have hsize : Fintype.card (AxisClass H F i) ≤ k i := by simpa only [card_axisClass] using hs
  let enc : AxisClass H F i → Fin (k i) := fun p => Fin.castLE hsize (e p)
  have henc : Injective enc := by
    intro a b hh
    exact e.injective (Fin.ext (congrArg (fun t : Fin (k i) => t.val) hh))
  refine ⟨enc ∘ axisKey H F i,
    admissible_of_tagging H F i _ (classPartial_axisKey H F i) (fun _ _ => rfl) enc henc,?_⟩
  intro a ha hh
  have hkey := henc hh
  simp [axisKey,ha,hx,hu] at hkey

/-- When a target partial type matches a selected outside cofactor, choose
its full tag. Every outside collision then has exactly that full cofactor. -/
theorem matched_axis_point_safe [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) (hx : x i ∈ H i) (z : Y)
    (hs : axisCount H F i ≤ k i) (a : X i) (ha : a ∉ H i)
    (hm : partialKey H F i a = partialKey H F i (x i))
    (hz : z = F (Function.update x i a)) :
    ∃ b : X i → Fin (k i), AxisAdmissible H F i b ∧ AxisPointSafe H F x i z b := by
  classical
  let e := Fintype.equivFin (AxisClass H F i)
  have hsize : Fintype.card (AxisClass H F i) ≤ k i := by simpa only [card_axisClass] using hs
  let enc : AxisClass H F i → Fin (k i) := fun p => Fin.castLE hsize (e p)
  have henc : Injective enc := by
    intro p q hh
    exact e.injective (Fin.ext (congrArg (fun t : Fin (k i) => t.val) hh))
  let tag : X i → AxisClass H F i :=
    fun v => if v = x i then axisKey H F i a else axisKey H F i v
  have hpartial (v : X i) : classPartial H F i (tag v) = partialKey H F i v := by
    by_cases hv : v = x i <;> simp [tag,hv,classPartial_axisKey,hm]
  have houtside (v : X i) (hv : v ∉ H i) : tag v = axisKey H F i v := by
    have hne : v ≠ x i := fun h => hv (h.symm ▸ hx)
    simp [tag,hne]
  refine ⟨enc ∘ tag,admissible_of_tagging H F i tag hpartial houtside enc henc,?_⟩
  intro v hv hh
  have hkey := henc hh
  rw [houtside v hv] at hkey
  have hkeyx : tag (x i) = axisKey H F i a := by simp [tag]
  rw [hkeyx] at hkey
  have hf := axisKey_equal_outside H F i v a hkey hv ha
  exact hz.trans (congrFun hf x).symm

/-- Exact per-axis candidate-color criterion. The only nontrivial label
restriction is a tight, already-matched partial type. -/
theorem axis_point_safe_iff [DecidableEq I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (i : I) (hx : x i ∈ H i) (z : Y)
    (hs : axisCount H F i ≤ k i) :
    (∃ b : X i → Fin (k i), AxisAdmissible H F i b ∧ AxisPointSafe H F x i z b) ↔
      (Forced H F k x i → ∃ a : X i, a ∉ H i ∧
        partialKey H F i a = partialKey H F i (x i) ∧ z = F (Function.update x i a)) := by
  classical
  constructor
  · rintro ⟨b,hb,hz⟩ hf
    obtain ⟨a,ha,hc,hm⟩ := forced_outside_collision H F k x i b hb hf
    exact ⟨a,ha,hm,hz a ha hc⟩
  · intro hz
    by_cases hlt : axisCount H F i < k i
    · exact slack_axis_point_safe H F k x i hx z hlt
    by_cases hm : partialKey H F i (x i) ∈ outsidePartialTypes H F i
    · obtain ⟨a,ha,he,haZ⟩ := hz ⟨by omega,hm⟩
      exact matched_axis_point_safe H F k x i hx z hs a ha he haZ
    · exact unmatched_axis_point_safe H F k x i hx z hs hm

/-- A prescribed point in the missing box may have a compatible total
completion with a specified label. -/
def BoxLabelCompatible (H : (i : I) → Set (X i))
    (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (z : Y) : Prop :=
  ∃ G : ((i : I) → X i) → Y, Realizable k G ∧
    (∀ y, Observed H y → G y = F y) ∧ G x = z

theorem observed_ne_inside (H : (i : I) → Set (X i))
    (x y : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (hy : Observed H y) : y ≠ x := by
  intro he
  obtain ⟨i,hi⟩ := hy
  exact hi (he.symm ▸ hx i)

/-- Any observed point sharing a point-safe code with the missing point
already carries its proposed label. -/
theorem observed_collision_label [DecidableEq I] [Fintype I]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (z : Y) (b : ∀ i, X i → Fin (k i))
    (hb : ColorAdmissible H F k b) (hs : ∀ i, AxisPointSafe H F x i z (b i))
    (y : (i : I) → X i) (hy : Observed H y) (hc : ∀ i, b i (y i) = b i (x i)) :
    z = F y := by
  obtain ⟨i,hi⟩ := hy
  let p := Function.update x i (y i)
  have hp : Observed H p := ⟨i,by simpa [p] using hi⟩
  have hcode (j : I) : b j (p j) = b j (y j) := by
    rcases eq_or_ne j i with rfl | hj
    · simp [p]
    · simpa [p,Function.update_of_ne hj] using (hc j).symm
  exact (hs i (y i) hi (hc i)).trans (same_code_observed H F k b hb p y hcode hp ⟨i,hi⟩)

/-- Global prescribed-point compatibility is equivalent to admissible
axis colors that are point-safe for the proposed label. -/
theorem box_label_iff_safe_colors [DecidableEq I] [Fintype I]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (z : Y) :
    BoxLabelCompatible H F k x z ↔
      ∃ b : ∀ i, X i → Fin (k i), ColorAdmissible H F k b ∧
        ∀ i, AxisPointSafe H F x i z (b i) := by
  classical
  constructor
  · rintro ⟨G,⟨b,K,hG⟩,hobs,hz⟩
    refine ⟨b,admissible_of_realization H F G k b K hG hobs,?_⟩
    intro i a ha he
    have hcode : (fun j => b j (Function.update x i a j)) = fun j => b j (x j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [he]
      · simp [Function.update_of_ne hj]
    have hobs' : Observed H (Function.update x i a) := ⟨i,by simpa using ha⟩
    rw [← hobs _ hobs', hG _, hcode, ← hG x, hz]
  · rintro ⟨b,hb,hs⟩
    let P := {v : ((i : I) → X i) // Observed H v ∨ v = x}
    let code : P → (i : I) → Fin (k i) := fun v i => b i (v.val i)
    let value : P → Y := fun v => fill F x z v.val
    have fact : Function.FactorsThrough value code := by
      intro v w he
      change fill F x z v.val = fill F x z w.val
      have hcode := congrFun he
      rcases v.property with hv | hv <;> rcases w.property with hw | hw
      · rw [fill_off_hole F x v.val z (observed_ne_inside H x v.val hx hv),
          fill_off_hole F x w.val z (observed_ne_inside H x w.val hx hw)]
        exact same_code_observed H F k b hb v.val w.val hcode hv hw
      · rw [hw,fill_at_hole,fill_off_hole F x v.val z (observed_ne_inside H x v.val hx hv)]
        exact (observed_collision_label H F k x z b hb hs v.val hv (by simpa [code,hw] using hcode)).symm
      · rw [hv,fill_at_hole,fill_off_hole F x w.val z (observed_ne_inside H x w.val hx hw)]
        exact observed_collision_label H F k x z b hb hs w.val hw (by
          intro i
          simpa [code,hv] using (hcode i).symm)
      · rw [hv,hw]
    let : Nonempty Y := ⟨z⟩
    obtain ⟨K,hK⟩ := (Function.factorsThrough_iff _).mp fact
    refine ⟨fun v => K (fun i => b i (v i)),⟨b,K,fun _ => rfl⟩,?_,?_⟩
    · intro y hy
      have hh := (congrFun hK ⟨y,Or.inl hy⟩).symm
      simpa [value,code,fill_off_hole F x y z (observed_ne_inside H x y hx hy)] using hh
    · have hh := (congrFun hK ⟨x,Or.inr rfl⟩).symm
      simpa [value,code] using hh

/-- Exact all-completions label criterion for any prescribed point of a
Cartesian missing box. A shared label is required only on forced axes. -/
theorem box_label_iff_forced_axes [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (z : Y) :
    BoxLabelCompatible H F k x z ↔
      (∀ i, axisCount H F i ≤ k i) ∧
      (∀ i, Forced H F k x i → ∃ a : X i, a ∉ H i ∧
        partialKey H F i a = partialKey H F i (x i) ∧ z = F (Function.update x i a)) := by
  classical
  rw [box_label_iff_safe_colors H F k x hx]
  constructor
  · rintro ⟨b,hb,hz⟩
    have hc (i : I) : axisCount H F i ≤ k i :=
      admissible_axis_capacity_necessary H F k b hb i
    refine ⟨hc,?_⟩
    intro i
    exact (axis_point_safe_iff H F k x i (hx i) z (hc i)).mp ⟨b i,hb i,hz i⟩
  · rintro ⟨hc,hz⟩
    have hcode (i : I) := (axis_point_safe_iff H F k x i (hx i) z (hc i)).mpr (hz i)
    choose b hb hs using hcode
    exact ⟨b,hb,hs⟩

/-- No forced axis means every candidate label is attainable, if the
underlying Cartesian puncture is feasible. -/
theorem box_no_forced_all_labels [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (z : Y)
    (hc : ∀ i, axisCount H F i ≤ k i) (hf : ∀ i, ¬ Forced H F k x i) :
    BoxLabelCompatible H F k x z :=
  (box_label_iff_forced_axes H F k x hx z).mpr ⟨hc,fun i h => False.elim (hf i h)⟩

/-- Two outside matching partial types identify a common observed corner. -/
theorem box_matching_corner [DecidableEq I]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y)
    (x : (i : I) → X i) (i j : I) (hij : i ≠ j)
    (a : X i) (b : X j) (ha : a ∉ H i) (hb : b ∉ H j)
    (hpa : partialKey H F i a = partialKey H F i (x i))
    (hpb : partialKey H F j b = partialKey H F j (x j)) :
    F (Function.update x i a) = F (Function.update (Function.update x i a) j b) ∧
    F (Function.update x j b) = F (Function.update (Function.update x i a) j b) ∧
    Observed H (Function.update (Function.update x i a) j b) := by
  let p := Function.update x i a
  let q := Function.update x j b
  have hp : OtherObserved H j p := ⟨i,hij,by simp [p,ha]⟩
  have hq : OtherObserved H i q := ⟨j,Ne.symm hij,by simp [q,hb]⟩
  have h₁ := congrFun hpb ⟨p,hp⟩
  have h₂ := congrFun hpa ⟨q,hq⟩
  have hpu : Function.update p j (x j) = p := by
    have he : p j = x j := by simp [p,Function.update_of_ne (Ne.symm hij)]
    rw [← he, update_own]
  have hqu : Function.update q i (x i) = q := by
    have he : q i = x i := by simp [q,Function.update_of_ne hij]
    rw [← he, update_own]
  refine ⟨?_,?_,⟨j,by simp [hb]⟩⟩
  · simpa only [partialKey,slice,hpu,p] using h₁.symm
  · rw [Function.update_comm hij]
    simpa only [partialKey,slice,hqu,q] using h₂.symm

/-- If two distinct axes are forced, a compatible candidate equals an
observed opposite corner, and all compatible labels are equal. -/
theorem box_two_forced_corner [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (z : Y)
    (i j : I) (hij : i ≠ j) (hi : Forced H F k x i) (hj : Forced H F k x j)
    (hc : BoxLabelCompatible H F k x z) :
    ∃ a : X i, ∃ b : X j, a ∉ H i ∧ b ∉ H j ∧
      z = F (Function.update (Function.update x i a) j b) ∧
      Observed H (Function.update (Function.update x i a) j b) := by
  have h := (box_label_iff_forced_axes H F k x hx z).mp hc
  obtain ⟨a,ha,hpa,hza⟩ := h.2 i hi
  obtain ⟨b,hb,hpb,_⟩ := h.2 j hj
  have hr := box_matching_corner H F x i j hij a b ha hb hpa hpb
  exact ⟨a,b,ha,hb,hza.trans hr.1,hr.2.2⟩

theorem box_two_forced_unique [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)]
    (H : (i : I) → Set (X i)) (F : ((i : I) → X i) → Y) (k : I → ℕ)
    (x : (i : I) → X i) (hx : ∀ i, x i ∈ H i) (z w : Y)
    (i j : I) (hij : i ≠ j) (hi : Forced H F k x i) (hj : Forced H F k x j)
    (hz : BoxLabelCompatible H F k x z) (hw : BoxLabelCompatible H F k x w) : z = w := by
  obtain ⟨a,ha,hpa,hza⟩ := ((box_label_iff_forced_axes H F k x hx z).mp hz).2 i hi
  obtain ⟨b,hb,hpb,hwb⟩ := ((box_label_iff_forced_axes H F k x hx w).mp hw).2 j hj
  have hr := box_matching_corner H F x i j hij a b ha hb hpa hpb
  exact hza.trans (hr.1.trans (hr.2.1.symm.trans hwb.symm))

#print axioms admissible_of_realization
#print axioms update_own
#print axioms same_code_common_outside
#print axioms same_code_observed
#print axioms box_compatible_iff_admissible
#print axioms mem_outsideFullTypes
#print axioms mem_outsidePartialTypes
#print axioms mem_unmatchedPartialTypes
#print axioms outsideRep_spec
#print axioms unmatchedRep_spec
#print axioms axisClassCode_injective
#print axioms admissible_axis_capacity_necessary
#print axioms classPartial_axisKey
#print axioms axisKey_equal_outside
#print axioms admissible_of_axis_capacity
#print axioms box_compatible_iff_axis_capacity
#print axioms card_axisClass
#print axioms forced_outside_collision
#print axioms admissible_of_tagging
#print axioms slack_axis_point_safe
#print axioms unmatched_axis_point_safe
#print axioms matched_axis_point_safe
#print axioms axis_point_safe_iff
#print axioms observed_ne_inside
#print axioms observed_collision_label
#print axioms box_label_iff_safe_colors
#print axioms box_label_iff_forced_axes
#print axioms box_no_forced_all_labels
#print axioms box_matching_corner
#print axioms box_two_forced_corner
#print axioms box_two_forced_unique

end D5.S3.Observer.Separation.FixedBlockBoxCompletion
