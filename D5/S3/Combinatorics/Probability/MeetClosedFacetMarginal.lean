/- GID: D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/MeetClosedFacetMarginal
   mirror-E: none(waiver:finite-signed-marginal-poset-zeta)
   anchors: []
   utility: none
   digest: Meet-closed sparse product supports reduce actual facet marginals to exact finite-poset zeta keys over arbitrary additive groups. -/

import D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.MeetClosedFacetMarginal

open Function Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal

section Zeta
variable {P R : Type*} [Fintype P] [PartialOrder P] [AddCommGroup R]

/-- Upper zeta transform on a finite poset, valued in an additive group. -/
noncomputable def zeta (w : P → R) (x : P) : R := by
  classical
  exact ∑ y : P, if x ≤ y then w y else 0

/-- Strict upper-triangular recursion, no division or scalar characteristic. -/
noncomputable def unzeta (f : P → R) : P → R := by
  classical
  letI : WellFoundedGT P := Finite.to_wellFoundedGT
  exact wellFounded_gt.fix
    (fun x rec => f x - ∑ y : P, if h : x < y then rec y h else 0)

theorem unzeta_spec (f : P → R) (x : P) :
    unzeta f x = f x - (by
      classical
      exact ∑ y : P, if x < y then unzeta f y else 0) := by
  classical
  unfold unzeta
  rw [WellFounded.fix_eq]
  apply congrArg (fun z : R => f x-z)
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x<y <;> simp [h]

theorem zeta_split (w : P → R) (x : P) :
    zeta w x = w x + (by
      classical
      exact ∑ y : P, if x < y then w y else 0) := by
  classical
  unfold zeta
  have h : ∀ y : P, (if x≤y then w y else 0) =
      (if x=y then w y else 0) + (if x<y then w y else 0) := by
    intro y
    by_cases he : x = y
    · subst y
      simp
    · by_cases hle : x≤y
      · have hlt : x<y := lt_of_le_of_ne hle he
        simp [he,hle,hlt]
      · have hn : ¬x<y := fun h => hle h.le
        simp [he,hle,hn]
  simp_rw [h,Finset.sum_add_distrib]
  simp

theorem zeta_unzeta (f : P → R) : zeta (unzeta f) = f := by
  funext x
  rw [zeta_split,unzeta_spec]
  abel

theorem zeta_injective : Injective (zeta : (P → R) → P → R) := by
  classical
  let _ : WellFoundedGT P := Finite.to_wellFoundedGT
  intro f g h
  funext x
  refine (wellFounded_gt : WellFounded (fun a b : P => b < a)).induction (C := fun z => f z = g z) x ?_
  intro x ih
  have hs : (∑ y : P, if x<y then f y else 0) =
      ∑ y : P, if x<y then g y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : x<y
    · simp [he,ih y he]
    · simp [he]
  have hh := congrFun h x
  rw [zeta_split,zeta_split,hs] at hh
  exact add_right_cancel hh

theorem unzeta_zeta (w : P → R) : unzeta (zeta w) = w := by
  apply zeta_injective
  exact zeta_unzeta _

/-- Exact additive equivalence of all signed/group-valued tables and zeta moments. -/
noncomputable def zetaEquiv : (P → R) ≃+ (P → R) where
  toFun := zeta
  invFun := unzeta
  left_inv := unzeta_zeta
  right_inv := zeta_unzeta
  map_add' f g := by
    classical
    funext x
    change (∑ y : P, if x≤y then f y + g y else 0) =
      (∑ y : P, if x≤y then f y else 0) + ∑ y : P, if x≤y then g y else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x≤y <;> simp [h]

end Zeta

section Closure
variable {P : Type*} [SemilatticeInf P]

/-- Closure of the support under finite binary meets. -/
def MeetClosed (S : Finset P) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S

/-- A nonempty finite meet-closed set has a least element. -/
theorem least_of_nonempty_meetClosed (T : Finset P) (hn : T.Nonempty)
    (hc : MeetClosed T) : ∃ b ∈ T, ∀ x ∈ T, b ≤ x := by
  classical
  have aux (A : Finset P) : ∀ hA : A.Nonempty, A ⊆ T → A.inf' hA id ∈ T := by
    induction A using Finset.induction_on with
    | empty =>
      intro hA
      exact (Finset.not_nonempty_empty hA).elim
    | @insert a A ha ih =>
      intro hA hsub
      have hat : a ∈ T := hsub (Finset.mem_insert_self a A)
      by_cases he : A.Nonempty
      · rw [Finset.inf'_insert he]
        exact hc a hat _ (ih he (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
      · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        subst A
        simpa using hat
  refine ⟨T.inf' hn id, aux T hn subset_rfl, ?_⟩
  intro x hx
  exact Finset.inf'_le id hx

/-- An upward threshold with meet-closed feasible set has exactly one
least support key; the full threshold is its principal upper set in support. -/
theorem exists_principal_threshold (S : Finset P) (A : P → Prop)
    (hc : MeetClosed S)
    (ha : ∀ x y, A x → A y → A (x⊓y))
    (hu : ∀ x y, x≤y → A x → A y)
    (hn : ∃ x ∈ S, A x) :
    ∃ b : S, A b.val ∧ ∀ x : S, A x.val ↔ b ≤ x := by
  classical
  let T := S.filter A
  have hT : T.Nonempty := by
    obtain ⟨x,hx,hax⟩ := hn
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hax⟩⟩
  have hcT : MeetClosed T := by
    intro x hx y hy
    obtain ⟨hx',hax⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',hay⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hc x hx' y hy',ha x y hax hay⟩
  obtain ⟨b,hb,hmin⟩ := least_of_nonempty_meetClosed T hT hcT
  have hb' := Finset.mem_filter.mp hb
  refine ⟨⟨b,hb'.1⟩,hb'.2,?_⟩
  intro x
  exact ⟨fun h => hmin x.val (Finset.mem_filter.mpr ⟨x.property,h⟩),
    fun h => hu b x.val h hb'.2⟩

end Closure

section Observations
variable {P R J : Type*} [Fintype P] [PartialOrder P] [AddCommGroup R]

/-- Optional key: an empty threshold is zero, a nonempty threshold reads
the upper zeta moment at its least support element. -/
noncomputable def keyRead (key : J → Option P) (w : P → R) (j : J) : R :=
  match key j with
  | none => 0
  | some b => zeta w b

/-- Complete additive-group compatibility for an arbitrary key-indexed
observation family: empty keys force zero, equal nonempty keys agree. -/
theorem keyRead_exists_iff (key : J → Option P) (g : J → R) :
    (∃ w : P → R, ∀ j, keyRead key w j = g j) ↔
    (∀ j, key j = none → g j = 0) ∧
    (∀ j l, key j = key l → g j = g l) := by
  classical
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨?_,?_⟩
    · intro j h
      rw [← hw j]
      simp [keyRead,h]
    · intro j l h
      rw [← hw j,← hw l]
      simp [keyRead,h]
  · rintro ⟨hz,he⟩
    let f (b : P) : R := if h : ∃ j, key j = some b then g (Classical.choose h) else 0
    refine ⟨unzeta f,?_⟩
    intro j
    cases hj : key j with
    | none => simpa [keyRead,hj] using (hz j hj).symm
    | some b =>
      have h : ∃ k, key k = some b := ⟨j,hj⟩
      simp only [keyRead,hj,zeta_unzeta]
      simp only [f,dite_eq_left h]
      exact he _ j ((Classical.choose_spec h).trans hj.symm)

/-- Key-read equality is exactly equality of visible zeta coordinates. -/
theorem keyRead_eq_iff_visible (key : J → Option P) (w v : P → R) :
    (∀ j, keyRead key w j = keyRead key v j) ↔
    ∀ b, (∃ j,key j=some b) → zeta w b = zeta v b := by
  constructor
  · intro h b ⟨j,hj⟩
    simpa [keyRead,hj] using h j
  · intro h j
    cases hj : key j with
    | none => simp [keyRead,hj]
    | some b => simpa [keyRead,hj] using h b ⟨j,hj⟩

end Observations


section Product
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable [∀ i, SemilatticeInf (A i)]
variable {R : Type*} [AddCommGroup R]

/-- A coordinate-face upper threshold, independent of all other axes. -/
def UpperOn (F : Finset I) (a x : Cube A) : Prop := ∀ i ∈ F, a i ≤ x i

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem product_threshold_principal (S : Finset (Cube A)) (hc : MeetClosed S)
    (F : Finset I) (a : Cube A) (hn : ∃ x ∈ S, UpperOn F a x) :
    ∃ b : S, UpperOn F a b.val ∧ ∀ x : S, UpperOn F a x.val ↔ b ≤ x := by
  apply exists_principal_threshold S (UpperOn F a) hc _ _ hn
  · intro x y hx hy i hi
    exact le_inf (hx i hi) (hy i hi)
  · intro x y hxy hx i hi
    exact (hx i hi).trans (hxy i)

/-- Least feasible support key, or none for an impossible threshold. -/
noncomputable def thresholdKey (S : Finset (Cube A)) (hc : MeetClosed S)
    (F : Finset I) (a : Cube A) : Option S := by
  classical
  exact if h : ∃ x ∈ S, UpperOn F a x then
    some (Classical.choose (product_threshold_principal S hc F a h))
    else none

noncomputable def thresholdMoment (S : Finset (Cube A)) (F : Finset I)
    (a : Cube A) (w : S → R) : R := by
  classical
  exact ∑ x : S, if UpperOn F a x.val then w x else 0

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem threshold_eq_keyRead (S : Finset (Cube A)) (hc : MeetClosed S)
    (F : Finset I) (a : Cube A) (w : S → R) :
    thresholdMoment S F a w =
      keyRead (fun _ : Unit => thresholdKey S hc F a) w () := by
  classical
  by_cases h : ∃ x ∈ S, UpperOn F a x
  · simp only [thresholdMoment,keyRead,thresholdKey,dite_eq_left h]
    let b := Classical.choose (product_threshold_principal S hc F a h)
    have hb := (Classical.choose_spec (product_threshold_principal S hc F a h)).2
    change (∑ x : S, if UpperOn F a x.val then w x else 0) = zeta w b
    unfold zeta
    apply Finset.sum_congr rfl
    intro x _
    rw [hb x]
  · simp only [thresholdMoment,keyRead,thresholdKey,dite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    have hn : ¬ UpperOn F a x.val := fun hx => h ⟨x.val,x.property,hx⟩
    simp [hn]

/-- Embed a table on sparse support into the literal full-product carrier. -/
noncomputable def extendByZero (S : Finset (Cube A)) (w : S → R) (x : Cube A) : R := by
  classical
  exact if h : x ∈ S then w ⟨x,h⟩ else 0

theorem threshold_full_sum (S : Finset (Cube A)) (F : Finset I)
    (a : Cube A) (w : S → R) :
    (∑ x : Cube A, if UpperOn F a x then extendByZero S w x else 0) =
      thresholdMoment S F a w := by
  classical
  let g (x : Cube A) := if UpperOn F a x then extendByZero S w x else 0
  change (∑ x : Cube A,g x) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [g,extendByZero,hx])]
  rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
  unfold thresholdMoment
  apply Finset.sum_congr rfl
  intro x _
  simp [g,extendByZero,x.property]

/-- The actual anchored marginal, read by the full-poset zeta transform,
is the support threshold moment whenever outside anchor thresholds fit. -/
theorem actual_face_zeta (o : Cube A) (S : Finset (Cube A))
    (F : Finset I) (a : Cube A) (w : S → R) :
    zeta (faceMarginal o F (extendByZero S w)) a =
      (if (∀ i, i ∉ F → a i ≤ o i) then thresholdMoment S F a w else 0) := by
  classical
  let t := extendByZero S w
  have hfirst : zeta (faceMarginal o F (extendByZero S w)) a =
      ∑ y : Cube A, if a≤y then ∑ x : Cube A,
        if faceRead o F x=y then t x else 0 else 0 := by
    unfold zeta faceMarginal
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : a≤y <;> simp [h,t]
  rw [hfirst]
  have hswap : (∑ y : Cube A, if a≤y then ∑ x : Cube A,
      if faceRead o F x=y then t x else 0 else 0) =
      ∑ x : Cube A, if a≤faceRead o F x then t x else 0 := by
    have hh : (∑ y : Cube A, if a≤y then ∑ x : Cube A,
        if faceRead o F x=y then t x else 0 else 0) =
        ∑ y : Cube A, ∑ x : Cube A,
          if a≤y then if faceRead o F x=y then t x else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : a≤y <;> simp [h]
    rw [hh,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have he : ∀ y : Cube A, (if a≤y then if faceRead o F x=y then t x else 0 else 0) =
        if faceRead o F x=y then (if a≤faceRead o F x then t x else 0) else 0 := by
      intro y
      by_cases h : faceRead o F x=y
      · subst y
        simp
      · simp [h]
    calc
      _ = ∑ y : Cube A, if faceRead o F x=y then (if a≤faceRead o F x then t x else 0) else 0 :=
        Finset.sum_congr rfl (fun y _ => he y)
      _ = _ := by simp
  rw [hswap]
  have horder (x : Cube A) : a≤faceRead o F x ↔
      UpperOn F a x ∧ ∀ i, i∉F → a i≤o i := by
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [faceRead,hi] using h i,
        fun i hi => by simpa [faceRead,hi] using h i⟩
    · rintro ⟨h1,h2⟩ i
      by_cases hi : i∈F
      · simpa [faceRead,hi] using h1 i hi
      · simpa [faceRead,hi] using h2 i hi
  by_cases ho : ∀ i, i∉F → a i≤o i
  · rw [ite_eq_left ho]
    calc
      _ = ∑ x : Cube A, if UpperOn F a x then extendByZero S w x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hu : UpperOn F a x
        · have hh := (horder x).mpr ⟨hu,ho⟩
          simp [hu,hh,t]
        · have hh : ¬a≤faceRead o F x := fun h => hu ((horder x).mp h).1
          simp [hu,hh]
      _ = _ := threshold_full_sum S F a w
  · rw [ite_eq_right ho]
    apply Finset.sum_eq_zero
    intro x _
    have hh : ¬a≤faceRead o F x := fun h => ho ((horder x).mp h).2
    simp [hh]

/-- Literal actual anchored face marginals agree iff their sparse-support
threshold moments agree. This uses a finite-poset zeta equivalence, not
an assumption of full product support. -/
theorem actual_face_eq_iff_threshold (o : Cube A) (S : Finset (Cube A))
    (F : Finset I) (w v : S → R) :
    faceMarginal o F (extendByZero S w) = faceMarginal o F (extendByZero S v) ↔
    ∀ a : Cube A, thresholdMoment S F a w = thresholdMoment S F a v := by
  classical
  constructor
  · intro h a
    let a' := faceRead o F a
    have ho : ∀ i, i∉F → a' i≤o i := by
      intro i hi
      simp [a',faceRead,hi]
    have hk := congrFun (congrArg zeta h) a'
    rw [actual_face_zeta,actual_face_zeta,ite_eq_left ho,ite_eq_left ho] at hk
    have he (x : Cube A) : UpperOn F a' x ↔ UpperOn F a x := by
      constructor <;> intro H i hi <;> simpa [a',faceRead,hi] using H i hi
    simpa [thresholdMoment,he] using hk
  · intro h
    apply zeta_injective
    funext a
    rw [actual_face_zeta,actual_face_zeta,h a]


/-- Actual separate face marginal observations on a meet-closed support
identify precisely its visible principal-threshold zeta coordinates. -/
theorem actual_menu_eq_iff_visible_key (o : Cube A) (S : Finset (Cube A))
    (hc : MeetClosed S) (menu : Finset (Finset I)) (w v : S → R) :
    (∀ F ∈ menu, faceMarginal o F (extendByZero S w) =
      faceMarginal o F (extendByZero S v)) ↔
    ∀ b : S, (∃ F ∈ menu, ∃ a : Cube A, thresholdKey S hc F a = some b) →
      zeta w b = zeta v b := by
  constructor
  · intro h b
    rintro ⟨F,hF,a,ha⟩
    have hh := (actual_face_eq_iff_threshold o S F w v).mp (h F hF) a
    rw [threshold_eq_keyRead S hc F a w,threshold_eq_keyRead S hc F a v] at hh
    simpa [keyRead,ha] using hh
  · intro h F hF
    apply (actual_face_eq_iff_threshold o S F w v).mpr
    intro a
    rw [threshold_eq_keyRead S hc F a w,threshold_eq_keyRead S hc F a v]
    cases he : thresholdKey S hc F a with
    | none => simp [keyRead]
    | some b => simpa [keyRead,he] using h b ⟨F,hF,a,he⟩

/- Complete compatibility of any supplied finite family of sparse support
threshold observations: impossible keys are zero and equal keys agree. -/
omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem threshold_menu_exists_iff (S : Finset (Cube A)) (hc : MeetClosed S)
    (menu : Finset (Finset I)) (g : (↥menu × Cube A) → R) :
    (∃ w : S → R, ∀ j : ↥menu × Cube A,
      thresholdMoment S j.1.val j.2 w = g j) ↔
    (∀ j : ↥menu × Cube A, thresholdKey S hc j.1.val j.2 = none → g j = 0) ∧
    (∀ j l : ↥menu × Cube A,
      thresholdKey S hc j.1.val j.2 = thresholdKey S hc l.1.val l.2 → g j = g l) := by
  classical
  let key (j : ↥menu × Cube A) := thresholdKey S hc j.1.val j.2
  have he (j : ↥menu × Cube A) (w : S → R) :
      thresholdMoment S j.1.val j.2 w = keyRead key w j := by
    rw [threshold_eq_keyRead S hc j.1.val j.2 w]
    rfl
  simp_rw [he]
  exact keyRead_exists_iff key g

open D5.S3.Combinatorics.Probability.ControlledMeetObservation

/-- The actual positive-horizon real controlled face observer on a sparse
meet-closed support identifies exactly visible zeta coordinates. -/
theorem actual_observation_menu_eq_iff_visible_key (o : Cube A) (S : Finset (Cube A))
    (hc : MeetClosed S) (menu : Finset (Finset I)) (w v : S → ℝ)
    (hw : ∀ x : S, 0≤w x) (hv : ∀ x : S, 0≤v x)
    (k : ℕ) (hk : 0<k) :
    (∀ F ∈ menu, observation (fun x => ({faceRead o F x} : Finset (Cube A)))
        (extendByZero S w) k =
      observation (fun x => ({faceRead o F x} : Finset (Cube A)))
        (extendByZero S v) k) ↔
    ∀ b : S, (∃ F ∈ menu, ∃ a : Cube A, thresholdKey S hc F a = some b) →
      zeta w b = zeta v b := by
  classical
  have hw' : ∀ x : Cube A, 0≤extendByZero S w x := by
    intro x
    by_cases h : x∈S
    · simpa [extendByZero,h] using hw ⟨x,h⟩
    · simp [extendByZero,h]
  have hv' : ∀ x : Cube A, 0≤extendByZero S v x := by
    intro x
    by_cases h : x∈S
    · simpa [extendByZero,h] using hv ⟨x,h⟩
    · simp [extendByZero,h]
  rw [← actual_menu_eq_iff_visible_key o S hc menu w v]
  constructor
  · intro h F hF
    exact (actual_face_observation_eq_iff_marginal o F _ _ hw' hv' k hk).mp (h F hF)
  · intro h F hF
    exact (actual_face_observation_eq_iff_marginal o F _ _ hw' hv' k hk).mpr (h F hF)

end Product

#print axioms unzeta_spec
#print axioms zeta_split
#print axioms zeta_unzeta
#print axioms zeta_injective
#print axioms unzeta_zeta
#print axioms least_of_nonempty_meetClosed
#print axioms exists_principal_threshold
#print axioms keyRead_exists_iff
#print axioms keyRead_eq_iff_visible
#print axioms product_threshold_principal
#print axioms threshold_eq_keyRead
#print axioms threshold_full_sum
#print axioms actual_face_zeta
#print axioms actual_face_eq_iff_threshold
#print axioms actual_menu_eq_iff_visible_key
#print axioms threshold_menu_exists_iff
#print axioms actual_observation_menu_eq_iff_visible_key

end D5.S3.Combinatorics.Probability.MeetClosedFacetMarginal
