/- GID: D5/S3/Geometry/AngularReadouts/BicliqueIncidenceWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueIncidenceWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A right vertex per conflict uses a signed pair of weights to exclude simultaneous selections on two incident left vertices, while all the native feasibility instances have a fixed witness. -/
import D5.S3.Geometry.AngularReadouts.BicliqueGapProfiles

namespace D5.S3.Geometry.AngularReadouts.BicliqueIncidenceWeights
open GapStarEdges BicliqueSupportWindows StarQuotientWeights MixedStarGaps
open UnitBicliqueWindows EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
abbrev Z := Fin 9
variable {m n : ℕ} {R : Type} [CommRing R]

def incidence (hit : Bool) : Names := (if hit then some threeSlot else none,some StarCutWords.zero)
def labels (es : Fin n → Fin m × Fin m) : Labels m n := fun i j =>
  incidence (decide (i=(es j).1 ∨ i=(es j).2))

theorem feasible_all (es : Fin n → Fin m × Fin m) :
    feasible (n:=3*((GapStarEdges.spokes (edges m n)).map ends).length)
      (fun i => GapStarEdges.mask (edges m n) (nameAt (labels es)) i.val)
      (compile threeSlot ((GapStarEdges.spokes (edges m n)).map ends)) := by
  rw [MixedStarGaps.native]
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 6),(valid _ _).mpr ?_⟩
  have fixed : ∀ hit : Bool, permits (incidence hit) 0 6 := by decide
  exact fun _ _ => fixed _

def leftState (a : Bool) : Z := if a then 3 else 0

def leftWeight (w : R) (x : Z) : R := if x=0 then 1 else if x=3 then w else 0
def rightWeight (y : Z) : R := if y=6 then 1 else if y=0 then -1 else 0

private theorem expand {I : Type} [Fintype I] [DecidableEq I] (w : I → R) (f : (I → Z) → R) :
    (∑ p : I → Z, (∏ i, leftWeight (w i) (p i)) * f p) =
    ∑ a : I → Bool, (∏ i, if a i then w i else 1) * f (leftState ∘ a) := by
  classical
  have per (r : R) (x : Z) : leftWeight r x =
      ∑ b : Bool, if x=leftState b then (if b then r else 1) else 0 := by
    rw [Fintype.sum_bool]
    by_cases h : x=0
    · simp [leftWeight,leftState,h]
    · simp [leftWeight,leftState,h]
  simp only [per,Fintype.prod_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have cond (p : I → Z) : (∀ i, p i=leftState (a i)) ↔ p=leftState ∘ a := funext_iff.symm
  simp only [cond,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem column (es : Fin n → Fin m × Fin m) (a : Fin m → Bool) (j : Fin n) :
    (∑ y : Z, if ∀ i, permits (labels es i j) (leftState (a i)) y then (rightWeight y : R) else 0) =
      if a (es j).1 && a (es j).2 then 0 else 1 := by
  have both (y : Z) : (∀ i, permits (labels es i j) (leftState (a i)) y) ↔
      permits (incidence true) (leftState (a (es j).1)) y ∧ permits (incidence true) (leftState (a (es j).2)) y := by
    constructor
    · intro h
      exact ⟨by simpa [labels] using h (es j).1,by simpa [labels] using h (es j).2⟩
    · intro h i
      by_cases e : i=(es j).1 ∨ i=(es j).2
      · rcases e with rfl|rfl <;> simp [labels,h]
      · have free : ∀ x z : Z, permits (incidence false) x z := by decide
        simpa [labels,e] using free (leftState (a i)) y
  simp only [both]
  generalize a (es j).1 = b
  generalize a (es j).2 = c
  have z (b c : Bool) : (∑ y : Z, if permits (incidence true) (leftState b) y ∧
      permits (incidence true) (leftState c) y then (rightWeight y : ℤ) else 0) =
      if b && c then 0 else 1 := by cases b <;> cases c <;> decide
  have h := congrArg (Int.castRingHom R) (z b c)
  simpa only [rightWeight,map_sum,apply_ite (Int.castRingHom R),map_one,map_zero,map_neg] using h

open scoped Classical in
private theorem by_columns (g : Labels m n) (w : Fin m → Z → R) (v : Fin n → Z → R) :
    (∑ c : Original (windows g), (∏ i, w i (c.val (.inl i))) * ∏ j, v j (c.val (.inr j))) =
    ∑ p : Fin m → Z, (∏ i, w i (p i)) * ∏ j, ∑ y : Z, if ∀ i, permits (g i j) (p i) y then v j y else 0 := by
  let e := BicliqueGapProfiles.encode g
  have fact : ∀ i x j y, e.ok (e.tag i x) j y=true ↔ permits (g i j) x y := BicliqueGapProfiles.encode_factors g
  rw [← BicliqueSupportWindows.native g e.tag e.ok fact,BicliqueSupportSum.weighted]
  simp only [fact,Fintype.prod_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b _
  exact if_congr forall_comm rfl rfl

def Independent (es : Fin n → Fin m × Fin m) (a : Fin m → Bool) :=
  ∀ j, ¬(a (es j).1 = true ∧ a (es j).2 = true)

open scoped Classical in
theorem native (es : Fin n → Fin m × Fin m) (w : Fin m → R) :
    (∑ c : Original (windows (labels es)),
      (∏ i, leftWeight (w i) (c.val (.inl i))) * ∏ j, rightWeight (c.val (.inr j))) =
    ∑ a : {a : Fin m → Bool // Independent es a}, ∏ i, if a.val i then w i else 1 := by
  rw [by_columns (labels es) (fun i => leftWeight (w i)) (fun _ => rightWeight),
    expand w (fun p => ∏ j, ∑ y : Z, if ∀ i, permits (labels es i j) (p i) y then rightWeight y else 0)]
  simp only [Function.comp_apply,column]
  let W (a : Fin m → Bool) := ∏ i, if a i then w i else 1
  trans ∑ a, if Independent es a then W a else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : Independent es a
    · rw [ite_eq_left h]
      have one (j : Fin n) : (if a (es j).1 && a (es j).2 then (0:R) else 1)=1 := by simp [h j]
      simp only [one,Finset.prod_const_one,mul_one,W]
    · obtain ⟨j,bad⟩ := not_forall.mp h
      have both := Classical.not_not.mp bad
      rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [both.1,both.2]),mul_zero]
  · rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ => by simp) W

end D5.S3.Geometry.AngularReadouts.BicliqueIncidenceWeights
