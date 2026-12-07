/- GID: D5/S3/Geometry/AngularReadouts/SingleSlotPositive
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleSlotPositive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With one marked slot per frame, every feasible window instance retains at least six to the n unmarked histories and their unit contribution at every nonnegative specialization. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPolynomial

namespace D5.S3.Geometry.AngularReadouts.SingleSlotPositive
open IntervalTape IntervalSlotReader SlotCompletion SlotWeightFilter FreeSlotPolynomial UnrestrictedSlotWindows
set_option autoImplicit false

/-- The six-way choices are injective even after forgetting the hidden orientations. -/
theorem unmarked_histories {n : ℕ} (a : Fin n → Gate) (ws : List Window)
    (ok : tests (List.ofFn a) ws) (marked : Fin n → Slot) :
    ∃ f : (Fin n → Fin 6) → (Fin n → Slot), Function.Injective f ∧
      ∀ t, List.ofFn (f t) ∈ histories n ws ∧ ∀ i, f t i≠marked i := by
  classical
  choose rep prop inj using fun i => six_representatives (modNine (a i)) (marked i)
  let view (t : Fin n → Fin 6) := fun i => slot (rep i (t i))
  refine ⟨view,fun _ _ eq => funext (fun i => inj i (congrFun eq i)),fun t => ⟨?_,fun i => (prop i (t i)).2⟩⟩
  let word := List.ofFn (fun i => rep i (t i))
  have same : (List.ofFn a).map modNine=word.map modNine := by
    simp only [word,List.map_ofFn,Function.comp_def,(prop _ _).1]
  apply Finset.mem_image.mpr
  refine ⟨word,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    (same_tests same ws).mp ok⟩,?_⟩
  simp [word,view,List.map_ofFn,Function.comp_def]

private theorem term_get (fs : List (Slot → ℚ)) (s : Fin fs.length → Slot) :
    term fs (List.ofFn s)=∏ i, fs.get i (s i) := by
  induction fs with
  | nil => simp [term]
  | cons f fs ih =>
    rw [List.ofFn_succ,term,ih]
    exact (Fin.prod_univ_succ (fun i : Fin (fs.length+1) => (f::fs).get i (s i))).symm

/-- At the target origin of a nonnegative projection the marked entries can still
    be arbitrary nonnegative constants. The remaining slots must have weight one. -/
theorem evaluation_lower_bound (fs : List (Slot → ℚ)) (ws : List Window)
    (a : Fin fs.length → Gate) (ok : tests (List.ofFn a) ws) (marked : Fin fs.length → Slot)
    (nonneg : ∀ i s, 0≤fs.get i s) (unit : ∀ i s, s≠marked i → fs.get i s=1) :
    (6:ℚ)^fs.length ≤ MvPolynomial.aeval (substitute fs) (unrestricted fs.length ws) := by
  classical
  obtain ⟨f,inj,hf⟩ := unmarked_histories a ws ok marked
  let view (t : Fin fs.length → Fin 6) := List.ofFn (f t)
  have injective : Function.Injective view := List.ofFn_injective.comp inj
  let keep := Finset.univ.image view
  have subset : keep ⊆ histories fs.length ws := by
    intro ss hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    exact (hf t).1
  have weight (t : Fin fs.length → Fin 6) : term fs (view t)=1 := by
    simp only [view,term_get,unit _ _ ((hf t).2 _),Finset.prod_const_one]
  have lower : ∑ ss ∈ keep, term fs ss=(6:ℚ)^fs.length := by
    unfold keep
    rw [Finset.sum_image (fun _ _ _ _ h => injective h)]
    simp [weight]
  rw [evaluate,← lower]
  apply Finset.sum_le_sum_of_subset_of_nonneg subset
  intro ss hs _
  have len := ((mem_histories _ _ _).mp hs).1
  let s (i : Fin fs.length) := ss.get (i.cast len.symm)
  have repr : List.ofFn s=ss := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using len.symm
    · intros; simp [s]
  rw [← repr,term_get]
  exact Finset.prod_nonneg (fun i _ => nonneg i _)

/-- A permanent of positive order vanishes at zero and takes value one at the
    identity. Fixed windows and nonnegative origin weights with one marked slot
    at each frame cannot realize both evaluations. -/
theorem no_permanent {k : ℕ} [Nonempty (Fin k)] (ws : List Window)
    (rows : Matrix (Fin k) (Fin k) ℚ → List (Slot → ℚ))
    (size : (rows 0).length=(rows 1).length) (marked : Fin (rows 0).length → Slot)
    (nonneg : ∀ i s, 0≤(rows 0).get i s)
    (unit : ∀ i s, s≠marked i → (rows 0).get i s=1) :
    ¬ ∀ A, MvPolynomial.aeval (substitute (rows A)) (unrestricted (rows A).length ws)=A.permanent := by
  classical
  intro agree
  have exists_history : (histories (rows 0).length ws).Nonempty := by
    by_contra h
    have empty := Finset.not_nonempty_iff_eq_empty.mp h
    have atId := agree 1
    rw [evaluate,← size,empty,Finset.sum_empty,Matrix.permanent_one] at atId
    exact zero_ne_one atId
  obtain ⟨ss,hs⟩ := exists_history
  obtain ⟨gs,hgs,_⟩ := Finset.mem_image.mp hs
  obtain ⟨members,ok⟩ := Finset.mem_filter.mp hgs
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp members
  have low := evaluation_lower_bound (rows 0) ws a ok marked nonneg unit
  rw [agree,Matrix.permanent_zero] at low
  exact (not_le.mpr (by positivity)) low

/-- One frame with observation four forces residue three. The seven resulting
    slots include the marked pair (2,5) once. -/
private def short : Window := ⟨0,1,1⟩
private def repr3 (i : Fin 7) : Gate := ⟨3+9*i.val,by omega⟩

private theorem short_histories : histories 1 [short] =
    Finset.univ.image (fun i : Fin 7 => [slot (repr3 i)]) := by
  classical
  have classify : ∀ g : Gate, accumulate 1 g=4 ↔ ∃ i, g=repr3 i := by decide
  ext ss
  simp only [histories,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨⟨f,rfl⟩,ok⟩,rfl⟩
    have singleton : List.ofFn f=[f 0] := by rw [List.ofFn_succ]; simp
    have accept := ok short (by simp)
    rw [singleton] at accept
    change accumulate 1 (f 0)=4 at accept
    obtain ⟨i,hi⟩ := (classify _).mp accept
    exact ⟨i,by simp [hi]⟩
  · rintro ⟨i,rfl⟩
    refine ⟨[repr3 i],⟨⟨fun _ => repr3 i,by simp⟩,?_⟩,rfl⟩
    intro w hw
    obtain rfl : w=short := by simpa using hw
    exact (classify _).mpr ⟨i,rfl⟩

/-- This attains the lower bound at zero and gives exact cancellation at minus six. -/
theorem signed_example (z : ℚ) :
    let fs : List (Slot → ℚ) := [fun s => if s=(2,5) then z else 1]
    MvPolynomial.aeval (substitute fs) (unrestricted fs.length [short])=6+z := by
  dsimp only
  rw [evaluate]
  simp only [List.length_cons,List.length_nil]
  rw [short_histories]
  have inj : Function.Injective (fun i : Fin 7 => [slot (repr3 i)]) := by decide
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,term]
  change 1*(1:ℚ)+(1*1+(z*1+(1*1+(1*1+(1*1+(1*1+0))))))=6+z
  ring

end D5.S3.Geometry.AngularReadouts.SingleSlotPositive
