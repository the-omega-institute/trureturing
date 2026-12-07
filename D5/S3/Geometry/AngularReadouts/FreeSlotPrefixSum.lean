/- GID: D5/S3/Geometry/AngularReadouts/FreeSlotPrefixSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FreeSlotPrefixSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Locally summing ordered gate weights between consecutive prefix residues gives exactly the unrestricted visible polynomial on guarded window lists. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotUnique

namespace D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum
open IntervalSlotReader IntervalTape SlotCompletion FreeSlotPolynomial SlotWeightFilter FreeSlotUnique
set_option autoImplicit false
variable {n : ℕ}
local instance (gs : List Gate) (ws : List Window) : Decidable (tests gs ws) :=
  inferInstanceAs (Decidable (∀ w ∈ ws, _ = _))

abbrev Path (n : ℕ) := Fin (n+1) → Fin 9
def trace (a : Fin n → Gate) : Path n := fun j => prefixValue (List.ofFn a) j
def cut (n k : ℕ) : Fin (n+1) := ⟨min k n,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

def endpoint (p : Path n) (w : Window) : Prop :=
  1+p (cut n (max w.last w.first))-p (cut n w.first)=IntervalRayColoring.obs w.color

instance (p : Path n) (w : Window) : Decidable (endpoint p w) := inferInstanceAs (Decidable (_=_))

private theorem next (a : Fin n → Gate) (i : Fin n) :
    trace a i.succ=accumulate (trace a i.castSucc) (a i) := by
  have hi : i.val<(List.ofFn a).length := by simp
  change ((List.ofFn a).take (i.val+1)).foldl accumulate 1=_
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append]
  simp [trace,prefixValue]

private theorem read_cut (a : Fin n → Gate) (j : ℕ) :
    trace a (cut n j)=prefixValue (List.ofFn a) j := by
  simp only [trace,cut,prefixValue]
  by_cases h : j≤n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by simp),
      List.take_of_length_le (by simp; omega)]

theorem checked (a : Fin n → Gate) (ws : List Window) :
    (∀ w ∈ ws, endpoint (trace a) w) ↔ tests (List.ofFn a) ws := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  simp only [endpoint,read_cut,slice]
  by_cases h : w.first≤w.last
  · rw [Nat.max_eq_left h,endpoint_difference _ _ _ h]
  · simp [Nat.max_eq_right (by omega : w.last≤w.first),Nat.sub_eq_zero_of_le (by omega : w.last≤w.first)]

variable {R : Type*} [CommSemiring R]

def stepWeight (v : Fin n → Gate → R) (p : Path n) (i : Fin n) :=
  ∑ g : Gate, if accumulate (p i.castSucc) g=p i.succ then v i g else 0

def score (v : Fin n → Gate → R) (ws : List Window) (p : Path n) : R :=
  (if p 0=1 ∧ ∀ w ∈ ws, endpoint p w then 1 else 0) * ∏ i, stepWeight v p i

private theorem fixed_path (a : Fin n → Gate) (p : Path n) :
    p 0=1 ∧ (∀ i : Fin n, accumulate (p i.castSucc) (a i)=p i.succ) ↔ p=trace a := by
  constructor
  · rintro ⟨h,k⟩
    funext j
    induction j using Fin.induction with
    | zero => exact h
    | succ i ih => rw [← k i,ih,next]
  · rintro rfl
    exact ⟨rfl,fun i => (next a i).symm⟩

theorem transfer (v : Fin n → Gate → R) (ws : List Window) :
    ∑ p : Path n, score v ws p =
      ∑ a : Fin n → Gate, (if tests (List.ofFn a) ws then ∏ i, v i (a i) else 0) := by
  classical
  unfold score stepWeight
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have isolate (p : Path n) :
      (if p 0=1 ∧ ∀ w ∈ ws, endpoint p w then (1:R) else 0) *
        (∏ i, if accumulate (p i.castSucc) (a i)=p i.succ then v i (a i) else 0) =
      if p=trace a then (if tests (List.ofFn a) ws then ∏ i, v i (a i) else 0) else 0 := by
    by_cases eq : p=trace a
    · subst p
      simp [next,show trace a 0=1 from rfl,checked,ite_mul]
    · rw [ite_eq_right eq]
      by_cases valid : p 0=1 ∧ ∀ w ∈ ws, endpoint p w
      · obtain ⟨i,hi⟩ : ∃ i : Fin n, accumulate (p i.castSucc) (a i) ≠ p i.succ := by
          by_contra! h; exact eq ((fixed_path a p).mp ⟨valid.1,h⟩)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]
      · simp [valid]
  simp_rw [isolate]
  simp

private theorem term_fn {m : ℕ} (v : Fin m → Slot → R) (s : Fin m → Slot) :
    term (List.ofFn v) (List.ofFn s)=∏ i, v i (s i) := by
  induction m with
  | zero => simp [term]
  | succ m ih => rw [List.ofFn_succ (f:=v),List.ofFn_succ (f:=s),term,ih,Fin.prod_univ_succ]

open MvPolynomial

theorem polynomial (m : ℕ) (ws : List Window) :
    unrestricted (3*m) (SlotVisibleFrame.compile m ws) =
    ∑ p : Path (3*m), score (fun i g => X (i,name (slot g))) (SlotVisibleFrame.compile m ws) p := by
  classical
  rw [transfer,unrestricted,sum_ordered]
  unfold orderedWords
  rw [Finset.sum_filter,Finset.sum_image (fun _ _ _ _ eq => List.ofFn_injective eq)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [List.map_ofFn,Function.comp_apply,term_fn]

end D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum
