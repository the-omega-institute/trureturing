/- GID: D5/S3/Geometry/AngularReadouts/FixedSlotCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedSlotCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single pass over one Boolean orientation per frame builds a prefix array whose two endpoint reads per well-formed window verify exactly the feasible fixed-slot tapes. -/
import D5.S3.Geometry.AngularReadouts.FixedSlotThreeColor

namespace D5.S3.Geometry.AngularReadouts.FixedSlotCertificate
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility FreeSlotPrefixSum
set_option autoImplicit false

private def advance (s : Name) (x : Fin 9) (b : Bool) : Fin 9 :=
  if b then x+delta s else x-delta s

private def table (s : Name) (bs : List Bool) : Array (Fin 9) := (bs.scanl (advance s) 1).toArray

def verify (s : Name) (n : ℕ) (ws : List Window) (bs : List Bool) : Bool :=
  if bs.length=n then
    let a := table s bs
    ws.all (fun w => decide (w.first ≤ w.last ∧ w.last ≤ n ∧
      1 + a.getD w.last 0 - a.getD w.first 0 = IntervalRayColoring.obs w.color))
  else false

variable {n : ℕ}
private def walk (s : Name) (b : Fin n → Bool) (i : Fin (n+1)) : Fin 9 :=
  ((List.ofFn b).take i.val).foldl (advance s) 1

private theorem at_index (s : Name) (b : Fin n → Bool) (i : Fin (n+1)) :
    (table s (List.ofFn b)).getD i.val 0 = walk s b i := by
  have hi : i.val < (table s (List.ofFn b)).size := by simpa [table] using i.isLt
  rw [← Array.getElem_eq_getD (h:=hi)]
  simp [table,walk]

private theorem next (s : Name) (b : Fin n → Bool) (i : Fin n) :
    walk s b i.succ = advance s (walk s b i.castSucc) (b i) := by
  have hi : i.val < (List.ofFn b).length := by simp
  change ((List.ofFn b).take (i.val+1)).foldl (advance s) 1=_
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append]
  simp [walk]

private theorem reads (s : Name) (b : Fin n → Bool) (ws : List Window) :
    verify s n ws (List.ofFn b) = true ↔
    (∀ w ∈ ws, Fits n w) ∧ ∀ w ∈ ws, endpoint (walk s b) w := by
  simp only [verify,List.length_ofFn,ite_true,List.all_eq_true,decide_eq_true_eq]
  have read (w : Window) (h : Fits n w) :
      (1+(table s (List.ofFn b)).getD w.last 0-(table s (List.ofFn b)).getD w.first 0 =
        IntervalRayColoring.obs w.color) ↔ endpoint (walk s b) w := by
    have raw (k : ℕ) (hk : k ≤ n) :
        (table s (List.ofFn b)).getD k 0 = walk s b (cut n k) := by
      simpa [cut,Nat.min_eq_left hk] using at_index s b (cut n k)
    simp only [endpoint,Nat.max_eq_left h.1,raw w.last h.2,raw w.first (h.1.trans h.2)]
  constructor
  · intro h
    have fit : ∀ w ∈ ws, Fits n w := fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩
    exact ⟨fit,fun w hw => (read w (fit w hw)).mp (h w hw).2.2⟩
  · rintro ⟨fit,ok⟩ w hw
    exact ⟨(fit w hw).1,(fit w hw).2,(read w (fit w hw)).mpr (ok w hw)⟩

private theorem steps (s : Name) (b : Fin n → Bool) (i : Fin n) :
    step (some s) (walk s b i.succ - walk s b i.castSucc) := by
  rw [next]
  cases b i <;> simp [step,advance]

/-- All windows must fit the declared frame count. A certificate has exactly one bit per frame. -/
theorem correct (s : Name) (n : ℕ) (ws : List Window) :
    (∃ bs : List Bool, verify s n ws bs = true) ↔
    (∀ w ∈ ws, Fits n w) ∧ feasible (n:=n) (fun _ => some s) ws := by
  constructor
  · rintro ⟨bs,ok⟩
    have len : bs.length=n := by
      by_contra h; simp [verify,h] at ok
    subst n
    have ⟨fit,hw⟩ := (reads s bs.get ws).mp (by simpa using ok)
    exact ⟨fit,(paths ..).mpr ⟨walk s bs.get,rfl,hw,steps s bs.get⟩⟩
  · rintro ⟨fit,ok⟩
    obtain ⟨p,start,hw,sign⟩ := (paths ..).mp ok
    let b (i : Fin n) := decide (p i.succ-p i.castSucc = delta s)
    have follows (i : Fin n) : advance s (p i.castSucc) (b i) = p i.succ := by
      by_cases pos : p i.succ-p i.castSucc = delta s
      · simp only [advance,b,decide_eq_true pos,ite_true]
        rw [← pos]; abel
      · have neg := (show _ ∨ _ from sign i).resolve_left pos
        simp only [advance,b,decide_eq_false pos,Bool.false_eq_true,ite_false]
        rw [sub_eq_iff_eq_add] at neg
        rw [neg]
        abel
    have eq : walk s b=p := by
      funext i
      induction i using Fin.induction with
      | zero => exact start.symm
      | succ i ih => rw [next,ih,follows]
    exact ⟨List.ofFn b,(reads ..).mpr ⟨fit,eq ▸ hw⟩⟩

theorem three_color {V : Type*} [DecidableEq V] (s : Name) (hs : delta s ≠ 0) (es : List (V × V)) :
    (∃ bs, verify s (FixedSlotThreeColor.tape s es).1 (FixedSlotThreeColor.tape s es).2 bs = true) ↔
      FixedSlotThreeColor.Colorable 3 es := by
  rw [correct,FixedSlotThreeColor.reduction s hs]
  exact and_iff_right (fun w hw => ((FixedSlotThreeColor.resources s es).2.2 w hw).1)

end D5.S3.Geometry.AngularReadouts.FixedSlotCertificate
