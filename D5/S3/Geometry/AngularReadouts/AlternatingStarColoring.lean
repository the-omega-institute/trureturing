/- GID: D5/S3/Geometry/AngularReadouts/AlternatingStarColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AlternatingStarColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a single star with repeated spokes and alternating orientations, a periodic partial mask realizes arbitrary graph three-colorability through the connectors. -/
import D5.S3.Geometry.AngularReadouts.EdgeBlockPaths

namespace D5.S3.Geometry.AngularReadouts.AlternatingStarColoring
open EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V : Type}

def spokes (es : List (V × V)) : List (Option V × Option V) :=
  es.flatMap fun e => [(none,some e.1),(some e.2,none)]

def mask (j : ℕ) : Option Name :=
  if j%6=3 then some threeSlot else if j%6=4 then some ⟨(0,0),by decide⟩ else none

theorem frame_count (es : List (V × V)) : 3*(spokes es).length=6*es.length := by
  have len : (spokes es).length=2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [spokes] at ih ⊢; omega
  omega

theorem star (es : List (V × V)) (e : Option V × Option V) (h : e ∈ spokes es) :
    e.1=none ∨ e.2=none := by
  obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl <;> simp

private theorem first (t : ℕ) (x a z : Fin 9) : block mask (6*t) x a z := by
  have m (r : ℕ) (hr : r<3) : mask (6*t+r)=none := by interval_cases r <;> simp [mask,Nat.mul_add_mod_self_left]
  exact ⟨⟨0,by rw [show mask (6*t)=none from m 0 (by decide)]; trivial,
    by rw [m 1 (by decide)]; trivial⟩,by rw [m 2 (by decide)]; trivial⟩

private theorem second (t : ℕ) (x a z : Fin 9) :
    block mask (6*t+3) x a z ↔ step (some threeSlot) (a-x) := by
  have head : mask (6*t+3)=some threeSlot := by simp [mask,Nat.mul_add_mod_self_left]
  have mid : mask (6*t+3+1)=some ⟨(0,0),by decide⟩ := by
    change mask (6*t+4)=_; simp [mask,Nat.mul_add_mod_self_left]
  have last : mask (6*t+3+2)=none := by
    change mask (6*t+5)=_; simp [mask,Nat.mul_add_mod_self_left]
  have flat : ∀ u a : Fin 9, step (some ⟨(0,0),by decide⟩) (a-u) ↔ u=a := by unfold step; decide
  simp only [block,head,mid,last,flat]
  constructor
  · rintro ⟨⟨u,ok,rfl⟩,_⟩; exact ok
  · exact fun ok => ⟨⟨a,ok,rfl⟩,trivial⟩

private theorem pairs (es : List (V × V)) (c : Option V → Fin 9) (t : ℕ) (x : Fin 9) :
    (∃ y, walk mask c (spokes es) (6*t) x y) ↔
    ∀ e ∈ es, step (some threeSlot) (c (some e.2)-c (some e.1)) := by
  induction es generalizing t x with
  | nil => simp [spokes,walk]
  | cons e es ih =>
    change (∃ y, block mask (6*t) x (c none) (c (some e.1)) ∧
      block mask (6*t+3) (c (some e.1)) (c (some e.2)) (c none) ∧
      walk mask c (spokes es) (6*t+3+3) (c none) y) ↔ _
    simp only [first,true_and,second,exists_and_left,show 6*t+3+3=6*(t+1) by omega,ih,List.forall_mem_cons]

private def liftColor (i : Fin 3) : Fin 9 := ⟨3*i.val,by omega⟩
private def colorOf (x : Fin 9) : Fin 3 := ⟨x.val/3,by omega⟩

theorem reduction [DecidableEq V] (es : List (V × V)) :
    feasible (n:=3*(spokes es).length) (fun j => mask j.val) (compile threeSlot (spokes es)) ↔
    ∃ c : V → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  rw [EdgeBlockPaths.native]
  have project : ∀ x y : Fin 9, step (some threeSlot) (y-x) → colorOf x ≠ colorOf y := by
    unfold step; decide
  have lift : ∀ x y : Fin 3, x ≠ y → step (some threeSlot) (liftColor y-liftColor x) := by
    unfold step; decide
  constructor
  · rintro ⟨c,y,ok⟩
    have edge := (pairs es c 0 1).mp ⟨y,ok⟩
    exact ⟨fun v => colorOf (c (some v)),fun e h => project _ _ (edge e h)⟩
  · rintro ⟨c,ok⟩
    let res : Option V → Fin 9 := fun o => o.elim 0 (fun v => liftColor (c v))
    exact ⟨res,(pairs es res 0 1).mpr (fun e h => lift _ _ (ok e h))⟩

end D5.S3.Geometry.AngularReadouts.AlternatingStarColoring
