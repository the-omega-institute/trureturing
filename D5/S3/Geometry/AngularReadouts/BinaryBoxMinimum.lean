/- GID: D5/S3/Geometry/AngularReadouts/BinaryBoxMinimum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryBoxMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded-decision oracle recovers the unrestricted minimum feasible coordinate cap with polynomially many binary queries. -/
import D5.S3.Geometry.AngularReadouts.BoxedSlotGraphReduction
import D5.S3.Geometry.AngularReadouts.UnaryBoxMinimum

namespace D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum
open IntervalTape SparseSlotOrientations BoxedSlotGraphReduction
set_option autoImplicit false
variable {n : ℕ}

/-- The first value is the least accepted cap in a promised dyadic interval.
    The list records the exact decision queries issued. -/
def bisect (ask : ℕ → Bool) : ℕ → ℕ → ℕ × List ℕ
  | 0, lo => (lo,[])
  | k+1, lo =>
    let cut := lo+2^k-1
    let next := bisect ask k (if ask cut then lo else lo+2^k)
    (next.1,cut::next.2)

theorem recover (ask : ℕ → Bool) (v k lo : ℕ) (start : lo≤v) (stop : v<lo+2^k)
    (spec : ∀ j, lo≤j → j<lo+2^k → (ask j=true ↔ v≤j)) :
    (bisect ask k lo).1=v ∧ (bisect ask k lo).2.length=k ∧
      ∀ j ∈ (bisect ask k lo).2, lo≤j ∧ j<lo+2^k := by
  induction k generalizing lo with
  | zero => simp only [pow_zero] at stop; simp [bisect,show lo=v by omega]
  | succ k ih =>
    let cut := lo+2^k-1
    have pos := Nat.two_pow_pos k
    rw [pow_succ] at stop spec ⊢
    have mid : lo≤cut ∧ cut<lo+2^k*2 := by dsimp [cut]; omega
    by_cases yes : ask cut=true
    · have le := (spec cut mid.1 mid.2).mp yes
      have ⟨atV,count,between⟩ := ih lo start (by dsimp [cut] at le; omega)
        (fun j low up => spec j low (by omega))
      simp only [bisect,←show cut=lo+2^k-1 by rfl,yes,ite_true,atV,count,List.length_cons,
        true_and,List.mem_cons]
      intro j mem
      rcases mem with rfl|mem
      · exact mid
      · obtain ⟨l,r⟩ := between j mem
        exact ⟨l,by omega⟩
    · have gt : ¬v≤cut := fun le => yes ((spec cut mid.1 mid.2).mpr le)
      have ⟨atV,count,between⟩ := ih (lo+2^k) (by dsimp [cut] at gt; omega) (by omega)
        (fun j low up => spec j (by omega) (by omega))
      simp only [bisect,←show cut=lo+2^k-1 by rfl,ite_eq_right yes,atV,count,List.length_cons,
        true_and,List.mem_cons]
      intro j mem
      rcases mem with rfl|mem
      · exact mid
      · obtain ⟨l,r⟩ := between j mem
        exact ⟨by omega,by omega⟩

/-- One initial feasibility query handles instances with no ray at any cap. -/
def solve (ps : Pins n) (ws : List Window) (c : Fin 3) : Option ℕ × List ℕ :=
  let m := ws.length+ps.entries.length
  let B := cap n m
  let ask := fun b => BoundedSlotDepth.feasible b ps ws c
  if ask B then
    let out := bisect ask (width n m) 0
    (some out.1,B::out.2)
  else (none,[B])

theorem exact_minimum (ps : Pins n) (ws : List Window) (c : Fin 3) :
    let m := ws.length+ps.entries.length
    let out := solve ps ws c
    (out.1=none ↔ ¬PartialSlotFeasibility.feasible ps.lookup ws) ∧
    (∀ v, out.1=some v → BoundedSlotDepth.feasible v ps ws c=true ∧
      ∀ b, BoundedSlotDepth.feasible b ps ws c=true → v≤b) ∧
    out.2.length≤width n m+1 ∧ ∀ j ∈ out.2, j.size≤width n m := by
  dsimp only
  let w := width n (ws.length+ps.entries.length)
  let B := cap n (ws.length+ps.entries.length)
  let ask := fun b => BoundedSlotDepth.feasible b ps ws c
  let v := UnaryBoxMinimum.minimum B ps ws c
  have eq := sufficient ps ws c B le_rfl
  have bits : B.size≤w := cap_bits ..
  have pos := Nat.two_pow_pos w
  have shape : B=2^w-1 := rfl
  by_cases yes : ask B=true
  · have fits : v≤B := (UnaryBoxMinimum.threshold B B le_rfl ps ws c).mpr yes
    have feasible := eq.mp yes
    obtain ⟨found,count,range⟩ := recover ask v w 0 (Nat.zero_le _) (by omega)
      (fun j _ hj => (UnaryBoxMinimum.threshold j B (by omega) ps ws c).symm)
    have out : solve ps ws c=(some v,B::(bisect ask w 0).2) := by
      change (if ask B then _ else _) = _
      rw [ite_eq_left yes]; exact congrArg (fun j => (some j,B::(bisect ask w 0).2)) found
    rw [out]
    refine ⟨by simp [feasible],?_,by simp [count,w],?_⟩
    · rintro k hk
      obtain rfl := Option.some.inj hk
      exact ⟨(UnaryBoxMinimum.threshold v B fits ps ws c).mp le_rfl,fun b hb => by
        by_cases inBox : b≤B
        · exact (UnaryBoxMinimum.threshold b B inBox ps ws c).mpr hb
        · omega⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact bits
      · have bound := (range j h).2
        change j.size≤w
        exact Nat.size_le.mpr (by omega)
  · have no : ¬PartialSlotFeasibility.feasible ps.lookup ws := fun h => yes (eq.mpr h)
    have out : solve ps ws c=(none,[B]) := by
      change (if ask B then _ else _)=_
      rw [ite_eq_right yes]
    rw [out]
    simp [no,bits,w,B]

/-- A single optimum query answers the boxed decision problem at any cap,
    including caps larger than the one used by the search. -/
theorem decision_of_minimum (B : ℕ) (ps : Pins n) (ws : List Window) (c : Fin 3) :
    BoundedSlotDepth.feasible B ps ws c=true ↔ ∃ v, (solve ps ws c).1=some v ∧ v≤B := by
  obtain ⟨none_iff,least,_⟩ := exact_minimum ps ws c
  constructor
  · intro yes
    cases opt : (solve ps ws c).1 with
    | none =>
      obtain ⟨p,_,ok⟩ := (BoundedSlotDepth.feasible_iff ..).mp yes
      exact (none_iff.mp opt (SparsePinnedRay.feasible_of_verify ps ws c p ok)).elim
    | some v => exact ⟨v,rfl,(least v opt).2 B yes⟩
  · rintro ⟨v,opt,le⟩
    obtain ⟨p,box,ok⟩ := (BoundedSlotDepth.feasible_iff ..).mp (least v opt).1
    exact (BoundedSlotDepth.feasible_iff ..).mpr
      ⟨p,⟨box.1.trans le,box.2.1.trans le,box.2.2.trans le⟩,ok⟩

end D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum
