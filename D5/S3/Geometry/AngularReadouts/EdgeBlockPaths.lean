/- GID: D5/S3/Geometry/AngularReadouts/EdgeBlockPaths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/EdgeBlockPaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three physical frames admit a local residue test, and their sequential composition is equivalent to the compiled graph windows on any partial visible word. -/
import D5.S3.Geometry.AngularReadouts.CliqueVisibleProbe

namespace D5.S3.Geometry.AngularReadouts.EdgeBlockPaths
open PartialSlotFeasibility FreeSlotPolynomial FreeSlotPrefixSum FixedSlotColoring ThreeColorConnectorCut
set_option autoImplicit false
variable {V : Type}
abbrev Mask := ℕ → Option Name

/-- The unmarked position is existential; the last two positions name actual graph vertices. -/
def block (m : Mask) (t : ℕ) (x a z : Fin 9) :=
  (∃ u : Fin 9, step (m t) (u-x) ∧ step (m (t+1)) (a-u)) ∧ step (m (t+2)) (z-a)

theorem slide (m : Mask) (t : ℕ) (x a z b : Fin 9) :
    block m t (x+b) (a+b) (z+b) ↔ block m t x a z := by
  simp only [block,add_sub_add_right_eq_sub]
  apply and_congr_left'
  constructor
  · rintro ⟨u,h,g⟩
    exact ⟨u-b,by rwa [show u-b-x=u-(x+b) by abel],by rwa [show a-(u-b)=a+b-u by abel]⟩
  · rintro ⟨u,h,g⟩
    exact ⟨u+b,by simpa using h,by simpa using g⟩

theorem initial (m : Mask) (d : Fin 9) :
    (∃ a : Fin 9, block m 0 1 a (d+a)) ↔ step (m 2) d := by
  constructor
  · rintro ⟨a,_,endStep⟩
    simpa using endStep
  · intro ok
    have choice (i : ℕ) : ∃ z : Fin 9, step (m i) z := by
      cases eq : m i with
      | none => exact ⟨0,trivial⟩
      | some s => exact ⟨delta s,Or.inl rfl⟩
    obtain ⟨u,hu⟩ := choice 0
    obtain ⟨v,hv⟩ := choice 1
    exact ⟨v+(u+1),⟨u+1,by simpa using hu,by simpa using hv⟩,by simpa using ok⟩

def walk (m : Mask) (c : V → Fin 9) : List (V × V) → ℕ → Fin 9 → Fin 9 → Prop
  | [], _, x, y => x=y
  | (a,z)::es, t, x, y => block m t x (c a) (c z) ∧ walk m c es (t+3) (c z) y

theorem append (m : Mask) (c : V → Fin 9) (l r : List (V × V)) (t : ℕ) (x y : Fin 9) :
    walk m c (l++r) t x y ↔ ∃ h, walk m c l t x h ∧ walk m c r (t+3*l.length) h y := by
  induction l generalizing t x with
  | nil => simp [walk]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.cons_append,walk,ih,List.length_cons]
    rw [show t+3+3*l.length=t+3*(l.length+1) by omega]
    exact ⟨fun ⟨h,u,hu,hr⟩ => ⟨u,⟨h,hu⟩,hr⟩,fun ⟨u,⟨h,hu⟩,hr⟩ => ⟨h,u,hu,hr⟩⟩

private def realizes (m : Mask) (c : V → Fin 9) (es : List (V × V)) (t : ℕ) (x y : Fin 9) :=
  ∃ p : ℕ → Fin 9, p t=x ∧ p (t+3*es.length)=y ∧
    (∀ j, t≤j → j<t+3*es.length → step (m j) (p (j+1)-p j)) ∧
    ∀ v i, (v,i) ∈ schedule t es → p i=c v

private theorem realizes_walk (m : Mask) (c : V → Fin 9) (es : List (V × V)) (t : ℕ) (x y : Fin 9) :
    realizes m c es t x y ↔ walk m c es t x y := by
  induction es generalizing t x with
  | nil =>
    simp only [walk,realizes,List.length_nil,Nat.mul_zero,Nat.add_zero,schedule,List.not_mem_nil,
      false_implies,implies_true,and_true]
    exact ⟨fun ⟨_,hx,hy,_⟩ => hx.symm.trans hy,fun eq => ⟨fun _ => x,rfl,eq,fun _ h l => (l.not_ge h).elim⟩⟩
  | cons e es ih =>
    obtain ⟨a,z⟩ := e
    have endEq : t+3*((a,z)::es).length=t+3+3*es.length := by simp; omega
    rw [walk,←ih]
    constructor
    · rintro ⟨p,start,stop,hs,hm⟩
      have va := hm a (t+2) (List.mem_cons_self ..)
      have vz := hm z (t+3) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [endEq] at hs stop
      refine ⟨⟨⟨p (t+1),?_,?_⟩,?_⟩,p,vz,stop,fun j hj lt => hs j (by omega) lt,?_⟩
      · rw [←start]; exact hs t (by omega) (by omega)
      · rw [←va]; exact hs (t+1) (by omega) (by omega)
      · rw [←va,←vz]; exact hs (t+2) (by omega) (by omega)
      · exact fun v i h => hm v i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · rintro ⟨⟨⟨u,s₀,s₁⟩,s₂⟩,p,st,en,steps,marks⟩
      let q (j : ℕ) := if j=t then x else if j=t+1 then u else if j=t+2 then c a else p j
      have tail {j : ℕ} (h : t+3≤j) : q j=p j := by
        simp [q,show j≠t by omega,show j≠t+1 by omega,show j≠t+2 by omega]
      have q0 : q t=x := by simp [q]
      have q1 : q (t+1)=u := by simp [q]
      have q2 : q (t+2)=c a := by simp [q]
      have q3 : q (t+3)=c z := (tail (by omega)).trans st
      refine ⟨q,q0,?_,?_,?_⟩
      · rw [endEq,tail (by omega)]; exact en
      · intro j lo hi
        rw [endEq] at hi
        rcases Nat.eq_or_lt_of_le lo with rfl|lo
        · simpa only [q0,q1] using s₀
        rcases Nat.eq_or_lt_of_le (show t+1≤j by omega) with rfl|lo
        · simpa only [q1,q2] using s₁
        rcases Nat.eq_or_lt_of_le (show t+2≤j by omega) with rfl|lo
        · simpa only [q2,q3] using s₂
        rw [tail (by omega),tail (by omega)]
        exact steps j (by omega) hi
      · intro v i h
        rcases List.mem_cons.mp h with h|h
        · cases h; exact q2
        rcases List.mem_cons.mp h with h|h
        · cases h; exact q3
        have lower : t+3+2 ≤ i := (range_marks (t+3) es h).1
        rw [tail (by omega)]
        exact marks _ _ h

theorem native [DecidableEq V] (m : Mask) (es : List (V × V)) :
    feasible (n:=3*es.length) (fun j => m j.val) (compile threeSlot es) ↔
      ∃ c : V → Fin 9, ∃ y, walk m c es 0 1 y := by
  rw [paths]
  constructor
  · rintro ⟨p,h0,hw,hs⟩
    obtain ⟨c,hc⟩ := (CliqueVisibleProbe.ties es p).mp hw
    let q (i : ℕ) := p (cut (3*es.length) i)
    refine ⟨c,q (3*es.length),(realizes_walk ..).mp ⟨q,?_,by simp,?_,hc⟩⟩
    · exact h0
    · intro j _ hj
      simp only [Nat.zero_add] at hj
      convert hs ⟨j,hj⟩ using 2 <;> apply congrArg p <;> apply Fin.ext <;>
        simp [cut,Nat.min_eq_left (Nat.succ_le_of_lt hj),Nat.min_eq_left hj.le]
  · rintro ⟨c,y,walked⟩
    obtain ⟨p,start,_,hs,hc⟩ := (realizes_walk ..).mpr walked
    refine ⟨fun i => p i.val,start,(CliqueVisibleProbe.ties ..).mpr ⟨c,?_⟩,?_⟩
    · intro v i h
      simpa only [cut,Nat.min_eq_left (mark_limit es h)] using hc _ _ h
    · intro i
      exact hs i.val (Nat.zero_le _) (by simp)

end D5.S3.Geometry.AngularReadouts.EdgeBlockPaths
