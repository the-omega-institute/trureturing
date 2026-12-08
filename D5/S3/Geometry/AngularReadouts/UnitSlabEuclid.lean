/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabEuclid
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabEuclid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Subtractive Euclid on the shifted slab coordinates gives the minimum primitive reading depth and a gcd criterion for eventual readability. -/
import D5.S3.Geometry.AngularReadouts.UnitWidthRay

namespace D5.S3.Geometry.AngularReadouts.UnitSlabEuclid
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal GateOffsetRotation UnitWidthRay
set_option autoImplicit false

private def seen (n : ℕ) (p : Ray) := (observe n p).isSome

private theorem next (n : ℕ) (p : Ray) :
    seen (n+1) p = ((peel p).map fun v => seen n v.2).getD false := by
  simp only [seen,nextRead]
  cases eq : peel p with
  | none => rfl
  | some v => simp

private theorem cyclic (n : ℕ) (p : Ray) : seen n (cycle p)=seen n p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨x,y,z⟩ := p
    have bal : balanced (cycle (x,y,z)) ↔ balanced (x,y,z) := by
      simp only [cycle,balanced]; omega
    by_cases h : balanced (x,y,z) <;> simp [seen,observe,walk,bal,h]
  | succ n ih =>
    obtain ⟨x,y,z⟩ := p
    rw [next,next]
    simp only [cycle,peel]
    by_cases zero : x=0 ∨ y=0 ∨ z=0
    · have rot : y=0 ∨ z=0 ∨ x=0 := by omega
      simp [zero,rot]
    have rot : ¬ (y=0 ∨ z=0 ∨ x=0) := by omega
    simp only [zero,rot,ite_false]
    by_cases a : y+z<x <;> by_cases b : z+x<y <;> by_cases c : x+y<z <;>
      try first | (exfalso; omega) | (simp only [a,b,c,ite_false,ite_true]; rfl)
    by_cases middle : x<y+z ∧ y<z+x ∧ z<x+y
    · have rotMid : y<z+x ∧ z<x+y ∧ x<y+z := by omega
      simpa only [a,b,c,ite_false,middle,rotMid,and_self,ite_true,cycle,Option.map_some,Option.getD_some]
        using ih (x+y-z,y+z-x,z+x-y)
    · have rotMid : ¬ (y<z+x ∧ z<x+y ∧ x<y+z) := by omega
      simp [a,b,c,middle,rotMid]

private theorem base (n x : ℕ) : seen n (x,1,1)=true ↔ ∃ k≤n, x=2*k+1 := by
  have same : primitiveRead n (x,1,1)=observe n (x,1,1) := by simp [primitiveRead,content]
  rw [seen,← same,Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨k,le,eq,_⟩ := (read_line ..).mp h
    exact ⟨_,le,eq⟩
  · rintro ⟨k,le,eq⟩
    exact ⟨_,(read_line ..).mpr ⟨k,le,eq,rfl⟩⟩

private theorem diagonal (n x : ℕ) (pos : 0<x) :
    seen n (x,x,1)=true ↔ (if x=1 then 0 else x)≤n := by
  by_cases h : x=1
  · subst x
    rw [base]
    simp
  · cases n with
    | zero => simp [seen,observe,walk,balanced,h,pos,pos.ne']
    | succ n =>
      have hp : peel (x,x,1)=some (0,(2*x-1,1,1)) := by
        simp [peel,pos.ne',show 1+x>x by omega,show 1<x+x by omega,
          show x+1-x=1 by omega,show 1+x-x=1 by omega,two_mul]
      rw [next,hp]
      change seen n (2*x-1,1,1)=true ↔ _
      rw [base,ite_eq_right h]
      constructor
      · rintro ⟨k,hk,eq⟩; omega
      · intro le; exact ⟨x-1,by omega,by omega⟩

/-- Each subtraction on (x+1,y+1) costs one raw letter.
    A diagonal with x>1 needs x more letters, including its central step. -/
def cost (x y : ℕ) : Option ℕ :=
  if x=0 ∨ y=0 then none else
  if x=y then some (if x=1 then 0 else x) else
  if y+1<x then (cost (x-(y+1)) y).map (·+1) else
  if x+1<y then (cost x (y-(x+1))).map (·+1) else none
termination_by x+y
decreasing_by all_goals omega

private theorem off (x y : ℕ) (wall : peel (x,y,1)=none) (h : ¬ balanced (x,y,1)) (n : ℕ) :
    seen n (x,y,1)=false := by
  cases n with
  | zero => simp [seen,observe,walk,h]
  | succ n => simp [next,wall]

private theorem corner_cost (n : ℕ) (p q : Ray) (c : Option ℕ) (d : Fin 4)
    (h : ¬ balanced p) (hp : peel p=some (d,q))
    (ih : ∀ m, seen m q=true ↔ ∃ k, c=some k ∧ k ≤ m) :
    seen n p=true ↔ ∃ k, c.map (·+1)=some k ∧ k≤n := by
  cases n with
  | zero => cases c <;> simp [seen,observe,walk,h]
  | succ n =>
    rw [next,hp]
    change seen n q=true ↔ _
    rw [ih]
    cases c <;> simp

private theorem exact_cost (x y n : ℕ) :
    seen n (x,y,1)=true ↔ ∃ k, cost x y=some k ∧ k≤n := by
  rw [cost]
  split
  · rename_i zero
    have wall : peel (x,y,1)=none := by simp [peel,zero]
    rw [off _ _ wall (by simp only [balanced]; omega)]
    simp
  split
  · rename_i eq
    subst y
    rw [diagonal _ _ (by omega)]
    simp
  split
  · rename_i left
    have hp : peel (x,y,1)=some (1,(x-(y+1),y,1)) := by simp [peel,show x≠0 by omega,show y≠0 by omega,left]
    exact corner_cost _ _ _ _ _ (by simp only [balanced]; omega) hp
      (fun m => exact_cost _ _ m)
  split
  · rename_i right
    have hp : peel (x,y,1)=some (2,cycle (x,y-(x+1),1)) := by
      simp [cycle,peel,show x≠0 by omega,show y≠0 by omega,show ¬y+1<x by omega,Nat.add_comm 1,right]
    exact corner_cost _ _ _ _ _ (by simp only [balanced]; omega) hp
      (fun m => (by rw [cyclic]; exact exact_cost _ _ m))
  · have wall : peel (x,y,1)=none := by
      simp only [peel]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [off _ _ wall (by simp only [balanced]; omega)]
    simp
termination_by x+y
decreasing_by all_goals omega

theorem read_iff (x y n : ℕ) :
    (primitiveRead n (x,y,1)).isSome=true ↔ ∃ k, cost x y=some k ∧ k≤n := by
  simpa [primitiveRead,content,seen] using exact_cost x y n

theorem cost_gcd (x y : ℕ) : (cost x y).isSome=true ↔ 1<Nat.gcd (x+1) (y+1) := by
  rw [cost]
  split
  · rename_i zero
    rcases zero with rfl|rfl <;> simp
  split
  · rename_i eq
    subst y
    simp only [Option.isSome_some,Nat.gcd_self,true_iff]
    omega
  split
  · rename_i left
    rw [Option.isSome_map,cost_gcd,show x-(y+1)+1=(x+1)-(y+1) by omega,
      Nat.gcd_sub_self_left (by omega)]
  split
  · rename_i right
    rw [Option.isSome_map,cost_gcd,show y-(x+1)+1=(y+1)-(x+1) by omega,
      Nat.gcd_sub_self_right (by omega)]
  · have adj : x=y+1 ∨ y=x+1 := by omega
    rcases adj with rfl|rfl <;> simp
termination_by x+y
decreasing_by all_goals omega

theorem eventual (x y : ℕ) :
    (∃ n, (primitiveRead n (x,y,1)).isSome=true) ↔ 1<Nat.gcd (x+1) (y+1) := by
  rw [← cost_gcd,Option.isSome_iff_exists]
  simp only [read_iff]
  constructor
  · rintro ⟨_,k,eq,_⟩
    exact ⟨k,eq⟩
  · rintro ⟨k,eq⟩
    exact ⟨k,k,eq,le_rfl⟩

end D5.S3.Geometry.AngularReadouts.UnitSlabEuclid
