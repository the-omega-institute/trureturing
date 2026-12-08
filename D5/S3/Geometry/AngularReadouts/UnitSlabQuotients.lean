/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabQuotients
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabQuotients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quotient batches compute the exact minimum slab reading depth in at most the combined binary length of the two coordinates. -/
import D5.S3.Geometry.AngularReadouts.UnitSlabEuclid

namespace D5.S3.Geometry.AngularReadouts.UnitSlabQuotients
open UnitSlabEuclid ProjectiveRayTerminal
set_option autoImplicit false

private theorem add_left (x y : ℕ) :
    cost (x+(y+1)) y=(cost x y).map (·+1) := by
  by_cases hy : y=0
  · subst y; simp [cost]
  by_cases hx : x=0
  · subst x
    rw [cost.eq_1 (0+(y+1)) y,cost.eq_1 0 y]
    simp [hy,show ¬y+1+1<y by omega]
  rw [cost.eq_1 (x+(y+1)) y]
  simp [hx,hy,show x+(y+1)≠y by omega,show y+1<x+(y+1) by omega]

private theorem add_right (x y : ℕ) :
    cost x (y+(x+1))=(cost x y).map (·+1) := by
  by_cases hx : x=0
  · subst x; simp [cost]
  by_cases hy : y=0
  · subst y
    rw [cost.eq_1 x (0+(x+1)),cost.eq_1 x 0]
    simp [hx,show ¬x+1+1<x by omega]
  rw [cost.eq_1 x (y+(x+1))]
  simp [hx,hy,show x≠y+(x+1) by omega,show ¬y+(x+1)+1<x by omega,
    show x+1<y+(x+1) by omega]

private theorem batches (f : ℕ → Option ℕ) (d : ℕ)
    (step : ∀ u, f (u+d)=(f u).map (·+1)) (r k : ℕ) :
    f (r+d*k)=(f r).map (·+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,step,ih]
    cases f r <;> rfl

/-- One division discards at least one input bit from the changed field. -/
theorem remainder_bits (x d : ℕ) (hd : 0<d) (le : d≤x) : (x%d).size<x.size := by
  have positive := (Nat.div_pos le hd)
  have rem := Nat.mod_lt x hd
  have mul : d≤d*(x/d) := by simpa using Nat.mul_le_mul_left d positive
  have eq := Nat.mod_add_div x d
  have lt : 2*(x%d)<x := by omega
  have pos := Nat.size_pos.mpr (show 0<x by omega)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have bound := Nat.lt_size_self x
  rw [hb,pow_succ] at bound
  rw [hb]
  exact Nat.lt_succ_of_le (Nat.size_le.mpr (by omega))

/-- Return the number of quotient rounds and the minimum number of raw letters.
    A zero coordinate (including a wall reached by division) has no reading. -/
def run (x y : ℕ) : ℕ × Option ℕ :=
  if x=0 ∨ y=0 then (0,none)
  else if x=y then (0,some (if x=1 then 0 else x))
  else if y<x then
    let next := run (x%(y+1)) y
    (next.1+1,next.2.map (·+(x/(y+1))))
  else
    let next := run x (y%(x+1))
    (next.1+1,next.2.map (·+(y/(x+1))))
termination_by x.size+y.size
decreasing_by
  · have := remainder_bits x (y+1) (by omega) (by omega); omega
  · have := remainder_bits y (x+1) (by omega) (by omega); omega

theorem specification (x y : ℕ) :
    (run x y).2=cost x y ∧ (run x y).1≤x.size+y.size := by
  rw [run]
  split
  · rename_i zero
    simp [cost,zero]
  split
  · rename_i eq
    subst y
    rw [cost]
    simp [show x≠0 by omega]
  split
  · rename_i lt
    obtain ⟨answer,rounds⟩ := specification (x%(y+1)) y
    have eq := batches (fun u => cost u y) (y+1) (fun u => add_left u y) (x%(y+1)) (x/(y+1))
    rw [Nat.mod_add_div] at eq
    dsimp only at eq ⊢
    have := remainder_bits x (y+1) (by omega) (by omega)
    exact ⟨(congrArg _ answer).trans eq.symm,by omega⟩
  · obtain ⟨answer,rounds⟩ := specification x (y%(x+1))
    have eq := batches (cost x) (x+1) (add_right x) (y%(x+1)) (y/(x+1))
    rw [Nat.mod_add_div] at eq
    dsimp only at eq ⊢
    have := remainder_bits y (x+1) (by omega) (by omega)
    exact ⟨(congrArg _ answer).trans eq.symm,by omega⟩
termination_by x.size+y.size
decreasing_by
  · have := remainder_bits x (y+1) (by omega) (by omega); omega
  · have := remainder_bits y (x+1) (by omega) (by omega); omega

theorem minimum_le (x y k : ℕ) (ok : cost x y=some k) : k≤x+y := by
  rw [cost] at ok
  split at ok
  · contradiction
  split at ok
  · split at ok <;> simp_all
    omega
  split at ok
  · obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    have := minimum_le _ _ _ h
    omega
  split at ok
  · obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    have := minimum_le _ _ _ h
    omega
  · contradiction
termination_by x+y
decreasing_by all_goals omega

def accepts (x y depth : ℕ) := (run x y).2.any (·≤depth)

theorem native (x y depth : ℕ) :
    accepts x y depth=(primitiveRead depth (x,y,1)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [read_iff,accepts,(specification x y).1]
  cases cost x y <;> simp

end D5.S3.Geometry.AngularReadouts.UnitSlabQuotients
