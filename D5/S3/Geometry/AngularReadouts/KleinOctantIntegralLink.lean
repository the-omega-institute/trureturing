/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntegralLink
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntegralLink
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A five-clause exact-one link copies a Boolean bit uniquely. All four terminal pairs and all fifteen local winners have integer extensions using only minus one, zero and one. One winner forces the sum of two other entries to be minus one. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntegralLink
open ExactOneRookBlocks
set_option autoImplicit false

def linear {v m : ℕ} (F : Formula v m) {R : Type*} [Add R] [One R] (a : Fin v → R) :=
  ∀ c, a (F c 0)+a (F c 1)+a (F c 2)=1
def bit {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0
def small {k : ℕ} (z : Fin k → ℤ) := ∀ i, -1 ≤ z i ∧ z i ≤ 1

def link : Formula 8 5 := ![![1,0,6],![3,1,5],![5,6,7],![2,0,5],![1,4,7]]
def bits (b : Bool) : Fin 8 → Bool := ![b,false,!b,true,!b,false,!b,b]
theorem exact (a : Fin 8 → Bool) : Satisfies link a ↔ a=bits (a 0) := by
  revert a; unfold Satisfies ExistsUnique; decide +kernel
theorem ends (b : Bool) : bits b 0=b ∧ bits b 7=b := ⟨rfl,rfl⟩

def lift {R : Type*} [Ring R] (p q t : R) : Fin 8 → R :=
  ![p,t,1-p-p-t+q,1-p-t-t+q,1-t-q,p+t-q,1-p-t,q]

theorem linear_lift {R : Type*} [Ring R] (p q t : R) : linear link (lift p q t) := by
  intro c; fin_cases c <;> simp [link,lift] <;> abel

theorem pair (u v : Bool) : ∃ a : Fin 8 → ℤ, linear link a ∧ small a ∧ a 0=bit u ∧ a 7=bit v := by
  refine ⟨lift (bit u) (bit v) (bit (!u && v)),linear_lift _ _ _,?_,rfl,rfl⟩
  revert u v; unfold small; decide +kernel

private def parameters : Fin 5 → Fin 3 → Bool × Bool × Bool :=
  ![![(false,false,true),(true,false,false),(false,false,false)],
    ![(false,false,false),(false,true,true),(true,false,false)],
    ![(false,false,true),(false,false,false),(false,true,true)],
    ![(false,false,false),(true,true,false),(false,false,true)],
    ![(false,false,true),(false,false,false),(true,true,false)]]

theorem winner (c : Fin 5) (j : Fin 3) : ∃ (u v : Bool) (a : Fin 8 → ℤ), linear link a ∧ small a ∧
    a 0=bit u ∧ a 7=bit v ∧ ∀ s, a (link c s)=bit (decide (s=j)) := by
  let p := parameters c j
  refine ⟨p.1,p.2.1,lift (bit p.1) (bit p.2.1) (bit p.2.2),linear_lift _ _ _,?_,rfl,rfl,?_⟩
  · dsimp only [p]; revert c j; unfold small; decide +kernel
  · dsimp only [p]; revert c j; decide +kernel

theorem balance {R : Type*} [CommRing R] {z : Fin 8 → R} (h : linear link z) :
    z 3+z 4+2*z 1=1+z 6 := by
  have a : z 3+z 1+z 5=1 := h 1
  have b : z 5+z 6+z 7=1 := h 2
  have c : z 1+z 4+z 7=1 := h 4
  linear_combination a-b+c

end D5.S3.Geometry.AngularReadouts.KleinOctantIntegralLink
