/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntegralAlphabet
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntegralAlphabet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Among integer alphabets obtained by adding one symbol to zero and one, only minus one permits a non-Boolean triple summing to one. For every other choice a linear witness yields an exact-one assignment. The previous binary link already loses two winners modulo three. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport
import D5.S3.Geometry.AngularReadouts.KleinOctantParityLink

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntegralAlphabet
open KleinOctantIntegralLink KleinOctantIntegralSupport ExactOneRookBlocks
set_option autoImplicit false

def alphabet (d x : ℤ) := x=0 ∨ x=1 ∨ x=d

private theorem boolean (d x y z : ℤ) (hd : d ≠ -1) (hx : alphabet d x) (hy : alphabet d y)
    (hz : alphabet d z) (sum : x+y+z=1) : x=0 ∨ x=1 := by
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> omega

theorem decode {v m : ℕ} (F : Formula v m) (d : ℤ) (hd : d≠ -1) (z : Fin v → ℤ)
    (values : ∀ x, alphabet d (z x)) (eqs : linear F z) :
    Satisfies F (fun x => decide (z x=1)) := by
  intro c
  let g (i : Fin 3) := z (F c i)
  have sum : g 0+g 1+g 2=1 := eqs c
  have a := boolean d (g 0) (g 1) (g 2) hd (values _) (values _) (values _) sum
  have b := boolean d (g 1) (g 2) (g 0) hd (values _) (values _) (values _) (by omega)
  have t := boolean d (g 2) (g 0) (g 1) hd (values _) (values _) (values _) (by omega)
  change ∃! i, decide (g i=1)=true
  rw [show (∃! i, decide (g i=1)=true) ↔
    (g 0=1 ∧ g 1≠1 ∧ g 2≠1) ∨ (g 1=1 ∧ g 0≠1 ∧ g 2≠1) ∨ (g 2=1 ∧ g 0≠1 ∧ g 1≠1) by
    have h : ∀ f : Fin 3 → Bool, (∃! i, f i=true) ↔
      (f 0=true ∧ f 1≠true ∧ f 2≠true) ∨ (f 1=true ∧ f 0≠true ∧ f 2≠true) ∨
      (f 2=true ∧ f 0≠true ∧ f 1≠true) := by unfold ExistsUnique; decide +kernel
    simpa using h (fun i => decide (g i=1))]
  omega

theorem old_mod_three (z : Fin 7 → ZMod 3) (eqs : linear KleinOctantParityLink.link z) :
    z 0=z 3 ∧ z 1=z 2 := by
  have a : z 0+z 1+z 6=1 := eqs 0
  have b : z 2+z 3+z 6=1 := eqs 2
  have c : z 1+z 3+z 5=1 := eqs 3
  have d : z 0+z 2+z 5=1 := eqs 4
  constructor
  · linear_combination (norm := (ring_nf; simp [show (3 : ZMod 3)=0 by decide])) 2*(a-b-c+d)
  · linear_combination (norm := (ring_nf; simp [show (3 : ZMod 3)=0 by decide])) 2*(a-b+c-d)

end D5.S3.Geometry.AngularReadouts.KleinOctantIntegralAlphabet
