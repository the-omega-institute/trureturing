/- GID: D5/S3/Geometry/AngularReadouts/BoundedRawSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoundedRawSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A four-branch Boolean search checks a predicate on every boxed extension of a specified primitive suffix. -/
import D5.S3.Geometry.AngularReadouts.ReverseRayBox

namespace D5.S3.Geometry.AngularReadouts.BoundedRawSearch
open BlueprintRayAddress ReverseRayBox
set_option autoImplicit false

/-- Traverse the four raw predecessors of a suffix, keeping its primitive coordinates. -/
private def scan (cap : ℕ) (leaf : Word → Bool) : ℕ → Word → ℕ → ℕ → ℕ → Bool
  | 0,w,x,y,z => if x≤cap ∧ y≤cap ∧ z≤cap then leaf w else true
  | n+1,w,x,y,z =>
    let m := x+y+z
    if m>3*cap then true else
    let a := x+z
    let b := x+y
    let c := y+z
    (if a%2=0 ∧ b%2=0 then scan cap leaf n (0::w) (a/2) (b/2) (c/2)
     else scan cap leaf n (0::w) a b c) &&
      scan cap leaf n (1::w) m y z && scan cap leaf n (2::w) z m y && scan cap leaf n (3::w) y z m

abbrev checked (cap : ℕ) (leaf : Word → Bool) (n : ℕ) (w : Word) (p : Ray) := scan cap leaf n w p.1 p.2.1 p.2.2=true

private theorem child (cap : ℕ) (leaf : Word → Bool) (n : ℕ) (w : Word) (p : Ray) (d : Fin 4)
    (ok : checked cap leaf (n+1) w p) (bound : mass p≤3*cap) :
    checked cap leaf n (d::w) (ReverseRayBox.step d p) := by
  obtain ⟨x,y,z⟩ := p
  change x+y+z≤3*cap at bound
  simp only [checked,scan,gt_iff_lt,ite_eq_right (Nat.not_lt.mpr bound),Bool.and_eq_true] at ok
  fin_cases d
  · change scan cap leaf n (0::w) _ _ _=true
    have h := ok.1.1.1
    by_cases even : (x+z)%2=0 ∧ (x+y)%2=0
    · have ev : 2∣x+z ∧ 2∣x+y ∧ 2∣y+z := by omega
      simpa [ReverseRayBox.step,lift,ev.1,ev.2.1,ev.2.2] using
        (show scan cap leaf n (0::w) ((x+z)/2) ((x+y)/2) ((y+z)/2)=true from by simpa only [ite_eq_left even] using h)
    · have no : ¬(2∣x+z ∧ 2∣x+y ∧ 2∣y+z) := by omega
      simpa [checked,ReverseRayBox.step,lift,no] using
        (show scan cap leaf n (0::w) (x+z) (x+y) (y+z)=true from by simpa only [ite_eq_right even] using h)
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.1.1.2
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.1.2
  · simpa [checked,ReverseRayBox.step,lift,mass] using ok.2

/-- Pruning uses the suffix mass; a prefix outside the cube may still
    return to it, so the coordinate cutoff itself is applied only at leaves. -/
theorem reaches (cap : ℕ) (leaf : Word → Bool) (pre w : Word) (ok : checked cap leaf pre.length w (ray w))
    (box : ray (pre++w)≤((cap,cap,cap) : Ray)) : leaf (pre++w)=true := by
  induction pre using List.reverseRecOn generalizing w with
  | nil =>
    change (if _ then leaf w else true)=true at ok
    rwa [ite_eq_left (show (ray w).1≤cap ∧ (ray w).2.1≤cap ∧ (ray w).2.2≤cap from box)] at ok
  | append_singleton pre d ih =>
    have h₁ := suffix_mass (pre++[d]) w
    obtain ⟨hx,hy,hz⟩ := box
    have boxed : ray ((pre++[d])++w)≤((cap,cap,cap) : Ray) := ⟨hx,hy,hz⟩
    let r := ray ((pre++[d])++w)
    change r.1≤cap at hx
    change r.2.1≤cap at hy
    change r.2.2≤cap at hz
    have limit : mass (ray w)≤3*cap := h₁.trans (show mass r≤3*cap by unfold mass; omega)
    have childOk := child cap leaf pre.length w (ray w) d (by simpa only [List.length_append,List.length_singleton] using ok) limit
    rw [← ray_cons] at childOk
    simpa only [List.append_assoc,List.singleton_append] using
      ih (d::w) childOk (by simpa only [List.append_assoc,List.singleton_append] using boxed)

end D5.S3.Geometry.AngularReadouts.BoundedRawSearch
