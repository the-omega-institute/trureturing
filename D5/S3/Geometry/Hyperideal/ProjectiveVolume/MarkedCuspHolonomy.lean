/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy
   mirror-E: none(waiver:ideal-octahedron-marked-geometric-holonomy)
   anchors: []
   utility: none
   digest: Opposite old and polar cusp reflections give explicit Lorentz parabolic developing holonomy, faithful on every point off the cusp null plane. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedCuspHolonomy

structure LC where
  u : ℝ
  v : ℝ
  y : ℝ
  z : ℝ

theorem LC.coord_ext {p q : LC} (u : p.u=q.u) (v : p.v=q.v)
    (y : p.y=q.y) (z : p.z=q.z) : p=q := by
  cases p; cases q; cases u; cases v; cases y; cases z; rfl

def lorentzQ (x : LC) : ℝ := -x.u*x.v+x.y^2+x.z^2

def parabolic (a b : ℝ) (x : LC) : LC :=
  ⟨x.u, x.v+2*a*x.y+2*b*x.z+(a^2+b^2)*x.u, x.y+a*x.u, x.z+b*x.u⟩

theorem parabolic_lorentz (a b : ℝ) (x : LC) :
    lorentzQ (parabolic a b x) = lorentzQ x := by
  simp only [lorentzQ, parabolic]
  ring

theorem parabolic_add (a b c d : ℝ) (x : LC) :
    parabolic a b (parabolic c d x) = parabolic (a+c) (b+d) x := by
  apply LC.coord_ext <;> simp only [parabolic] <;> ring

def sideInner (a b : ℝ) (x : LC) : ℝ := -x.u+a*x.y+b*x.z

/-- When a,b ∈ {±1}, this is the linear Lorentz reflection in the literal
    old or polar octahedral plane a*y+b*z=u. -/
def sideReflect (a b : ℝ) (x : LC) : LC :=
  ⟨x.u, x.v-2*sideInner a b x, x.y-a*sideInner a b x, x.z-b*sideInner a b x⟩

theorem sideReflect_lorentz (a b : ℝ) (x : LC) (h : a^2+b^2=2) :
    lorentzQ (sideReflect a b x) = lorentzQ x := by
  simp only [sideReflect, lorentzQ, sideInner]
  linear_combination (-x.u+a*x.y+b*x.z)^2 * h

theorem sideReflect_fixes_face (a b : ℝ) (x : LC) (h : sideInner a b x=0) :
    sideReflect a b x = x := by
  cases x
  simp [sideReflect, h]

theorem sideReflect_involutive (a b : ℝ) (x : LC) (h : a^2+b^2=2) :
    sideReflect a b (sideReflect a b x) = x := by
  have hinner : sideInner a b (sideReflect a b x) = -sideInner a b x := by
    simp only [sideInner, sideReflect]
    linear_combination -(-x.u+a*x.y+b*x.z)*h
  apply LC.coord_ext
  · rfl
  · change (x.v-2*sideInner a b x)-2*sideInner a b (sideReflect a b x) = x.v
    rw [hinner]; ring
  · change (x.y-a*sideInner a b x)-a*sideInner a b (sideReflect a b x) = x.y
    rw [hinner]; ring
  · change (x.z-b*sideInner a b x)-b*sideInner a b (sideReflect a b x) = x.z
    rw [hinner]; ring

/-- The two parallel faces of each mark act as one nonzero parabolic. -/
theorem opposite_face_return (a b : ℝ) (x : LC) (h : a^2+b^2=2) :
    sideReflect a b (sideReflect (-a) (-b) x) = parabolic (2*a) (2*b) x := by
  have hi : sideInner a b (sideReflect (-a) (-b) x) = sideInner (-a) (-b) x - 2*x.u := by
    simp only [sideInner,sideReflect]
    linear_combination (-x.u+(-a)*x.y+(-b)*x.z)*h
  apply LC.coord_ext
  · rfl
  · change (x.v-2*sideInner (-a) (-b) x)-2*sideInner a b (sideReflect (-a) (-b) x) =
      x.v+2*(2*a)*x.y+2*(2*b)*x.z+((2*a)^2+(2*b)^2)*x.u
    rw [hi]
    unfold sideInner
    linear_combination -4*x.u*h
  · change (x.y-(-a)*sideInner (-a) (-b) x)-a*sideInner a b (sideReflect (-a) (-b) x) = _
    rw [hi]
    simp only [parabolic]
    ring
  · change (x.z-(-b)*sideInner (-a) (-b) x)-b*sideInner a b (sideReflect (-a) (-b) x) = _
    rw [hi]
    simp only [parabolic]
    ring

def marked (d : ℝ) (m n : ℤ) (x : LC) :=
  parabolic (d*(m:ℝ)+2*(n:ℝ)) (d*(m:ℝ)-2*(n:ℝ)) x

theorem marked_add (d : ℝ) (m n m' n' : ℤ) (x : LC) :
    marked d m n (marked d m' n' x) = marked d (m+m') (n+n') x := by
  unfold marked
  rw [parabolic_add]
  push_cast
  congr 1 <;> ring

/-- Injectivity already at any point off the cusp null plane, not only as
    homomorphisms. In particular no nonzero mark has an open fixed set. -/
theorem marked_faithful_at (d : ℝ) (m n m' n' : ℤ) (x : LC)
    (hd : d ≠ 0) (hu : x.u ≠ 0) (h : marked d m n x = marked d m' n' x) :
    m=m' ∧ n=n' := by
  have hy := congrArg LC.y h
  have hz := congrArg LC.z h
  simp only [marked,parabolic] at hy hz
  have hm : d*((m:ℝ)-(m':ℝ))*x.u=0 := by linear_combination (hy+hz)/2
  have hn : ((n:ℝ)-(n':ℝ))*x.u=0 := by linear_combination (hy-hz)/4
  have hm' := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hu)).resolve_left hd)
  have hn' := sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hu)
  exact ⟨by exact_mod_cast hm', by exact_mod_cast hn'⟩

theorem marked_nontrivial_loop (d : ℝ) (x : LC) (hd : d ≠ 0) (hu : x.u ≠ 0) :
    marked d 1 0 x ≠ x := by
  have hzero : marked d 0 0 x = x := by cases x; simp [marked,parabolic]
  intro h
  have := (marked_faithful_at d 1 0 0 0 x hd hu (h.trans hzero.symm)).1
  contradiction

theorem opposite_pair_iterate (k : ℕ) (a b : ℝ) (x : LC) (h : a^2+b^2=2) :
    (sideReflect a b ∘ sideReflect (-a) (-b))^[k] x =
      parabolic (2*k*a) (2*k*b) x := by
  induction k generalizing x with
  | zero => cases x; simp [parabolic]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    change parabolic (2 * ↑k * a) (2 * ↑k * b)
      (sideReflect a b (sideReflect (-a) (-b) x)) = _
    rw [opposite_face_return a b x h, parabolic_add]
    push_cast
    congr 1 <;> ring

/-- In the cusp-adapted signs, one trip around a degree 2k strip and one
    traverse of the polar double have the two claimed marked translations. -/
theorem old_polar_marked_returns (k : ℕ) (x : LC) :
    (sideReflect 1 1 ∘ sideReflect (-1) (-1))^[k] x = marked (2*(k:ℝ)) 1 0 x ∧
    sideReflect 1 (-1) (sideReflect (-1) 1 x) = marked (2*(k:ℝ)) 0 1 x := by
  constructor
  · rw [opposite_pair_iterate k 1 1 x (by norm_num)]
    simp [marked]
  · have h := opposite_face_return 1 (-1) x (by norm_num)
    norm_num [marked] at h ⊢
    exact h

/-- On the unit horosphere, the two independent marks translate by d
    and 2 in square-side units; the physical Euclidean length uses the
    unrotated Lorentz screen. -/
theorem unit_horosphere_lattice (d : ℝ) (m n : ℤ) (x : LC) (hu : x.u=1) :
    let X := marked d m n x
    let dy := X.y-x.y
    let dz := X.z-x.z
    (dy+dz)/2=d*(m:ℝ) ∧ (dy-dz)/2=2*(n:ℝ) ∧
      dy^2+dz^2=2*d^2*(m:ℝ)^2+8*(n:ℝ)^2 := by
  simp only [marked,parabolic,hu,mul_one]
  constructor
  · ring
  · constructor <;> ring


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedCuspHolonomy
