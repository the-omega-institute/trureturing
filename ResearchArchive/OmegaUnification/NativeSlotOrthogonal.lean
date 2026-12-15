import Mathlib.Algebra.Order.BigOperators.Group.Finset
import NativeSlotRawCollision
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace NativeSlotOrthogonal
open NativeSlotCollision NativeSlotRawCollision
noncomputable section

def shift (x : Samples) (b : ℝ) (v : V) : Samples :=
  ⟨x.center+b,fun i => x.left i+b+v i,fun i => x.right i+b-v i⟩

theorem fiber (t : ℝ) (p : 0 < t) (x y : Samples) :
    observe t x = observe t y ↔ ∃ b v, y = shift x b v := by
  constructor
  · intro h
    refine ⟨y.center-x.center,fun i => y.left i-x.left i-(y.center-x.center),?_⟩
    have r (i : Fin 18) := (div_left_inj' p.ne').mp (show
      (x.left i+x.right i-2*x.center)/t = (y.left i+y.right i-2*y.center)/t from congrFun h i)
    cases y
    unfold shift
    simp only [Samples.mk.injEq]
    refine ⟨by ring,by funext i; ring,?_⟩
    funext i
    specialize r i
    dsimp at r
    linarith
  rintro ⟨b,v,rfl⟩
  funext i
  unfold observe shift
  dsimp
  ring

def center (t : ℝ) (z : V) := -(∑ i, t*z i)/37

def lift (t : ℝ) (z : V) : Samples :=
  ⟨center t z,fun i => center t z+t*z i/2,fun i => center t z+t*z i/2⟩

def project (t : ℝ) (x : Samples) := lift t (observe t x)

theorem sectionLaw (t : ℝ) (p : 0 < t) (z : V) : observe t (lift t z) = z := by
  funext i
  simp only [observe,lift]
  field_simp
  ring

theorem twice (t : ℝ) (p : 0 < t) (x : Samples) :
    project t (project t x) = project t x := by
  unfold project
  rw [sectionLaw t p]

def dot (x y : Samples) := x.center*y.center +
  ∑ i, (x.left i*y.left i+x.right i*y.right i)

theorem orthogonal (t : ℝ) (z : V) (b : ℝ) (v : V) :
    dot (lift t z) ⟨b,fun i => b+v i,fun i => b-v i⟩ = 0 := by
  simp only [dot,lift]
  have e (i : Fin 18) :
      (center t z+t*z i/2)*(b+v i)+(center t z+t*z i/2)*(b-v i) =
      2*center t z*b + t*z i*b := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  norm_num [center,Finset.sum_const]
  rw [← Finset.sum_mul]
  ring

theorem factor {Y : Type} (t : ℝ) (p : 0 < t) (D : Samples → Y) :
    (∀ x b v, D (shift x b v) = D x) ↔
    ∃ F : V → Y, ∀ x, D x = F (observe t x) := by
  constructor
  · intro h
    refine ⟨fun z => D (lift t z),?_⟩
    intro x
    obtain ⟨b,v,hv⟩ := (fiber t p x (lift t (observe t x))).mp (sectionLaw t p _).symm
    change D x = D (lift t (observe t x))
    rw [hv,h]
  rintro ⟨F,h⟩ x b v
  rw [h,h,← (fiber t p x (shift x b v)).mpr ⟨b,v,rfl⟩]

theorem least (t : ℝ) (p : 0 < t) (z : V) (y : Samples) (h : observe t y = z) :
    dot (lift t z) (lift t z) ≤ dot y y ∧
    (dot (lift t z) (lift t z) = dot y y ↔ y = lift t z) := by
  obtain ⟨b,v,e⟩ := (fiber t p (lift t z) y).mp ((sectionLaw t p z).trans h.symm)
  let x := lift t z
  have eq : dot y y = dot x x + 2*dot x ⟨b,fun i => b+v i,fun i => b-v i⟩ +
      (37*b^2 + 2*∑ i, v i^2) := by
    rw [e]
    change dot (shift x b v) (shift x b v) = _
    simp only [dot,shift]
    have a (i : Fin 18) : (x.left i+b+v i)*(x.left i+b+v i) +
        (x.right i+b-v i)*(x.right i+b-v i) =
        (x.left i*x.left i+x.right i*x.right i) +
        2*(x.left i*(b+v i)+x.right i*(b-v i)) + (2*b^2+2*v i^2) := by ring
    simp_rw [a]
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    norm_num [Finset.sum_const]
    ring
  rw [show dot x ⟨b,fun i => b+v i,fun i => b-v i⟩ = 0 from orthogonal t z b v] at eq
  have s : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg (fun i _ => by positivity)
  change dot x x ≤ dot y y ∧ (dot x x = dot y y ↔ y = x)
  refine ⟨by nlinarith [sq_nonneg b],?_,fun a => by rw [a]⟩
  intro l
  have hb : b = 0 := by nlinarith
  have hv (i : Fin 18) : v i = 0 := by
    have w := Finset.single_le_sum (f := fun j => v j^2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg b]
  rw [e]
  simp [shift,hb,hv,x]

#print axioms least
#print axioms factor
#print axioms fiber
#print axioms twice
#print axioms orthogonal
end
end NativeSlotOrthogonal
