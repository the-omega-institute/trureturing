/- GID: D5/S3/Combinatorics/Probability/GlobalOrderDefect
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/GlobalOrderDefect
   mirror-E: none(waiver:group-order-observation-abelianization-pairing)
   anchors: []
   utility: none
   digest: Global conjugation telescope forces the actual two-order observation defect to be an alternating additive pairing on the group abelianization. -/
import D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.GlobalOrderDefect

open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A]

def defect (u : G → A) (x y : G) : A :=
  u (x*y)-u x-u y

def OrderRelation (u k : G → A) : Prop :=
  ∀ x y : G, defect u x y = k (x*y)-k (y*x)

variable {u k : G → A}

theorem defect_one_left (h : OrderRelation u k) (x : G) :
    defect u 1 x = 0 := by
  rw [h]
  simp

theorem defect_swap (h : OrderRelation u k) (x y : G) :
    defect u y x = - defect u x y := by
  rw [h y x,h x y]
  abel

theorem defect_self (h : OrderRelation u k) (x : G) :
    defect u x x = 0 := by
  rw [h]
  abel

theorem defect_commute (h : OrderRelation u k) (x y : G) (hc : Commute x y) :
    defect u x y = 0 := by
  rw [h,hc.eq]
  abel

/-- The conjugation differences telescope around a two-step conjugation path.
No class-two or commutativity hypothesis is used. -/
theorem conjugation_telescope (h : OrderRelation u k) (x y a : G) :
    defect u x a + defect u y (y⁻¹*a*x) =
      defect u (x*y) (y⁻¹*a) := by
  rw [h x a,h y (y⁻¹*a*x),h (x*y) (y⁻¹*a)]
  have h1 : y*(y⁻¹*a*x)=a*x := by group
  have h2 : (x*y)*(y⁻¹*a)=x*a := by group
  have h3 : (y⁻¹*a*x)*y=(y⁻¹*a)*(x*y) := by group
  rw [h1,h2,h3]
  abel

/-- Expanding the telescope yields translation of the first argument by arbitrary group elements. -/
theorem defect_translate (h : OrderRelation u k) (x y a : G) :
    defect u (y⁻¹*a) x = defect u a x + defect u x y := by
  have ht := conjugation_telescope h x y a
  have hz : defect u (x*y) (y⁻¹*a) - defect u x a -
      defect u y (y⁻¹*a*x) = 0 := by
    rw [← ht]
    abel
  apply sub_eq_zero.mp
  calc
    _ = defect u (x*y) (y⁻¹*a) - defect u x a -
        defect u y (y⁻¹*a*x) := by
      unfold defect
      have h1 : (x*y)*(y⁻¹*a)=x*a := by group
      have h2 : y*(y⁻¹*a*x)=a*x := by group
      rw [h1,h2]
      abel
    _ = 0 := hz

theorem defect_left_mul (h : OrderRelation u k) (x y z : G) :
    defect u (x*y) z = defect u x z + defect u y z := by
  have hb := defect_translate h z x⁻¹ 1
  simp only [inv_inv,mul_one,defect_one_left h,zero_add] at hb
  have ht := defect_translate h z x⁻¹ y
  rw [inv_inv,← hb] at ht
  rw [ht,add_comm]

theorem defect_right_mul (h : OrderRelation u k) (x y z : G) :
    defect u x (y*z) = defect u x y + defect u x z := by
  rw [defect_swap h (y*z) x,defect_left_mul h]
  rw [defect_swap h x y,defect_swap h x z]
  abel

/-- The first variable is a group homomorphism to the additive target. -/
def leftHom (h : OrderRelation u k) (y : G) : G →* Multiplicative A where
  toFun x := Multiplicative.ofAdd (defect u x y)
  map_one' := by
    change defect u 1 y = 0
    exact defect_one_left h y
  map_mul' x z := by
    change defect u (x*z) y = defect u x y + defect u z y
    exact defect_left_mul h x z y

def leftAb (h : OrderRelation u k) (y : G) :
    Additive (Abelianization G) →+ A :=
  (Abelianization.lift (leftHom h y)).toAdditive

theorem leftAb_eval (h : OrderRelation u k) (x y : G) :
    leftAb h y (Additive.ofMul (Abelianization.of x)) = defect u x y := by
  change Abelianization.lift (leftHom h y) (Abelianization.of x) =
    Multiplicative.ofAdd (defect u x y)
  rw [Abelianization.lift_apply_of]
  rfl

private theorem ab_of_surjective :
    Function.Surjective (fun x : G => Additive.ofMul (Abelianization.of x)) := by
  intro q
  exact QuotientGroup.mk'_surjective (commutator G) q

def rightHom (h : OrderRelation u k) :
    G →* Multiplicative (Additive (Abelianization G) →+ A) where
  toFun y := Multiplicative.ofAdd (leftAb h y)
  map_one' := by
    change leftAb h 1 = 0
    apply AddMonoidHom.ext
    intro q
    obtain ⟨x,rfl⟩ := ab_of_surjective q
    change leftAb h 1 (Additive.ofMul (Abelianization.of x))=0
    rw [leftAb_eval,h]
    simp
  map_mul' y z := by
    change leftAb h (y*z) = leftAb h y + leftAb h z
    apply AddMonoidHom.ext
    intro q
    obtain ⟨x,rfl⟩ := ab_of_surjective q
    change leftAb h (y*z) (Additive.ofMul (Abelianization.of x)) =
      leftAb h y (Additive.ofMul (Abelianization.of x)) +
      leftAb h z (Additive.ofMul (Abelianization.of x))
    simp only [leftAb_eval]
    exact defect_right_mul h x y z

/-- The global two-order defect descends to a genuinely biadditive pairing.
The outer argument is the second group variable. -/
def abelianPairing (h : OrderRelation u k) :
    Additive (Abelianization G) →+ (Additive (Abelianization G) →+ A) :=
  (Abelianization.lift (rightHom h)).toAdditive

theorem abelianPairing_eval (h : OrderRelation u k) (x y : G) :
    abelianPairing h (Additive.ofMul (Abelianization.of y))
      (Additive.ofMul (Abelianization.of x)) = defect u x y := by
  have he : abelianPairing h (Additive.ofMul (Abelianization.of y)) = leftAb h y := by
    change Abelianization.lift (rightHom h) (Abelianization.of y) =
      Multiplicative.ofAdd (leftAb h y)
    rw [Abelianization.lift_apply_of]
    rfl
  rw [he,leftAb_eval]

theorem abelianPairing_alternating (h : OrderRelation u k) (q : Additive (Abelianization G)) :
    abelianPairing h q q = 0 := by
  obtain ⟨x,rfl⟩ := ab_of_surjective q
  rw [abelianPairing_eval,defect_self h]

theorem abelianPairing_commuting (h : OrderRelation u k) (x y : G) (hc : Commute x y) :
    abelianPairing h (Additive.ofMul (Abelianization.of y))
      (Additive.ofMul (Abelianization.of x)) = 0 := by
  rw [abelianPairing_eval,defect_commute h x y hc]

variable [Fintype G] [DecidableEq G]

/-- Specialization to the actual four-slot signed observation's universal residual quotient,
not merely to an abstract relation on candidate moments. -/
theorem actual_order_relation :
    OrderRelation (universalU (G:=G)) universalK := universal_relation

def actualAbelianPairing :
    Additive (Abelianization G) →+
      (Additive (Abelianization G) →+ PairedQuotient G) :=
  abelianPairing actual_order_relation

theorem actualAbelianPairing_eval (x y : G) :
    actualAbelianPairing (Additive.ofMul (Abelianization.of y))
      (Additive.ofMul (Abelianization.of x)) =
      universalK (x*y)-universalK (y*x) := by
  unfold actualAbelianPairing
  rw [abelianPairing_eval,actual_order_relation]

theorem actualAbelianPairing_alternating (q : Additive (Abelianization G)) :
    actualAbelianPairing q q = 0 :=
  abelianPairing_alternating actual_order_relation q

theorem actualAbelianPairing_commuting (x y : G) (hc : Commute x y) :
    actualAbelianPairing (Additive.ofMul (Abelianization.of y))
      (Additive.ofMul (Abelianization.of x)) = 0 :=
  abelianPairing_commuting actual_order_relation x y hc

end
end D5.S3.Combinatorics.Probability.GlobalOrderDefect
