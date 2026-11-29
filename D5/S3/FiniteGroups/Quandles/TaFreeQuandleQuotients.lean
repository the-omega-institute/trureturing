/- GID: D5/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Quandles/TaFreeQuandleQuotients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ta’s two nonmedial quandles are quotients of free commutative quandles of finite rank at least four. -/

import D5.S0.Certificates.Quandles.PresentedQuandle
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Quandle

/-! The coordinate quandles D(1) and D(3) are quotients at every finite rank at least four. -/

open scoped Quandles

namespace D5.S3.FiniteGroups.Quandles.TaFreeQuandleQuotients

abbrev C1 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
abbrev C3 := ZMod 3 × ZMod 3 × ZMod 9

private def loop1 (x y : C1) : C1 :=
  (x.1 + y.1 + (x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1) * (x.2.2.2 - y.2.2.2),
    x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private def scale1 (m : ZMod 3) (x : C1) : C1 :=
  (m*x.1, m*x.2.1, m*x.2.2.1, m*x.2.2.2)

def op1 (x y : C1) : C1 := loop1 (scale1 (-1) x) (scale1 (-1) y)

private def loop3 (x y : C3) : C3 :=
  (x.1 + y.1, x.2.1 + y.2.1,
    x.2.2 + y.2.2 + 3 * ((x.1.val : ZMod 9) * (y.2.1.val : ZMod 9) -
      (x.2.1.val : ZMod 9) * (y.1.val : ZMod 9)) * (x.2.2 - y.2.2))

private def scale3 (x : C3) : C3 := (5*x.1, 5*x.2.1, 5*x.2.2)
def op3 (x y : C3) : C3 := loop3 (scale3 x) (scale3 y)

def medial {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z t, op (op x y) (op z t) = op (op x z) (op y t)

private theorem nonmedial1 : ¬ medial op1 := by
  intro h
  have h' := h (0,0,0,0) (0,0,0,1) (0,0,1,0) (0,1,0,0)
  have contra :
      op1 (op1 (0,0,0,0) (0,0,0,1)) (op1 (0,0,1,0) (0,1,0,0)) ≠
        op1 (op1 (0,0,0,0) (0,0,1,0)) (op1 (0,0,0,1) (0,1,0,0)) := by decide
  exact contra h'

private theorem nonmedial3 : ¬ medial op3 := by
  intro h
  have h' := h (0,0,0) (0,0,1) (0,1,0) (1,0,0)
  have contra :
      op3 (op3 (0,0,0) (0,0,1)) (op3 (0,1,0) (1,0,0)) ≠
        op3 (op3 (0,0,0) (0,1,0)) (op3 (0,0,1) (1,0,0)) := by decide
  exact contra h'


private theorem selfDistrib1 (x y z : C1) :
    op1 x (op1 y z) = op1 (op1 x y) (op1 x z) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  rcases z with ⟨i,j,k,l⟩
  simp only [op1, loop1, scale1, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ring_nf
     rw [show (2 : ZMod 3) = -1 by decide]
     ring)

private def rho : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)
private def inj (x : ZMod 3) : ZMod 9 := 3 * (x.val : ZMod 9)

private theorem rhoInj : ∀ x : ZMod 3, rho (inj x) = 0 := by decide
private theorem injAdd : ∀ x y : ZMod 3, inj (x+y) = inj x + inj y := by decide
private theorem injScale : ∀ x : ZMod 3, 5 * inj x = inj (-x) := by decide
private theorem rhoFive : rho 5 = -1 := by decide

private abbrev V3 := ZMod 3 × ZMod 3 × ZMod 3

private def proj (x : C3) : V3 := (x.1, x.2.1, rho x.2.2)
private def pairOp (x y : V3) : V3 := (-(x.1+y.1), -(x.2.1+y.2.1), -(x.2.2+y.2.2))
private def cocycle (x y : V3) : ZMod 3 :=
  -(x.1*y.2.1-x.2.1*y.1)*(x.2.2-y.2.2)

private def model3 (x y : C3) : C3 :=
  (-(x.1+y.1), -(x.2.1+y.2.1), 5*(x.2.2+y.2.2)+inj (cocycle (proj x) (proj y)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Evaluate the explicit operation on pairs of the 81-element carrier.
private theorem model3_matches : ∀ x y, model3 x y = op3 x y := by decide

private theorem proj_model3 (x y : C3) : proj (model3 x y) = pairOp (proj x) (proj y) := by
  simp [proj, model3, pairOp, map_add, map_mul, rhoInj, rhoFive]

private theorem pairDistrib (x y z : V3) : pairOp x (pairOp y z) = pairOp (pairOp x y) (pairOp x z) := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases z with ⟨g,h,i⟩
  simp only [pairOp, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; rw [show (2 : ZMod 3) = -1 by decide]; ring)

private theorem cocycleDistrib (x y z : V3) :
    -cocycle y z + cocycle x (pairOp y z) =
      (-cocycle x y + -cocycle x z) + cocycle (pairOp x y) (pairOp x z) := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  rcases z with ⟨g,h,i⟩
  simp only [pairOp, cocycle]
  ring_nf
  rw [show (2 : ZMod 3) = -1 by decide]
  ring

private theorem selfDistrib3 (x y z : C3) :
    op3 x (op3 y z) = op3 (op3 x y) (op3 x z) := by
  simp only [← model3_matches]
  apply Prod.ext
  · exact congrArg (fun v : V3 => v.1) (pairDistrib (proj x) (proj y) (proj z))
  apply Prod.ext
  · exact congrArg (fun v : V3 => v.2.1) (pairDistrib (proj x) (proj y) (proj z))
  change 5*(x.2.2 + (model3 y z).2.2) + inj (cocycle (proj x) (proj (model3 y z))) =
    5*((model3 x y).2.2 + (model3 x z).2.2) + inj (cocycle (proj (model3 x y)) (proj (model3 x z)))
  rw [proj_model3, proj_model3, proj_model3]
  simp only [model3]
  have hd := congrArg inj (cocycleDistrib (proj x) (proj y) (proj z))
  simp only [injAdd, ← injScale] at hd
  have scalar (a b c : ZMod 9) :
      5*(a+5*(b+c)) = 5*(5*(a+b)+5*(a+c)) := by
    ring_nf
    rw [show (50 : ZMod 9) = 5 by decide]
  rw [← add_assoc]
  calc
    _ = 5*(x.2.2+5*(y.2.2+z.2.2)) +
        (5*inj (cocycle (proj y) (proj z)) + inj (cocycle (proj x) (pairOp (proj y) (proj z)))) := by ring
    _ = _ := by rw [scalar, hd]; ring

private def inv1 (x z : C1) : C1 :=
  let b := -x.2.1-z.2.1
  let c := -x.2.2.1-z.2.2.1
  let d := -x.2.2.2-z.2.2.2
  (-x.1-z.1-(x.2.1*c-x.2.2.1*b)*(x.2.2.2-d), b, c, d)

private def inv3 (x z : C3) : C3 :=
  let a := -x.1-z.1
  let b := -x.2.1-z.2.1
  let correction := inj (cocycle (proj x) (a,b,-rho x.2.2-rho z.2.2))
  (a, b, 2*(z.2.2-correction)-x.2.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Evaluate the explicit operation on pairs of the 81-element carrier.
private theorem inv1_left : ∀ x y, inv1 x (op1 x y) = y := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Evaluate the explicit operation on pairs of the 81-element carrier.
private theorem inv1_right : ∀ x y, op1 x (inv1 x y) = y := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Evaluate the explicit operation on pairs of the 81-element carrier.
private theorem inv3_left : ∀ x y, inv3 x (op3 x y) = y := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Evaluate the explicit operation on pairs of the 81-element carrier.
private theorem inv3_right : ∀ x y, op3 x (inv3 x y) = y := by decide

instance quandle1 : Quandle C1 where
  act := op1
  invAct := inv1
  self_distrib := selfDistrib1 _ _ _
  left_inv := inv1_left
  right_inv := inv1_right
  fix := by
    intro x
    have h : ∀ x : C1, op1 x x = x := by decide
    exact h x

instance quandle3 : Quandle C3 where
  act := op3
  invAct := inv3
  self_distrib := selfDistrib3 _ _ _
  left_inv := inv3_left
  right_inv := inv3_right
  fix := by
    intro x
    have h : ∀ x : C3, op3 x x = x := by decide
    exact h x

private theorem comm1 (x y : C1) : op1 x y = op1 y x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp only [op1, loop1, scale1, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩
private theorem comm3 (x y : C3) : op3 x y = op3 y x := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [op3, loop3, scale3, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

open D5.S0.Certificates.Quandles.PresentedQuandle

universe u v

def commRelation {X : Type u} (s t : Term X) : Prop :=
  ∃ x y, s = .act x y ∧ t = .act y x

abbrev Free (X : Type u) := Carrier (@commRelation X)

def generator {X : Type u} (x : X) : Free X := of commRelation x

private theorem free_comm {X : Type u} (a b : Free X) : a ◃ b = b ◃ a := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  exact relation_eq commRelation ⟨x,y,rfl,rfl⟩

private theorem eval_rel_comm {X : Type u} {Q : Type v} [Quandle Q]
    (hc : ∀ a b : Q, a ◃ b = b ◃ a) (v : X → Q) :
    ∀ x y : Term X, commRelation x y → x.eval v = y.eval v := by
  intro x y h
  rcases h with ⟨a,b,rfl,rfl⟩
  exact hc _ _

private def freeLift {X : Type u} {Q : Type v} [Quandle Q]
    (hc : ∀ a b : Q, a ◃ b = b ◃ a) (v : X → Q) : Free X →◃ Q :=
  lift commRelation v (eval_rel_comm hc v)

private theorem freeLift_generator {X : Type u} {Q : Type v} [Quandle Q]
    (hc : ∀ a b : Q, a ◃ b = b ◃ a) (v : X → Q) (x : X) :
    freeLift hc v (generator x) = v x := rfl

private theorem freeLift_unique {X : Type u} {Q : Type v} [Quandle Q]
    (hc : ∀ a b : Q, a ◃ b = b ◃ a) (v : X → Q) (h : Free X →◃ Q)
    (hh : ∀ x, h (generator x) = v x) :
    h = freeLift hc v :=
  lift_unique commRelation v (eval_rel_comm hc v) h hh

private inductive Term4 where
  | leaf : Fin 4 → Term4
  | node : Term4 → Term4 → Term4
  deriving Inhabited

private def Term4.eval {A : Type} (op : A → A → A) (g : Fin 4 → A) : Term4 → A
  | .leaf i => g i
  | .node l r => op (l.eval op g) (r.eval op g)

private def gens1 : Fin 4 → C1 := fun j =>
  if j = 0 then (0,0,0,0) else if j = 1 then (0,1,0,0)
  else if j = 2 then (0,0,1,0) else (0,0,0,1)

private def gens3 : Fin 4 → C3 := fun j =>
  if j = 0 then (0,0,0) else if j = 1 then (1,0,0)
  else if j = 2 then (0,1,0) else (0,0,1)

private def index1 (x : C1) : Nat := 27*x.1.val + 9*x.2.1.val + 3*x.2.2.1.val + x.2.2.2.val
private def index3 (x : C3) : Nat := 27*x.1.val + 9*x.2.1.val + x.2.2.val

private def words1 : Array Term4 := #[
  .leaf 0,
  .leaf 3,
  .node (.leaf 0) (.leaf 3),
  .leaf 2,
  .node (.leaf 0) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 0) (.leaf 2)),
  .node (.leaf 0) (.leaf 2),
  .node (.leaf 2) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 2) (.leaf 3),
  .leaf 1,
  .node (.leaf 0) (.node (.leaf 1) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 0) (.leaf 1)),
  .node (.leaf 0) (.node (.leaf 1) (.leaf 2)),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)),
  .node (.leaf 3) (.node (.leaf 1) (.leaf 2)),
  .node (.leaf 2) (.node (.leaf 0) (.leaf 1)),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 3) (.node (.leaf 1) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 0) (.leaf 1),
  .node (.leaf 1) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 1) (.leaf 3),
  .node (.leaf 1) (.node (.leaf 0) (.leaf 2)),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 3) (.node (.leaf 2) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 1) (.leaf 2),
  .node (.leaf 0) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 3) (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)))),
  .node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3)))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 1))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 0) (.node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3)),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 2) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 1) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 1) (.node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3)))),
  .node (.leaf 0) (.node (.node (.leaf 1) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 0) (.node (.node (.leaf 1) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 0) (.node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3)))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 0) (.leaf 2))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 1) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 1) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 2) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3)))]

private def words3 : Array Term4 := #[
  .leaf 0,
  .leaf 3,
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 0) (.leaf 3),
  .node (.leaf 0) (.node (.leaf 3) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 0) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 0) (.leaf 3))),
  .leaf 2,
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 1))),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 0) (.leaf 2)),
  .node (.leaf 2) (.node (.leaf 3) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 0) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 0) (.leaf 2),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 3) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.leaf 3),
  .node (.leaf 0) (.node (.leaf 3) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .leaf 1,
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 1) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 0) (.leaf 1)),
  .node (.leaf 1) (.node (.leaf 3) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 0) (.node (.leaf 1) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.leaf 0) (.node (.leaf 1) (.leaf 2)),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3)),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 3) (.node (.leaf 1) (.leaf 2)),
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)),
  .node (.leaf 1) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 0) (.leaf 1)),
  .node (.leaf 3) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 1) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 2) (.node (.leaf 1) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 3) (.node (.leaf 2) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 1) (.node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 0) (.leaf 1),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 3) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.leaf 3),
  .node (.leaf 0) (.node (.leaf 3) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.node (.leaf 0) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.node (.leaf 0) (.leaf 2)),
  .node (.leaf 1) (.node (.leaf 2) (.leaf 3)),
  .node (.leaf 0) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 1) (.node (.leaf 2) (.node (.leaf 0) (.leaf 3))),
  .node (.node (.leaf 0) (.leaf 2)) (.node (.leaf 3) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 2) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 2) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 1) (.leaf 2),
  .node (.leaf 2) (.node (.leaf 3) (.node (.leaf 0) (.leaf 1))),
  .node (.leaf 1) (.node (.leaf 0) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 3) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 1) (.node (.leaf 3) (.node (.leaf 0) (.leaf 2))),
  .node (.leaf 2) (.node (.leaf 0) (.node (.leaf 1) (.leaf 3))),
  .node (.leaf 1) (.node (.leaf 3) (.node (.leaf 2) (.leaf 3))),
  .node (.leaf 0) (.node (.leaf 3) (.node (.leaf 1) (.leaf 2))),
  .node (.leaf 0) (.node (.node (.leaf 0) (.leaf 3)) (.node (.leaf 1) (.leaf 2)))]

private theorem generated1 : ∀ x : C1, (words1[index1 x]!).eval op1 gens1 = x := by decide
private theorem generated3 : ∀ x : C3, (words3[index3 x]!).eval op3 gens3 = x := by decide
private noncomputable def picked {X : Type} [Fintype X] (h : 4 ≤ Fintype.card X) : Fin 4 ↪ X where
  toFun i := (Fintype.equivFin X).symm (Fin.castLE h i)
  inj' := by
    intro a b hab
    have hcast : Fin.castLE h a = Fin.castLE h b := (Fintype.equivFin X).symm.injective hab
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card X) => k.val) hcast)

private theorem freeLift_surj_of_terms {X Q : Type} [Fintype X] [Quandle Q]
    (h : 4 ≤ Fintype.card X) (hc : ∀ a b : Q, a ◃ b = b ◃ a)
    (g : Fin 4 → Q) (gen : ∀ q : Q, ∃ t : Term4, t.eval Shelf.act g = q) :
    ∃ f : Free X →◃ Q, Function.Surjective f := by
  let e := picked (X := X) h
  let assignment := Function.extend e g (fun _ => g 0)
  let f := freeLift hc assignment
  refine ⟨f, ?_⟩
  have mapword (t : Term4) : f (t.eval Shelf.act (fun i => generator (e i))) = t.eval Shelf.act g := by
    induction t with
    | leaf i =>
      change f (generator (e i)) = g i
      exact (freeLift_generator hc assignment (e i)).trans (e.injective.extend_apply g _ i)
    | node a b ha hb =>
      change f (a.eval Shelf.act (fun i => generator (e i)) ◃ b.eval Shelf.act (fun i => generator (e i))) = _
      rw [f.map_act, ha, hb]
      rfl
  intro q
  obtain ⟨word, hw⟩ := gen q
  exact ⟨_, (mapword word).trans hw⟩

/-- Universal property of the free commutative quandle on the given generators. -/
def IsFreeCommutative (X : Type) (F : Type) [Quandle F] (of : X → F) : Prop :=
  (∀ x y : F, x ◃ y = y ◃ x) ∧
  ∀ (Q : Type) [Quandle Q], (∀ x y : Q, x ◃ y = y ◃ x) →
    ∀ v : X → Q, ∃! h : F →◃ Q, ∀ x, h (of x) = v x

private theorem free_isFree (X : Type) : IsFreeCommutative X (Free X) generator := by
  refine ⟨free_comm, ?_⟩
  intro Q inst hc v
  exact ⟨freeLift hc v, freeLift_generator hc v, fun h hh => freeLift_unique hc v h hh⟩

/-- The two named nonmedial quandles are quotients for every finite rank at least four. -/
theorem result (X : Type) [Fintype X] (h : 4 ≤ Fintype.card X) :
    IsFreeCommutative X (Free X) generator ∧ ¬ medial op1 ∧ ¬ medial op3 ∧
    (∃ f : Free X →◃ C1, Function.Surjective f) ∧
    (∃ f : Free X →◃ C3, Function.Surjective f) :=
  ⟨free_isFree X, nonmedial1, nonmedial3,
   freeLift_surj_of_terms h comm1 gens1 (fun x => ⟨_, generated1 x⟩),
   freeLift_surj_of_terms h comm3 gens3 (fun x => ⟨_, generated3 x⟩)⟩

end D5.S3.FiniteGroups.Quandles.TaFreeQuandleQuotients
