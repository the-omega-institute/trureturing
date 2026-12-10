/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATVerifierEmitterBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATVerifierEmitterBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent every natural-coefficient coin polynomial, the all-input verifier clock, the tape window and the count of surplus tableau names as fixed numeric expressions in the input length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCalibrationEmitterTime
import D5.S0.Computability.BinaryMachine.CookLevinEmitter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierEmitterBounds
open Complexity StackTableauEmitter
open KleinOctantSATParsimoniousVerifier (steps width)
open KleinOctantSATVerifierMajorityFile (atomCount)
set_option autoImplicit false
abbrev Expr := NumExpr 1

theorem polynomial_expr (p : Polynomial ℕ) : ∃ z : Expr,∀ n,z.eval (fun _ => n)=p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨.add a b,fun n => by simp [NumExpr.eval,ha,hb]⟩
  | monomial j v =>
    exact ⟨.mul (.const v) (CookLevinEmitter.powerExpr (.var 0) j),fun n => by
      simp [NumExpr.eval,Polynomial.eval_monomial]⟩

def prefixSize : Expr := .add (.mul (.const 2) (.var 0)) (.const 1)
def time (c e : ℕ) (z : Expr) : Expr :=
  .mul (.const c) (CookLevinEmitter.powerExpr (.add (.add prefixSize z) (.const 1)) e)
def window (c e : ℕ) (z : Expr) : Expr :=
  .add (.add (.add prefixSize z) (.mul (.const 2) (time c e z))) (.const 1)
def excess (M : Machine) (c e : ℕ) (z : Expr) : Expr :=
  .sub (.mul (.mul (.add (time c e z) (.const 1))
    (.add (.mul (.const 2) (window c e z)) (.const 1))) (.const (M.states+4))) z

@[simp] theorem eval_time (c e : ℕ) (z : Expr) (x : Word) :
    (time c e z).eval (fun _ => x.length)=steps c e x (z.eval fun _ => x.length) := by
  simp [time,prefixSize,NumExpr.eval,steps,powerBound_eq]

@[simp] theorem eval_window (c e : ℕ) (z : Expr) (x : Word) :
    (window c e z).eval (fun _ => x.length)=width c e x (z.eval fun _ => x.length) := by
  simp [window,prefixSize,NumExpr.eval,width]

@[simp] theorem eval_excess (M : Machine) (c e : ℕ) (z : Expr) (x : Word) :
    (excess M c e z).eval (fun _ => x.length)=
      atomCount M c e x (z.eval fun _ => x.length)-(z.eval fun _ => x.length) := by
  simp [excess,NumExpr.eval,atomCount]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATVerifierEmitterBounds
