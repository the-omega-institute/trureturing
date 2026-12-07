/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralResidualMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralResidualMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: After removing specified ports, the internal matching sum factors by clause even for rectangular remaining blocks. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralSourceMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching
open Finset
open ThreeLiteralSourceMatrix
open scoped Classical
set_option autoImplicit false
variable {C R B : Type*} [Fintype C] [Fintype R] [Fintype B]
abbrev Fiber {A : Type*} (f : A → B) (b : B) := {a : A // f a = b}

/-- A tag-preserving global bijection is exactly a family of bijections on the fibers. -/
def fiberIso (f : C → B) (g : R → B) :
    (∀ b, Fiber f b ≃ Fiber g b) ≃ {e : C ≃ R // ∀ c, g (e c) = f c} where
  toFun es := ⟨Equiv.ofFiberEquiv es,Equiv.ofFiberEquiv_map es⟩
  invFun e b := e.val.subtypeEquiv (fun a => by rw [e.property a])
  left_inv es := by
    funext b
    ext a
    obtain ⟨a,rfl⟩ := a
    rfl
  right_inv e := by apply Subtype.ext; ext; rfl

/-- The empty sum over bijections makes rectangular blocks of unequal size contribute zero. -/
noncomputable def matching [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) := ∑ e : C ≃ R, ∏ c, A (e c) c

theorem factor [DecidableEq B] [DecidableEq R] [DecidableEq C] (f : C → B) (g : R → B) (A : R → C → ℤ)
    (off : ∀ r c, g r ≠ f c → A r c = 0) :
    matching A = ∏ b : B, matching (fun (r : Fiber g b) (c : Fiber f b) => A r.val c.val) := by
  classical
  let ok (e : C ≃ R) := ∀ c, g (e c) = f c
  let w (e : C ≃ R) := ∏ c, A (e c) c
  have restrict (e : C ≃ R) : w e = if ok e then w e else 0 := by
    by_cases h : ok e
    · simp [h]
    · obtain ⟨c,hc⟩ := not_forall.mp h
      simp only [ite_eq_right h]
      exact prod_eq_zero (mem_univ c) (off _ _ hc)
  calc
    matching A = ∑ e : C ≃ R, if ok e then w e else 0 := sum_congr rfl fun e _ => restrict e
    _ = ∑ e : {e : C ≃ R // ok e}, w e.val := by
      rw [← sum_filter, sum_subtype (p := ok) (F := inferInstance) _ (fun _ => by simp)]
    _ = ∑ es : ∀ b, Fiber f b ≃ Fiber g b, w (Equiv.ofFiberEquiv es) :=
      ((fiberIso f g).sum_comp (fun e => w e.val)).symm
    _ = ∏ b : B, matching (fun (r : Fiber g b) (c : Fiber f b) => A r.val c.val) := by
      unfold matching
      rw [Fintype.prod_sum (fun b (e : Fiber f b ≃ Fiber g b) => ∏ c : Fiber f b, A (e c).val c.val)]
      apply sum_congr rfl
      intro es _
      unfold w
      rw [← (Equiv.sigmaFiberEquiv f).prod_comp, Fintype.prod_sigma]
      apply prod_congr rfl
      intro b _
      apply prod_congr rfl
      rintro ⟨c,rfl⟩ _
      rfl

theorem matching_card_ne [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (h : Fintype.card C ≠ Fintype.card R) : matching A = 0 := by
  let : IsEmpty (C ≃ R) := ⟨fun e => h (Fintype.card_congr e)⟩
  simp [matching]

variable {n m : ℕ}

/-- Variable vertices have no internal edges. Each clause keeps its own block. -/
def owner : Vertex n m → Option (Fin m)
  | .inl _ => none
  | .inr (c,_) => some c

/-- Arbitrary and independently chosen sets of rows and columns survive deletion. -/
theorem residual_factor (rows cols : Finset (Vertex n m)) :
    matching (fun (r : rows) (c : cols) => internal r.val c.val) =
      ∏ b : Option (Fin m), matching
        (fun (r : Fiber (fun i : rows => owner i.val) b)
             (c : Fiber (fun j : cols => owner j.val) b) => internal r.val.val c.val.val) := by
  apply factor (fun j : cols => owner j.val) (fun i : rows => owner i.val)
  rintro ⟨r,_⟩ ⟨c,_⟩ h
  cases r with
  | inl _ => cases c <;> rfl
  | inr i =>
    cases c with
    | inl _ => rfl
    | inr j =>
      change (if i.1 = j.1 then _ else 0) = 0
      exact ite_eq_right (fun eq => h (congrArg some eq))

end D5.S3.Geometry.AngularReadouts.ThreeLiteralResidualMatching
