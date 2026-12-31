/- GID: D5/S3/Quantum/Foundation/Tiling/TilingQuarterCharacters
   generality: G
   mirror-B: D5/B/S3/Quantum/Foundation/Tiling/TilingQuarterCharacters
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Explicit exhaustive dual characters of finite products of fourth and second roots of unity. -/

import D5.S3.Quantum.Foundation.Tiling.TilingProductBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators ComplexConjugate
namespace D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters
open D5.S3.Quantum.Foundation.Tiling.TilingProductBasis
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

/-- A full-cardinality injective character enumeration is automatically complete.
This supplies the dual equivalence from explicit finite-coordinate characters
without relying on a separate presentation of finite abelian groups. -/
theorem complete_character_family_surjective
    (c : I → AddChar G ℂ) (hc : Function.Injective c)
    (hcard : Fintype.card I = Fintype.card G) :
    Function.Surjective c := by
  classical
  have hG : Nonempty G := ⟨0⟩
  have hz (χ ψ : AddChar G ℂ) (h : χ ≠ ψ) :
      inner ℂ (restriction id χ) (restriction id ψ) = 0 := by
    rw [inner_restriction]
    change (scale G * scale G) * (∑ x, (χ⁻¹ * ψ) x) = 0
    rw [AddChar.sum_eq_ite]
    have hn : χ⁻¹ * ψ ≠ (0 : AddChar G ℂ) := by
      intro he
      rw [← AddChar.one_eq_zero] at he
      have he' := congrArg (fun z => χ * z) he
      simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at he'
      exact h he'.symm
    rw [ite_eq_right hn, mul_zero]
  have hon : Orthonormal ℂ (fun i => restriction id (c i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, restriction_unit]
    · rw [ite_eq_right hij, hz _ _ (fun h => hij (hc h))]
  have hrestr : Orthonormal ℂ (Set.univ.domRestrict (fun i => restriction id (c i))) :=
    hon.comp Subtype.val Subtype.val_injective
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ G) = Fintype.card I := by
    rw [finrank_euclideanSpace, hcard]
  obtain ⟨b, hb⟩ := hrestr.exists_orthonormalBasis_extension_of_card_eq hdim
  intro ψ
  by_contra! hn
  have hinner (i : I) : inner ℂ (b i) (restriction id ψ) = 0 := by
    rw [hb i (Set.mem_univ i), hz _ _ (hn i)]
  have hself := b.sum_inner_mul_inner (restriction id ψ) (restriction id ψ)
  simp only [hinner, mul_zero, Finset.sum_const_zero, restriction_unit] at hself
  exact zero_ne_one hself


abbrev Carrier (n m : ℕ) := (Fin n → ZMod 4) × (Fin m → ZMod 2)

def quarter (x : ZMod 4) : ℂ :=
  if x.val = 0 then 1 else if x.val = 1 then Complex.I else if x.val = 2 then -1 else -Complex.I

theorem quarter_add (x y : ZMod 4) : quarter (x + y) = quarter x * quarter y := by
  fin_cases x <;> fin_cases y <;> simp (config := {decide := true}) [quarter, Complex.I_mul_I]

theorem quarter_injective : Function.Injective quarter := by
  intro x y h
  fin_cases x <;> fin_cases y
  all_goals first
    | rfl
    | have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp (config := {decide := true}) [quarter] at hr hi
      try norm_num at *

def double (x : ZMod 2) : ZMod 4 := if x.val = 0 then 0 else 2

theorem double_add (x y : ZMod 2) : double (x + y) = double x + double y := by
  fin_cases x <;> fin_cases y <;> decide

theorem double_injective : Function.Injective double := by
  intro x y h
  fin_cases x <;> fin_cases y
  all_goals first
    | rfl
    | simp (config := {decide := true}) at h

def phase {n m : ℕ} (x y : Carrier n m) : ZMod 4 :=
  (∑ i, x.1 i * y.1 i) + ∑ j, double (x.2 j * y.2 j)

theorem double_ite (p : Prop) [Decidable p] (x : ZMod 2) :
    double (if p then x else 0) = if p then double x else 0 := by
  split_ifs <;> simp [double]

theorem phase_comm {n m : ℕ} (x y : Carrier n m) : phase x y = phase y x := by
  simp only [phase, mul_comm]

theorem phase_add_right {n m : ℕ} (x y z : Carrier n m) :
    phase x (y + z) = phase x y + phase x z := by
  simp only [phase, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, double_add,
    Finset.sum_add_distrib]
  abel

theorem phase_add_left {n m : ℕ} (x y z : Carrier n m) :
    phase (x + y) z = phase x z + phase y z := by
  rw [phase_comm (x+y), phase_add_right, phase_comm z x, phase_comm z y]

def char {n m : ℕ} (x : Carrier n m) : AddChar (Carrier n m) ℂ where
  toFun y := quarter (phase x y)
  map_zero_eq_one' := by simp [phase, double, quarter]
  map_add_eq_mul' y z := by rw [phase_add_right, quarter_add]

theorem char_add {n m : ℕ} (x y : Carrier n m) : char (x + y) = char x * char y := by
  ext z
  change quarter (phase (x+y) z) = quarter (phase x z) * quarter (phase y z)
  rw [phase_add_left, quarter_add]

theorem char_injective {n m : ℕ} : Function.Injective (char : Carrier n m → _) := by
  classical
  intro x y h
  have hp : ∀ z : Carrier n m, phase x z = phase y z := by
    intro z
    exact quarter_injective (congrArg (fun χ : AddChar (Carrier n m) ℂ => χ z) h)
  apply Prod.ext
  · funext i
    have he := hp (Pi.single i 1, 0)
    simpa [phase, double, Pi.single_apply, mul_ite, Finset.sum_ite_eq', Pi.zero_apply] using he
  · funext j
    have he := hp (0, Pi.single j 1)
    apply double_injective
    simpa [phase, Pi.single_apply, mul_ite, double_ite, Finset.sum_ite_eq', Pi.zero_apply,
      show double 0 = 0 by rfl] using he

def dualEquiv (n m : ℕ) : Carrier n m ≃ AddChar (Carrier n m) ℂ :=
  Equiv.ofBijective char ⟨char_injective, complete_character_family_surjective char char_injective rfl⟩

end D5.S3.Quantum.Foundation.Tiling.TilingQuarterCharacters
