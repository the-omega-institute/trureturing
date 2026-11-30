/- GID: D5/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Characters/ThetaTorsionInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite two-torsion interpolation for the genus-two theta quadrics. -/

import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite two-torsion interpolation

The signed translations of four coordinates diagonalize on the even theta
quadrics. Their sixteen quadratic samples determine the weighted coefficients
over a characteristic-zero field, including on the vanishing locus of a quadric.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.VertexAlgebra.ThetaTorsionInterpolation

abbrev Label := ZMod 2 × ZMod 2
abbrev Characteristic := Label × Label

def dot (a b : Label) : ZMod 2 :=
  a.1 * b.1 + a.2 * b.2

abbrev EvenCharacteristic := {c : Characteristic // dot c.1 c.2 = 0}

theorem even_card : Fintype.card EvenCharacteristic = 10 := by decide

variable {K : Type*} [Field K]

def sign (u : ZMod 2) : K := (-1) ^ u.val

/-- The signed shift of the four coordinates by the two-torsion label `t`. -/
def translate (t : Characteristic) (x : Label → K) (s : Label) : K :=
  sign (dot s t.2) * x (s + t.1)

/-- The quadratic expression of characteristic `c = (a,b)`. -/
def quad (c : Characteristic) (x : Label → K) : K :=
  ∑ s : Label, sign (dot s c.2) * x s * x (s + c.1)

private def pairing (c t : Characteristic) : ZMod 2 :=
  dot c.1 t.2 + dot c.2 t.1

def phase (c t : Characteristic) : K :=
  sign (pairing c t)

/-- Samples are evaluations of the same weighted sum on the sixteen signed shifts. -/
def samples (x : Label → K) (w : EvenCharacteristic → K) (t : Characteristic) : K :=
  ∑ c : EvenCharacteristic, w c * quad c.val (translate t x)

private theorem dot_add_left (a b d : Label) : dot (a + b) d = dot a d + dot b d := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

private theorem dot_comm (a b : Label) : dot a b = dot b a := by
  simp [dot, mul_comm]

private theorem pairing_add_left (c r t : Characteristic) :
    pairing (c + r) t = pairing c t + pairing r t := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, dot_add_left]
  ac_rfl

private theorem pairing_comm (c t : Characteristic) : pairing c t = pairing t c := by
  unfold pairing
  rw [dot_comm c.1 t.2, dot_comm c.2 t.1, add_comm]

private theorem bit_cases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide

private theorem sign_zero : sign (K := K) 0 = 1 := by simp [sign]

private theorem sign_one : sign (K := K) 1 = -1 := by simp [sign, ZMod.val_one]

private theorem sign_add (u v : ZMod 2) :
    sign (K := K) (u + v) = sign u * sign v := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide, sign_zero, sign_one]

private theorem label_add_self : ∀ a : Label, a + a = 0 := by decide

/-- Translation of the summation variable by `a` interchanges the two factors. -/
theorem quad_odd_zero [CharZero K] (c : Characteristic) (x : Label → K)
    (hc : dot c.1 c.2 = 1) : quad c x = 0 := by
  have h : quad c x = sign (dot c.1 c.2) * quad c x := calc
    quad c x = ∑ s : Label, sign (dot (s + c.1) c.2) * x (s + c.1) * x ((s + c.1) + c.1) :=
      (Fintype.sum_equiv (Equiv.addRight c.1) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [quad, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [add_assoc, label_add_self, add_zero, dot_add_left, sign_add]
      ring
  rw [hc, sign_one] at h
  exact eq_zero_of_mul_eq_self_left (by norm_num) h.symm

/-- The signed shifts act on each quadric by its two-torsion character. -/
theorem quad_translate (c t : Characteristic) (x : Label → K) :
    quad c (translate t x) = phase c t * quad c x := by
  calc
    quad c (translate t x) = ∑ s : Label, phase c t *
        (sign (dot (s + t.1) c.2) * x (s + t.1) * x ((s + t.1) + c.1)) := by
      unfold quad translate
      refine Finset.sum_congr rfl ?_
      intro s _
      have hsign : sign (K := K) (dot s t.2) * sign (dot (s + c.1) t.2) =
          sign (dot c.1 t.2) := by
        rw [dot_add_left, ← sign_add, ← add_assoc, ZModModule.add_self, zero_add]
      calc
        _ = (sign (dot s t.2) * sign (dot (s + c.1) t.2)) *
            (sign (dot s c.2) * x (s + t.1) * x ((s + c.1) + t.1)) := by ring
        _ = _ := by
          rw [hsign, add_right_comm s c.1 t.1, dot_add_left, phase, pairing,
            sign_add (dot c.1 t.2) (dot c.2 t.1),
            sign_add (dot s c.2) (dot t.1 c.2), dot_comm t.1 c.2]
          have hself : sign (K := K) (dot c.2 t.1) * sign (dot c.2 t.1) = 1 := by
            rw [← sign_add, ZModModule.add_self, sign_zero]
          symm
          calc
            _ = (sign (dot c.2 t.1) * sign (dot c.2 t.1)) *
                (sign (dot c.1 t.2) * (sign (dot s c.2) *
                  x (s + t.1) * x ((s + t.1) + c.1))) := by ring
            _ = _ := by rw [hself, one_mul]
    _ = _ := by
      rw [quad, ← Finset.mul_sum]
      exact congrArg (phase c t * ·) (Fintype.sum_equiv (Equiv.addRight t.1) _
        (fun s => sign (dot s c.2) * x s * x (s + c.1)) (fun _ => rfl))

private def phaseChar (c : Characteristic) : AddChar Characteristic K where
  toFun := phase c
  map_zero_eq_one' := by simp [phase, pairing, dot, sign_zero]
  map_add_eq_mul' t r := by
    change sign (K := K) (pairing c (t + r)) =
      sign (pairing c t) * sign (pairing c r)
    rw [pairing_comm c (t + r), pairing_add_left, pairing_comm t c, pairing_comm r c, sign_add]

private theorem pairing_separates :
    ∀ c : Characteristic, c ≠ 0 → ∃ t : Characteristic, pairing c t = 1 := by decide

private theorem phaseChar_eq_zero_iff [CharZero K] (c : Characteristic) :
    phaseChar (K := K) c = 0 ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨t, ht⟩ := pairing_separates c hc
    have hval : sign (K := K) (pairing c t) = 1 :=
      congrArg (fun ψ : AddChar Characteristic K => ψ t) h
    rw [ht, sign_one] at hval
    exact (by norm_num : (-1 : K) ≠ 1) hval
  · rintro rfl
    ext t
    change sign (K := K) (pairing 0 t) = 1
    simp [pairing, dot, sign_zero]

private theorem phase_cancellation [CharZero K] (c r : Characteristic) :
    ∑ t : Characteristic, phase (K := K) c t * phase r t =
      if c = r then 16 else 0 := by
  classical
  have hadd : ∀ c r : Characteristic, c + r = 0 ↔ c = r := by decide
  have hcard : Fintype.card Characteristic = 16 := by decide
  simp_rw [phase, ← sign_add, ← pairing_add_left]
  change (∑ t : Characteristic, phaseChar (K := K) (c + r) t) =
    if c = r then 16 else 0
  rw [AddChar.sum_eq_ite]
  simp [phaseChar_eq_zero_iff, hadd, hcard]

variable [CharZero K]

/-- The character-weighted sample sum gives the diagonal equation at every point. -/
theorem sample_sum (x : Label → K) (w : EvenCharacteristic → K) (c : EvenCharacteristic) :
    (∑ t : Characteristic, phase c.val t * samples x w t) = 16 * (w c * quad c.val x) := by
  classical
  calc
    _ = ∑ t : Characteristic, ∑ r : EvenCharacteristic,
        (phase c.val t * phase r.val t) * (w r * quad r.val x) := by
      simp only [samples, Finset.mul_sum, quad_translate]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun r _ => ?_))
      ring
    _ = ∑ r : EvenCharacteristic,
        (if c.val = r.val then 16 else 0) * (w r * quad r.val x) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, phase_cancellation]
    _ = _ := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro r _ hr
        simp [show c.val ≠ r.val from fun h => hr (Subtype.ext h.symm)]
      · simp

/-- Averaging recovers the coefficient times the quadric, even when the quadric vanishes. -/
theorem sample_average (x : Label → K) (w : EvenCharacteristic → K) (c : EvenCharacteristic) :
    (∑ t : Characteristic, phase c.val t * samples x w t) / 16 = w c * quad c.val x := by
  apply (div_eq_iff (by norm_num : (16 : K) ≠ 0)).2
  rw [sample_sum, mul_comm]

/-- At a nonvanishing even quadric, the averaged sample recovers its coefficient. -/
theorem recover_coefficient (x : Label → K) (w : EvenCharacteristic → K)
    (c : EvenCharacteristic) (hc : quad c.val x ≠ 0) :
    ((∑ t : Characteristic, phase c.val t * samples x w t) / 16) / quad c.val x = w c := by
  exact (div_eq_iff hc).2 (sample_average x w c)

/-- The sampling map has full column rank exactly off the union of the ten quadric zeros. -/
theorem samples_injective_iff (x : Label → K) :
    Function.Injective (samples x) ↔ ∀ c : EvenCharacteristic, quad c.val x ≠ 0 := by
  classical
  constructor
  · intro hinj c hc
    let w : EvenCharacteristic → K := fun r => if r = c then 1 else 0
    have hz : samples x w = samples x (fun _ => 0) := by
      funext t
      simp only [samples, quad_translate, zero_mul, Finset.sum_const_zero]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : r = c
      · subst r
        simp [w, hc]
      · simp [w, hr]
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [w] using congrFun (hinj hz) c)
  · intro h u v huv
    funext c
    rw [← recover_coefficient x u c (h c), huv, recover_coefficient x v c (h c)]

end D5.S3.VertexAlgebra.ThetaTorsionInterpolation
