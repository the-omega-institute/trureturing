module
import D5.S3.Geometry.FiniteGeometry.TraceOneCyclicDifferenceSet
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace

/-! Exact transient consumer for the prescribed relative extension. -/

noncomputable section
open D5.S3.Geometry.FiniteGeometry
open TraceOneRelativeDifferenceSet TraceOneCyclicDifferenceSet


private theorem trace_count (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] :
    Nat.card (traceOne F E) = Nat.card F ^ (Module.finrank F E - 1) := by
  classical
  let d : traceOne F E ≃ ratioFiber F E 1 := {
    toFun := fun x => ⟨(x.val, x.val), x.property, x.property, by simp⟩
    invFun := fun p => ⟨p.val.1, p.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun p => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact (div_eq_one.mp p.property.2.2).symm }
  rw [Nat.card_congr d, card_ratioFiber]
  simp

private theorem cyclic_count (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E]
    {N : ℕ} (e : Multiplicative (ZMod N) ≃* Eˣ) :
    Nat.card (cyclicSet F E e) = Nat.card F ^ (Module.finrank F E - 1) := by
  let d : ZMod N ≃ Eˣ := {
    toFun := fun i => e (Multiplicative.ofAdd i)
    invFun := fun x => (e.symm x).toAdd
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }
  exact (Nat.card_congr (d.subtypeEquiv
    (p := fun i => i ∈ cyclicSet F E e) (q := fun x => x ∈ traceOne F E)
    (fun _ => Iff.rfl))).trans (trace_count F E)

section
variable (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E]
variable {N : ℕ} (e : Multiplicative (ZMod N) ≃* Eˣ)
private def expEquiv : ZMod N ≃ Eˣ where
  toFun i := e (Multiplicative.ofAdd i)
  invFun x := (e.symm x).toAdd
  left_inv i := by simp
  right_inv x := by simp
private theorem forbidden_count :
    Nat.card {i : ZMod N // ∃ j : ZMod N, (step F E : ZMod N) * j = i} =
      Nat.card F - 1 := by
  let u : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hu : Function.Injective u := Units.map_injective (algebraMap F E).injective
  have hbase (g : Eˣ) : g ∈ u.range ↔ (g : E) ∈ Set.range (algebraMap F E) := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hz
        exact g.ne_zero (by simpa [hz] using hc.symm)
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
  have h := Nat.card_congr ((expEquiv E e).subtypeEquiv
    (p := fun i => ∃ j : ZMod N, (step F E : ZMod N) * j = i)
    (q := fun g => g ∈ u.range) (fun i => by
      exact (forbidden_iff F E e i).symm.trans (hbase _).symm))
  rw [h, ← Nat.card_congr (MonoidHom.ofInjective hu).toEquiv, Nat.card_units]

end

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev F := GaloisField 2 4
abbrev E := FiniteField.Extension F 2 2

private theorem q : Nat.card F = 16 := by
  exact GaloisField.card 2 4 (by decide)
private theorem m : Module.finrank F E = 2 := FiniteField.finrank_extension F 2 2
private theorem c : Nat.card E = 256 := by
  rw [FiniteField.natCard_extension, q]
  norm_num
private theorem cu : Nat.card Eˣ = 255 := by rw [Nat.card_units, c]
private theorem sm : step F E = 17 := by rw [step, q, c]

private def exponent : Multiplicative (ZMod 255) ≃* Eˣ :=
  zmodMulEquivOfGenerator (IsCyclic.exists_generator (α := Eˣ)).choose_spec cu

private def rho : ZMod 255 →+* ZMod 17 := ZMod.castHom (by decide) _
private def pi : ZMod 255 →+* ZMod 85 := ZMod.castHom (by decide) _
private def theta : ZMod 255 →+* ZMod 3 := ZMod.castHom (by decide) _
private def alpha : ZMod 85 →+* ZMod 17 := ZMod.castHom (by decide) _
private def crt : ZMod 255 ≃+ ZMod 85 × ZMod 3 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 85 3)).toAddEquiv

private theorem crt_fst (x : ZMod 255) : (crt x).1 = pi x := by
  let h := ZMod.chineseRemainder (by decide : Nat.Coprime 85 3)
  have he : (RingHom.fst (ZMod 85) (ZMod 3)).comp h.toRingHom = pi :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ZMod 255 →+* ZMod 85 => f x) he

private theorem crt_snd (x : ZMod 255) : (crt x).2 = theta x := by
  let h := ZMod.chineseRemainder (by decide : Nat.Coprime 85 3)
  have he : (RingHom.snd (ZMod 85) (ZMod 3)).comp h.toRingHom = theta :=
    Subsingleton.elim _ _
  exact congrArg (fun f : ZMod 255 →+* ZMod 3 => f x) he

private theorem off_lift (s : ZMod 85) (hs : alpha s ≠ 0) (t : ZMod 3) :
    ¬ ∃ j : ZMod 255, (step F E : ZMod 255) * j = crt.symm (s, t) := by
  rintro ⟨j, hj⟩
  rw [sm] at hj
  have hz := congrArg rho hj
  have hc : rho = alpha.comp pi :=
    (ZMod.castHom_comp (by decide : 17 ∣ 85) (by decide : 85 ∣ 255)).symm
  have hp : pi (crt.symm (s, t)) = s := by
    rw [← crt_fst, crt.apply_symm_apply]
  have hr : rho (crt.symm (s, t)) = alpha s := by rw [hc, RingHom.comp_apply, hp]
  apply hs
  rw [← hr, ← hz]
  simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

example : Nat.card F = 16 ∧ Nat.card E = 256 ∧ Module.finrank F E = 2 ∧
    Nat.card Eˣ = 255 ∧ step F E = 17 := ⟨q, c, m, cu, sm⟩

example : Algebra.trace F E (1 : E) = 0 := by
  have h := Algebra.trace_algebraMap (R := F) (S := E) (1 : F)
  calc
    Algebra.trace F E (1 : E) = (2 : F) := by simpa [m] using h
    _ = 0 := CharP.cast_eq_zero F 2

example : Nat.card (cyclicSet F E exponent) = 16 := by
  rw [cyclic_count, q, m]
  norm_num

open Classical in
example (s : ZMod 255) : Nat.card (differenceFiber F E exponent s) =
    if s = 0 then 16 else if ∃ j : ZMod 255, 17 * j = s then 0 else 1 := by
  rw [card_differenceFiber, q, m, sm]
  norm_num

example : Set.InjOn rho (cyclicSet F E exponent) := by
  have h := reduction_injOn F E exponent sm
  simpa only [rho] using h

example : rho = alpha.comp pi := by
  exact (ZMod.castHom_comp (by decide : 17 ∣ 85) (by decide : 85 ∣ 255)).symm

example : Set.InjOn pi (cyclicSet F E exponent) := by
  intro i hi j hj h
  have hinj : Set.InjOn rho (cyclicSet F E exponent) := by
    have := reduction_injOn F E exponent sm
    simpa only [rho] using this
  apply hinj hi hj
  have hcomp : rho = alpha.comp pi :=
    (ZMod.castHom_comp (by decide : 17 ∣ 85) (by decide : 85 ∣ 255)).symm
  rw [hcomp]
  exact congrArg alpha h

example : Nat.card {i : ZMod 255 // ∃ j : ZMod 255, 17 * j = i} = 15 := by
  have h := forbidden_count F E exponent
  simpa [sm, q] using h

example (x : ZMod 255) : crt x = (pi x, theta x) := Prod.ext (crt_fst x) (crt_snd x)

example (s : ZMod 85) (hs : alpha s ≠ 0) (t : ZMod 3) :
    Nat.card (jointFiber F E exponent crt s t) = 1 := by
  rw [card_jointFiber, card_differenceFiber]
  have hoff := off_lift s hs t
  have hn : crt.symm (s, t) ≠ 0 := by
    intro h
    exact hoff ⟨0, by simp [h]⟩
  rw [ite_eq_right hn, ite_eq_right hoff, q, m]
  norm_num

example (s : ZMod 85) (hs : alpha s ≠ 0) :
    Nat.card (projectionFiber F E exponent crt s) = 3 := by
  rw [card_projectionFiber F E exponent crt s (off_lift s hs), Nat.card_zmod, q, m]
  norm_num

example : ¬ ∃ f : ZMod 85 → ZMod 3, ∀ x, f (pi x) = theta x := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  have h85 := hf 85
  have hp : pi 85 = pi 0 := by decide
  have ht : theta 85 ≠ theta 0 := by decide
  exact ht (h85.symm.trans ((congrArg f hp).trans h0))

#print axioms TraceOneRelativeDifferenceSet.jointTrace_surjective
#print axioms TraceOneRelativeDifferenceSet.card_jointTrace_fiber
#print axioms TraceOneRelativeDifferenceSet.card_ratioFiber
#print axioms TraceOneCyclicDifferenceSet.forbidden_iff
#print axioms TraceOneCyclicDifferenceSet.card_differenceFiber
#print axioms TraceOneCyclicDifferenceSet.reduction_injOn

#print axioms TraceOneCyclicDifferenceSet.step_dvd
#print axioms TraceOneCyclicDifferenceSet.card_jointFiber
#print axioms TraceOneCyclicDifferenceSet.card_projectionFiber

#print axioms trace_count
#print axioms cyclic_count
#print axioms forbidden_count
