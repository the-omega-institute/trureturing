/- GID: D5/S3/Topology/QuadraticEnhancement
   generality: G
   mirror-B: none(waiver:finite-quadratic-enhancement-infrastructure)
   mirror-E: none(waiver:finite-quadratic-enhancement-infrastructure)
   anchors: [mathlib/module/Mathlib.NumberTheory.LegendreSymbol.AddCharacter]
   utility: none
   digest: Mod-four enhancements have exact absolute marked-response fibers. -/
module

public import D5.S3.Topology.MarkedQuadraticGauss
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
The mod-four enhancement law is the algebraic law of a Pin-minus quadratic
enhancement. Its complex phase uses Mathlib's additive character associated to
the primitive fourth root `Complex.I`. No surface or Pin structure is assumed
to have been constructed by the algebraic interface.
-/

@[expose] public section

namespace D5.S3.Topology.QuadraticEnhancement

open scoped BigOperators
open MarkedQuadraticGauss

abbrev F₂ := ZMod 2
abbrev Z₄ := ZMod 4

/-- The additive embedding of the binary field as the even residues modulo four.
This is an additive homomorphism, not a ring homomorphism. -/
def double : F₂ →+ Z₄ where
  toFun x := 2 * (x.val : Z₄)
  map_zero' := rfl
  map_add' := by decide

private theorem double_injective : Function.Injective double := by decide

private theorem double_eq_zero (x : F₂) : double x = 0 ↔ x = 0 := by decide +revert

private theorem double_one : double 1 = 2 := by decide

private def residue : Z₄ →+* F₂ := ZMod.castHom (by decide : 2 ∣ 4) F₂

private theorem residue_double (a : F₂) : residue (double a) = 0 := by decide +revert

private def evenHalf (x : Z₄) : F₂ := if x = 0 then 0 else 1

private theorem double_evenHalf (x : Z₄) (h : residue x = 0) :
    double (evenHalf x) = x := by decide +revert

private theorem double_double (x : Z₄) (a : F₂)
    (h : x + x + double a = 0) :
    (ZMod.castHom (by decide : 2 ∣ 4) F₂) x = a := by decide +revert

/-- The faithful fourth-root-valued additive character. -/
def quarterChar : AddChar Z₄ ℂ :=
  AddChar.zmodChar 4 Complex.I_pow_four

private theorem quarterChar_eq_one_iff (x : Z₄) : quarterChar x = 1 ↔ x = 0 := by
  exact (AddChar.zmodChar_primitive_of_primitive_root 4
    Complex.isPrimitiveRoot_I).zmod_char_eq_one_iff 4 x

private theorem quarterChar_nonzero (x : Z₄) : quarterChar x ≠ 0 :=
  pow_ne_zero _ Complex.I_ne_zero

variable {H : Type*} [AddCommGroup H] [Module F₂ H]
variable (b : LinearMap.BilinForm F₂ H)

/-- A mod-four quadratic enhancement of a specified binary bilinear form. -/
structure Enhancement where
  value : H → Z₄
  quadratic : ∀ x y, value (x + y) = value x + value y + double (b x y)

instance : CoeFun (Enhancement b) (fun _ => H → Z₄) := ⟨Enhancement.value⟩

namespace Enhancement

variable {b}

@[ext] theorem ext {q r : Enhancement b} (h : ∀ x, q x = r x) : q = r := by
  cases q
  cases r
  congr
  exact funext h

@[simp] theorem zero (q : Enhancement b) : q 0 = 0 := by
  have h := q.quadratic 0 0
  have h' : q 0 + q 0 = q 0 + 0 := by simpa using h.symm
  exact add_left_cancel h'

/-- Reduction of an enhancement modulo two is the diagonal of its pairing. -/
theorem parity (q : Enhancement b) (x : H) :
    (ZMod.castHom (by decide : 2 ∣ 4) F₂) (q x) = b x x := by
  apply double_double
  have h := q.quadratic x x
  rw [ZModModule.add_self, q.zero] at h
  exact h.symm

/-- A linear binary character translates an enhancement without changing its polar form. -/
def twistLinear (q : Enhancement b) (ℓ : H →ₗ[F₂] F₂) : Enhancement b where
  value x := q x + double (ℓ x)
  quadratic x y := by
    rw [q.quadratic, map_add, map_add]
    abel

/-- The twist identified by a vector through the specified pairing. -/
def twist (q : Enhancement b) (t : H) : Enhancement b :=
  q.twistLinear (b t)

@[simp] theorem twist_apply (q : Enhancement b) (t x : H) :
    q.twist t x = q x + double (b t x) := rfl

@[simp] theorem twist_zero (q : Enhancement b) : q.twist 0 = q := by
  ext x
  simp [twist_apply]

private theorem difference_even (q r : Enhancement b) (x : H) :
    residue (r x - q x) = 0 := by
  change (ZMod.castHom (by decide : 2 ∣ 4) F₂) (r x - q x) = 0
  rw [map_sub, r.parity, q.parity, sub_self]

/-- The unique linear binary functional separating two enhancements. -/
def difference (q r : Enhancement b) : H →ₗ[F₂] F₂ where
  toFun x := evenHalf (r x - q x)
  map_add' x y := by
    apply double_injective
    rw [map_add]
    rw [double_evenHalf _ (difference_even q r _),
      double_evenHalf _ (difference_even q r _),
      double_evenHalf _ (difference_even q r _)]
    rw [r.quadratic, q.quadratic]
    abel
  map_smul' c x := by
    rcases (by decide : ∀ c : F₂, c = 0 ∨ c = 1) c with rfl | rfl <;>
      simp [evenHalf, q.zero, r.zero]

theorem difference_spec (q r : Enhancement b) (x : H) :
    double (q.difference r x) = r x - q x :=
  double_evenHalf _ (difference_even q r x)

variable [FiniteDimensional F₂ H]

/-- The unique twisting vector supplied by the nondegenerate pairing. -/
noncomputable def differenceVector (q r : Enhancement b) (hnd : b.Nondegenerate) : H :=
  (b.toDual hnd).symm (q.difference r)

/-- Every enhancement is a pairing twist of any chosen base enhancement. -/
theorem twist_differenceVector (q r : Enhancement b) (hnd : b.Nondegenerate) :
    q.twist (q.differenceVector r hnd) = r := by
  ext x
  rw [twist_apply]
  rw [show b (q.differenceVector r hnd) x = q.difference r x from
    b.apply_toDual_symm_apply (q.difference r) x]
  rw [difference_spec]
  abel

/-- Nondegeneracy makes the vector parametrization of enhancements faithful. -/
theorem twist_injective (q : Enhancement b) (hnd : b.Nondegenerate) :
    Function.Injective q.twist := by
  intro t u he
  apply (b.toDual hnd).injective
  ext x
  have hx := congrArg (fun r : Enhancement b => r x) he
  change q x + double (b t x) = q x + double (b u x) at hx
  exact double_injective (add_left_cancel hx)

end Enhancement

/-- The polar character pairing obtained from the binary pairing. -/
def characterPairing (a : H) : AddChar H ℂ :=
  (quarterChar.compAddMonoidHom double).compAddMonoidHom (b a).toAddMonoidHom

private theorem characterPairing_symm (hs : b.IsSymm) (a x : H) :
    characterPairing b a x = characterPairing b x a := by
  change quarterChar (double (b a x)) = quarterChar (double (b x a))
  rw [hs.eq]

private theorem characterPairing_nondegenerate (hnd : b.Nondegenerate)
    (a : H) (ha : a ≠ 0) : characterPairing b a ≠ 0 := by
  intro he
  apply ha
  apply hnd.1 a
  intro x
  have hx := congrArg (fun χ : AddChar H ℂ => χ x) he
  change quarterChar (double (b a x)) = 1 at hx
  exact (double_eq_zero _).mp ((quarterChar_eq_one_iff _).mp hx)

/-- The linear span of differences from a chosen marked probe. -/
def differenceSpan (P : Set H) (a₀ : H) : Submodule F₂ H :=
  Submodule.span F₂ ((fun a => a + a₀) '' P)

/-- The orthogonal complement of the probe-difference span. -/
def probeKernel (P : Set H) (a₀ : H) : Submodule F₂ H :=
  b.orthogonal (differenceSpan P a₀)

private theorem mem_probeKernel_iff (P : Set H) (a₀ t : H) :
    t ∈ probeKernel b P a₀ ↔ ∀ a ∈ P, b (a + a₀) t = 0 := by
  change (∀ x ∈ differenceSpan P a₀, b x t = 0) ↔ _
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h x hx
    have hle : differenceSpan P a₀ ≤ LinearMap.ker (b.flip t) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact h a ha
    exact hle hx

private theorem mem_orthogonal_span_iff (P : Set H) (t : H) :
    t ∈ b.orthogonal (Submodule.span F₂ P) ↔ ∀ a ∈ P, b a t = 0 := by
  change (∀ x ∈ Submodule.span F₂ P, b x t = 0) ↔ _
  constructor
  · intro h a ha
    exact h a (Submodule.subset_span ha)
  · intro h x hx
    have hle : Submodule.span F₂ P ≤ LinearMap.ker (b.flip t) :=
      Submodule.span_le.mpr h
    exact hle hx

namespace Enhancement

variable {b}

/-- The faithful complex quadratic phase of an enhancement. -/
def phase (q : Enhancement b) : QuadraticPhase (characterPairing b) where
  value x := quarterChar (q x)
  nonzero x := quarterChar_nonzero _
  quadratic x y := by
    change quarterChar (q (x + y)) =
      quarterChar (q x) * quarterChar (q y) * quarterChar (double (b x y))
    rw [q.quadratic, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

private theorem phase_twist (q : Enhancement b) (t : H) :
    (q.twist t).phase = MarkedQuadraticGauss.twist q.phase (characterPairing b t) := by
  have hvalue : (q.twist t).phase.value =
      (MarkedQuadraticGauss.twist q.phase (characterPairing b t)).value := by
    funext x
    change quarterChar (q x + double (b t x)) =
      quarterChar (q x) * quarterChar (double (b t x))
    exact quarterChar.map_add_eq_mul _ _
  have hext {p r : QuadraticPhase (characterPairing b)} (he : p.value = r.value) :
      p = r := by
    cases p
    cases r
    cases he
    rfl
  exact hext hvalue

variable [Fintype H]

/-- The unnormalized marked Gauss response. Equalities coincide with those of
the usual response divided by the common positive square-root cardinality. -/
noncomputable def gaussResponse (q : Enhancement b) (a : H) : ℂ := response q.phase a

/-- The marked response divided by its zero-background response. -/
noncomputable def normalizedGaussResponse (q : Enhancement b) (a : H) : ℂ :=
  normalizedResponse q.phase a

/-- Normalized response ratios have exactly the linear annihilator ambiguity.
There is no additional baseline equation in this comparison. -/
theorem normalized_twist_iff (q : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (t : H) (P : Set H) :
    (∀ a ∈ P, (q.twist t).normalizedGaussResponse a = q.normalizedGaussResponse a) ↔
      t ∈ b.orthogonal (Submodule.span F₂ P) := by
  change (∀ a ∈ P, normalizedResponse (q.twist t).phase a =
    normalizedResponse q.phase a) ↔ _
  rw [phase_twist, MarkedQuadraticGauss.normalized_twist_iff q.phase
    (characterPairing_symm b hs) (characterPairing_nondegenerate b hnd),
    mem_orthogonal_span_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  change quarterChar (double (b t a)) = 1 ↔ b a t = 0
  rw [quarterChar_eq_one_iff, double_eq_zero, hs.eq t a]

/-- Normalized marked responses reconstruct every enhancement exactly when
the probes span the full binary vector space, including the empty/zero-dimensional boundary. -/
theorem normalized_injective_iff [FiniteDimensional F₂ H]
    (q₀ : Enhancement b) (hs : b.IsSymm) (hnd : b.Nondegenerate) (P : Set H) :
    Function.Injective
      (fun q : Enhancement b => fun a : P => q.normalizedGaussResponse a) ↔
        Submodule.span F₂ P = ⊤ := by
  constructor
  · intro hinj
    have hw : b.orthogonal (Submodule.span F₂ P) = ⊥ := by
      apply Submodule.eq_bot_iff.mpr
      intro t ht
      have he : q₀.twist t = q₀.twist 0 := by
        have hq : q₀.twist t = q₀ := by
          apply hinj
          funext a
          exact (normalized_twist_iff q₀ hs hnd t P).mpr ht a a.property
        exact hq.trans q₀.twist_zero.symm
      exact q₀.twist_injective hnd he
    have he := congrArg b.orthogonal hw
    rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hs.isRefl,
      LinearMap.BilinForm.orthogonal_bot] at he
    exact he
  · intro hspan q r hobs
    let t := q.differenceVector r hnd
    have hr : q.twist t = r := q.twist_differenceVector r hnd
    have hobs' : ∀ a ∈ P,
        (q.twist t).normalizedGaussResponse a = q.normalizedGaussResponse a := by
      intro a ha
      rw [hr]
      exact (congrFun hobs ⟨a, ha⟩).symm
    have ht := (normalized_twist_iff q hs hnd t P).mp hobs'
    rw [hspan, LinearMap.BilinForm.orthogonal_top_eq_bot hnd] at ht
    have ht0 : t = 0 := ht
    rw [ht0, q.twist_zero] at hr
    exact hr

/-- Exact absolute-response ambiguity of a binary-pairing twist, retaining
the mod-four baseline condition. The probe set may be empty. -/
theorem absolute_twist_iff (q : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (t : H) (P : Set H) :
    (∀ a ∈ P, (q.twist t).gaussResponse a = q.gaussResponse a) ↔
      ∀ a ∈ P, q t + double (b a t) = 0 := by
  change (∀ a ∈ P, response (q.twist t).phase a = response q.phase a) ↔ _
  rw [phase_twist]
  rw [MarkedQuadraticGauss.absolute_twist_iff q.phase
    (characterPairing_symm b hs) (characterPairing_nondegenerate b hnd)]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  change quarterChar (q t) * quarterChar (double (b a t)) = 1 ↔ _
  rw [← AddChar.map_add_eq_mul, quarterChar_eq_one_iff]

/-- The complete absolute ambiguity fiber: orthogonality to the probe differences
and one remaining mod-four baseline equation. The latter is not discarded. -/
theorem absolute_fiber_iff (q : Enhancement b) (hs : b.IsSymm)
    (hnd : b.Nondegenerate) (t : H) (P : Set H) {a₀ : H} (ha₀ : a₀ ∈ P) :
    (∀ a ∈ P, (q.twist t).gaussResponse a = q.gaussResponse a) ↔
      t ∈ probeKernel b P a₀ ∧ q t + double (b a₀ t) = 0 := by
  rw [absolute_twist_iff q hs hnd t P, mem_probeKernel_iff]
  constructor
  · intro h
    refine ⟨?_, h a₀ ha₀⟩
    intro a ha
    have hb : b a t = b a₀ t :=
      double_injective (add_left_cancel ((h a ha).trans (h a₀ ha₀).symm))
    simp only [map_add, LinearMap.add_apply, hb, ZModModule.add_self]
  · rintro ⟨hk, h₀⟩ a ha
    have hb : b a t = b a₀ t := by
      have he := hk a ha
      simp only [map_add, LinearMap.add_apply] at he
      calc
        b a t = (b a t + b a₀ t) + b a₀ t := by simp [add_assoc, ZModModule.add_self]
        _ = b a₀ t := by rw [he, zero_add]
    rw [hb]
    exact h₀

omit [Fintype H] in
private theorem isotropic_of_baseline (q : Enhancement b) (t a₀ : H)
    (h : q t + double (b a₀ t) = 0) : b t t = 0 := by
  have he := congrArg residue h
  rw [map_add, residue_double, add_zero, map_zero] at he
  exact (q.parity t).symm.trans he

omit [Fintype H] in
private theorem exists_baseline_zero (q : Enhancement b) (hnd : b.Nondegenerate)
    (t : H) (ht : t ≠ 0) (hiso : b t t = 0) (a₀ : H) :
    ∃ r : Enhancement b, r t + double (b a₀ t) = 0 := by
  classical
  have hc : residue (q t + double (b a₀ t)) = 0 := by
    rw [map_add, residue_double, add_zero]
    exact (q.parity t).trans hiso
  have table : ∀ z : Z₄, residue z = 0 → z = 0 ∨ z + 2 = 0 := by decide
  rcases table _ hc with h | h
  · exact ⟨q, h⟩
  · have hu : ∃ u, b u t ≠ 0 := by
      by_contra! hnone
      exact ht (hnd.2 t hnone)
    obtain ⟨u, hu⟩ := hu
    have hu₁ : b u t = 1 := (by decide : ∀ z : F₂, z ≠ 0 → z = 1) _ hu
    refine ⟨q.twist u, ?_⟩
    change q t + double (b u t) + double (b a₀ t) = 0
    rw [hu₁, double_one]
    simpa [add_assoc, add_comm, add_left_comm] using h

/-- For all enhancements, absolute marked responses are injective exactly when
the orthogonal complement of the probe-difference span contains no nonzero
isotropic vector. A base enhancement supplies the nonemptiness hypothesis. -/
theorem absolute_injective_iff [FiniteDimensional F₂ H]
    (q₀ : Enhancement b) (hs : b.IsSymm) (hnd : b.Nondegenerate)
    (P : Set H) {a₀ : H} (ha₀ : a₀ ∈ P) :
    Function.Injective (fun q : Enhancement b => fun a : P => q.gaussResponse a) ↔
      ∀ t ∈ probeKernel b P a₀, b t t = 0 → t = 0 := by
  constructor
  · intro hinj t ht hiso
    by_contra hne
    obtain ⟨q, hq⟩ := exists_baseline_zero q₀ hnd t hne hiso a₀
    have he : q.twist t = q := by
      apply hinj
      funext a
      exact (absolute_fiber_iff q hs hnd t P ha₀).mpr ⟨ht, hq⟩ a a.property
    have ht0 : t = 0 := q.twist_injective hnd (he.trans q.twist_zero.symm)
    exact hne ht0
  · intro hkernel q r hobs
    let t := q.differenceVector r hnd
    have hr : q.twist t = r := q.twist_differenceVector r hnd
    have hobs' : ∀ a ∈ P, (q.twist t).gaussResponse a = q.gaussResponse a := by
      intro a ha
      rw [hr]
      exact (congrFun hobs ⟨a, ha⟩).symm
    obtain ⟨ht, hbase⟩ := (absolute_fiber_iff q hs hnd t P ha₀).mp hobs'
    have ht0 := hkernel t ht (isotropic_of_baseline q t a₀ hbase)
    rw [ht0, q.twist_zero] at hr
    exact hr

end Enhancement

end D5.S3.Topology.QuadraticEnhancement

#check @D5.S3.Topology.MarkedQuadraticGauss.response_mul_phase
#check @D5.S3.Topology.MarkedQuadraticGauss.response_ne_zero
#check @D5.S3.Topology.MarkedQuadraticGauss.normalizedResponse_eq
#check @D5.S3.Topology.MarkedQuadraticGauss.normalized_twist_iff
#check @D5.S3.Topology.MarkedQuadraticGauss.absolute_twist_iff
