/- GID: D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cubic recurrence produces a perfect cyclic difference set exactly when its root class generates the scalar quotient. -/

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact coefficient classification for Alexeev–Mixon Construction 15

The recurrence is represented by its companion operator on triples. Its zero periods
are exactly the scalar-return times, and a perfect difference set forces the first
positive return to have length `q² + q + 1`. A base-field root would normalize the
projective orbit into an affine plane of cardinality `q²`.

For the irreducible cubic, the powers of the distinguished root identify the scalar
returns with powers of its multiplicative quotient class. Conversely, a full
projective orbit meets the two zero conditions for any nonzero shift in one point.

The count uses the bijection between lifts of quotient generators and successful
triples equipped with an identification of their root field with a fixed cubic
extension. There are three such identifications per triple.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Geometry.FiniteGeometry.AlexeevMixonConstruction15

open Polynomial

variable {F : Type*} [Field F]

private def companion (a₁ a₂ a₃ : F) : Module.End F (F × F × F) where
  toFun z := (z.2.1, z.2.2, a₃ * z.1 + a₂ * z.2.1 + a₁ * z.2.2)
  map_add' z w := by
    rcases z with ⟨x,y,z⟩
    rcases w with ⟨u,v,w⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and]
    ring
  map_smul' c z := by
    rcases z with ⟨x,y,z⟩
    simp only [RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, true_and]
    ring

private def initial : F × F × F := (0, 0, 1)

private def state (a₁ a₂ a₃ : F) (n : ℕ) : F × F × F :=
  (companion a₁ a₂ a₃ ^ n) initial

def seq (a₁ a₂ a₃ : F) (n : ℕ) : F := (state a₁ a₂ a₃ n).1

variable (a₁ a₂ a₃ : F)

private theorem state_succ (n : ℕ) :
    state a₁ a₂ a₃ (n + 1) = companion a₁ a₂ a₃ (state a₁ a₂ a₃ n) := by
  rw [state, pow_succ', Module.End.mul_apply]
  rfl

private theorem state_eq (n : ℕ) :
    state a₁ a₂ a₃ n = (seq a₁ a₂ a₃ n, seq a₁ a₂ a₃ (n + 1), seq a₁ a₂ a₃ (n + 2)) := by
  simp only [seq, show n + 2 = n + 1 + 1 by omega, state_succ, companion]
  rfl

@[simp] private theorem seq_zero : seq a₁ a₂ a₃ 0 = 0 := rfl

@[simp] private theorem seq_one : seq a₁ a₂ a₃ 1 = 0 := rfl

@[simp] private theorem seq_two : seq a₁ a₂ a₃ 2 = 1 := rfl

def ZeroPeriod (v : ℕ) : Prop :=
  ∀ n, seq a₁ a₂ a₃ (n + v) = 0 ↔ seq a₁ a₂ a₃ n = 0

/-- The unique witness is the starting residue of the ordered pair (b + r, b). -/
def PerfectDifferences (v : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r < v →
    ∃! b : ℕ, b < v ∧ seq a₁ a₂ a₃ b = 0 ∧ seq a₁ a₂ a₃ ((b + r) % v) = 0

private theorem scalar_return_of_state {d : ℕ} {c : F}
    (h : state a₁ a₂ a₃ d = c • initial) :
    companion a₁ a₂ a₃ ^ d = c • (1 : Module.End F (F × F × F)) := by
  let M := companion a₁ a₂ a₃
  have hb (k : ℕ) : (M ^ d) ((M ^ k) initial) = c • ((M ^ k) initial) := by
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm, pow_add, Module.End.mul_apply]
    change (M ^ k) (state a₁ a₂ a₃ d) = _
    rw [h, map_smul]
  have h0 : (M ^ d) (0, 0, 1) = c • ((0, 0, 1) : F × F × F) := by
    simpa [initial] using hb 0
  have h1 : (M ^ d) (0, 1, a₁) = c • ((0, 1, a₁) : F × F × F) := by
    simpa [M, companion, initial] using hb 1
  have h2 : (M ^ d) (1, a₁, a₂ + a₁ * a₁) =
      c • ((1, a₁, a₂ + a₁ * a₁) : F × F × F) := by
    simpa [M, companion, initial, pow_two, Module.End.mul_apply] using hb 2
  apply LinearMap.ext
  intro z
  rcases z with ⟨x,y,z⟩
  change (M ^ d) (x,y,z) = c • ((x,y,z) : F × F × F)
  have hspan : ((x,y,z) : F × F × F) =
      x • ((1, a₁, a₂ + a₁ * a₁) : F × F × F) +
        (y - x * a₁) • ((0, 1, a₁) : F × F × F) +
        (z - x * (a₂ + a₁ * a₁) - (y - x * a₁) * a₁) • ((0, 0, 1) : F × F × F) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
    constructor
    · ring
    constructor <;> ring
  rw [hspan]
  simp only [map_add, map_smul, h0, h1, h2, smul_add, smul_smul, mul_comm c]

private theorem zeroPeriod_iff_scalar_return (d : ℕ) :
    ZeroPeriod a₁ a₂ a₃ d ↔ ∃ c : F, c ≠ 0 ∧
      companion a₁ a₂ a₃ ^ d = c • (1 : Module.End F (F × F × F)) := by
  constructor
  · intro h
    have h0 : seq a₁ a₂ a₃ d = 0 := by
      simpa using (h 0).mpr (seq_zero a₁ a₂ a₃)
    have h1 : seq a₁ a₂ a₃ (d + 1) = 0 := by
      simpa [Nat.add_comm] using (h 1).mpr (seq_one a₁ a₂ a₃)
    have h2 : seq a₁ a₂ a₃ (d + 2) ≠ 0 := by
      simpa [Nat.add_comm] using (h 2).not.mpr (show seq a₁ a₂ a₃ 2 ≠ 0 by simp)
    refine ⟨_, h2, scalar_return_of_state a₁ a₂ a₃ ?_⟩
    rw [state_eq, h0, h1]
    simp [initial]
  · rintro ⟨c, hc, h⟩ n
    unfold seq state
    rw [Nat.add_comm, pow_add, Module.End.mul_apply, h]
    change c * ((companion a₁ a₂ a₃ ^ n) initial).1 = 0 ↔ _
    simp [hc]

private theorem zero_mod_iff {v : ℕ} (hv : ZeroPeriod a₁ a₂ a₃ v) (n : ℕ) :
    seq a₁ a₂ a₃ (n % v) = 0 ↔ seq a₁ a₂ a₃ n = 0 := by
  have h (k r : ℕ) : seq a₁ a₂ a₃ r = 0 ↔ seq a₁ a₂ a₃ (r + v*k) = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hv, ← ih]
  simpa only [Nat.mod_add_div] using h (n / v) (n % v)

private theorem no_short_period {v d : ℕ} (hv : ZeroPeriod a₁ a₂ a₃ v)
    (hdiff : PerfectDifferences a₁ a₂ a₃ v) (hd : 0 < d) (hdv : d < v) :
    ¬ ZeroPeriod a₁ a₂ a₃ d := by
  intro h
  obtain ⟨b, _, hb⟩ := hdiff d hd hdv
  have h0 : 0 = b := hb 0
    ⟨by omega, by simp, (zero_mod_iff a₁ a₂ a₃ hv _).mpr ((h 0).mpr (by simp))⟩
  have h1 : 1 = b := hb 1
    ⟨by omega, by simp, (zero_mod_iff a₁ a₂ a₃ hv _).mpr ((h 1).mpr (by simp))⟩
  omega

private theorem first_scalar_return {v : ℕ} (hv : ZeroPeriod a₁ a₂ a₃ v)
    (hdiff : PerfectDifferences a₁ a₂ a₃ v) :
    (∃ c : F, c ≠ 0 ∧ companion a₁ a₂ a₃ ^ v = c • (1 : Module.End F (F×F×F))) ∧
    ∀ d : ℕ, 0 < d → d < v →
      ¬ ∃ c : F, c ≠ 0 ∧ companion a₁ a₂ a₃ ^ d = c • (1 : Module.End F (F×F×F)) := by
  refine ⟨(zeroPeriod_iff_scalar_return a₁ a₂ a₃ v).mp hv, ?_⟩
  intro d hd hdv h
  exact no_short_period a₁ a₂ a₃ hv hdiff hd hdv
    ((zeroPeriod_iff_scalar_return a₁ a₂ a₃ d).mpr h)

private theorem state_add (m n : ℕ) :
    state a₁ a₂ a₃ (m + n) = (companion a₁ a₂ a₃ ^ m) (state a₁ a₂ a₃ n) := by
  rw [state, pow_add, Module.End.mul_apply]
  rfl

private theorem state_add_period {v : ℕ} {c : F}
    (hc : companion a₁ a₂ a₃ ^ v = c • (1 : Module.End F (F × F × F))) (n : ℕ) :
    state a₁ a₂ a₃ (v + n) = c • state a₁ a₂ a₃ n := by
  rw [state_add, hc]
  rfl

private theorem no_proportional_states {v i j : ℕ}
    (hv : ZeroPeriod a₁ a₂ a₃ v)
    (hshort : ∀ d : ℕ, 0 < d → d < v → ¬ ZeroPeriod a₁ a₂ a₃ d)
    (hij : i < j) (hj : j < v) {k : F} (hk : k ≠ 0) :
    state a₁ a₂ a₃ j ≠ k • state a₁ a₂ a₃ i := by
  intro h
  obtain ⟨c, hc, hcv⟩ := (zeroPeriod_iff_scalar_return a₁ a₂ a₃ v).mp hv
  have he := congrArg (fun z => (companion a₁ a₂ a₃ ^ (v - i)) z) h
  rw [← state_add, map_smul, ← state_add,
    show v - i + j = v + (j-i) by omega, show v - i + i = v + 0 by omega,
    state_add_period _ _ _ hcv, state_add_period _ _ _ hcv,
    smul_comm k c] at he
  have hcancel := congrArg (fun z : F × F × F => c⁻¹ • z) he
  simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_smul] at hcancel
  have hs : companion a₁ a₂ a₃ ^ (j-i) = k • (1 : Module.End F (F × F × F)) :=
    scalar_return_of_state a₁ a₂ a₃ hcancel
  exact hshort (j-i) (by omega) (by omega)
    ((zeroPeriod_iff_scalar_return a₁ a₂ a₃ _).mpr ⟨k, hk, hs⟩)

def characteristic : F[X] := X ^ 3 - C a₁ * X ^ 2 - C a₂ * X - C a₃

private theorem characteristic_natDegree : (characteristic a₁ a₂ a₃).natDegree = 3 := by
  unfold characteristic
  have h2 : (C a₁ * X ^ 2 : F[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le _ _
  have h1 : (C a₂ * X : F[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using (natDegree_C_mul_X_pow_le a₂ 1)
  have h0 : (C a₃).natDegree = 0 := natDegree_C _
  have hX : (X ^ 3 : F[X]).natDegree = 3 := natDegree_X_pow 3
  have h₂ := natDegree_sub_eq_left_of_natDegree_lt (p := (X ^ 3 : F[X]))
    (q := C a₁ * X ^ 2) (by omega)
  have h₁ := natDegree_sub_eq_left_of_natDegree_lt (p := (X ^ 3 - C a₁ * X ^ 2 : F[X]))
    (q := C a₂ * X) (by omega)
  exact (natDegree_sub_eq_left_of_natDegree_lt
    (p := (X ^ 3 - C a₁ * X ^ 2 - C a₂ * X : F[X]))
    (q := C a₃) (by omega)).trans (h₁.trans (h₂.trans hX))

private def observable (a₁ a₂ l : F) (z : F × F × F) : F :=
  (l ^ 2 - a₁ * l - a₂) * z.1 + (l - a₁) * z.2.1 + z.2.2

private theorem observable_companion {l : F} (hl : (characteristic a₁ a₂ a₃).IsRoot l)
    (z : F × F × F) :
    observable a₁ a₂ l (companion a₁ a₂ a₃ z) = l * observable a₁ a₂ l z := by
  have hroot : a₃ = l * (l ^ 2 - a₁ * l - a₂) := by
    simp only [IsRoot, characteristic, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hl
    linear_combination -hl
  change (l ^ 2 - a₁ * l - a₂) * z.2.1 + (l - a₁) * z.2.2 +
    (a₃ * z.1 + a₂ * z.2.1 + a₁ * z.2.2) = _
  rw [hroot]
  unfold observable
  ring

private theorem observable_state {l : F} (hl : (characteristic a₁ a₂ a₃).IsRoot l) (n : ℕ) :
    observable a₁ a₂ l (state a₁ a₂ a₃ n) = l ^ n := by
  induction n with
  | zero => simp [state, initial, observable]
  | succ n ih => rw [state_succ, observable_companion _ _ _ hl, ih, pow_succ']

private theorem observable_smul (l k : F) (z : F × F × F) :
    observable a₁ a₂ l (k • z) = k * observable a₁ a₂ l z := by
  change (l ^ 2 - a₁ * l - a₂) * (k * z.1) + (l - a₁) * (k * z.2.1) +
    k * z.2.2 = _
  unfold observable
  ring

variable [Fintype F]

def projectiveLength (F : Type*) [Fintype F] : ℕ := Fintype.card F ^ 2 + Fintype.card F + 1

/-- If the cubic has a base-field root, the normalized orbit fits in an affine plane. -/
private theorem period_le_card_sq_of_root {v : ℕ} (hvpos : 0 < v)
    (hv : ZeroPeriod a₁ a₂ a₃ v) (hdiff : PerfectDifferences a₁ a₂ a₃ v)
    {l : F} (hl : (characteristic a₁ a₂ a₃).IsRoot l) :
    v ≤ Fintype.card F ^ 2 := by
  obtain ⟨⟨c, hc, hcv⟩, hfirst⟩ := first_scalar_return a₁ a₂ a₃ hv hdiff
  have hshort : ∀ d : ℕ, 0 < d → d < v → ¬ ZeroPeriod a₁ a₂ a₃ d :=
    fun d hd hdv h => hfirst d hd hdv ((zeroPeriod_iff_scalar_return a₁ a₂ a₃ d).mp h)
  have hnz : l ≠ 0 := by
    have h := observable_state a₁ a₂ a₃ hl v
    rw [show state a₁ a₂ a₃ v = c • state a₁ a₂ a₃ 0 by
      simpa only [Nat.add_zero] using state_add_period a₁ a₂ a₃ hcv 0,
      observable_smul, observable_state _ _ _ hl, pow_zero, mul_one] at h
    intro hz
    rw [hz, zero_pow hvpos.ne'] at h
    exact hc h
  let z (i : Fin v) := (l ^ (i : ℕ))⁻¹ • state a₁ a₂ a₃ i
  have hz (i : Fin v) : observable a₁ a₂ l (z i) = 1 := by
    simp only [z, observable_smul, observable_state _ _ _ hl, inv_mul_cancel₀ (pow_ne_zero _ hnz)]
  let e (i : Fin v) : F × F := ((z i).1, (z i).2.1)
  have heq (i j : Fin v) (h : e i = e j) : z i = z j := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (z i).1 = (z j).1 at h₁
    change (z i).2.1 = (z j).2.1 at h₂
    have hf := (hz i).trans (hz j).symm
    unfold observable at hf
    rw [h₁, h₂, add_right_inj] at hf
    exact Prod.ext h₁ (Prod.ext h₂ hf)
  have hstrict (i j : Fin v) (hij : i < j) : e i ≠ e j := by
    intro he
    have hs := congrArg (fun w : F × F × F => (l ^ (j : ℕ)) • w) (heq i j he)
    simp only [z, smul_smul, mul_inv_cancel₀ (pow_ne_zero (j : ℕ) hnz), one_smul] at hs
    exact no_proportional_states a₁ a₂ a₃ hv hshort hij j.isLt
      (mul_ne_zero (pow_ne_zero _ hnz) (inv_ne_zero (pow_ne_zero _ hnz))) hs.symm
  have hinj : Function.Injective e := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hstrict i j h he)
    · exact h
    · exact False.elim (hstrict j i h he.symm)
  simpa [pow_two] using Fintype.card_le_of_injective e hinj

private theorem irreducible_of_success
    (hv : ZeroPeriod a₁ a₂ a₃ (projectiveLength F))
    (hdiff : PerfectDifferences a₁ a₂ a₃ (projectiveLength F)) :
    Irreducible (characteristic a₁ a₂ a₃) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [characteristic_natDegree]
  · intro l hl
    have h := period_le_card_sq_of_root a₁ a₂ a₃ (by unfold projectiveLength; omega) hv hdiff hl
    unfold projectiveLength at h
    omega

omit [Fintype F] in
private theorem characteristic_monic : (characteristic a₁ a₂ a₃).Monic := by
  unfold characteristic
  have h2 : (C a₁ * X ^ 2 : F[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le _ _
  have h1 : (C a₂ * X : F[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using (natDegree_C_mul_X_pow_le a₂ 1)
  have h0 : (C a₃).natDegree = 0 := natDegree_C _
  have hX : (X ^ 3 : F[X]).natDegree = 3 := natDegree_X_pow 3
  have h₂ := natDegree_sub_eq_left_of_natDegree_lt (p := (X ^ 3 : F[X]))
    (q := C a₁ * X ^ 2) (by omega)
  have h₁ := natDegree_sub_eq_left_of_natDegree_lt (p := (X ^ 3 - C a₁ * X ^ 2 : F[X]))
    (q := C a₂ * X) (by omega)
  have aux {p q : F[X]} (hp : p.Monic) (h : q.natDegree < p.natDegree) :
      (p - q).Monic :=
    hp.sub_of_left (degree_lt_degree h)
  have hfirst : (X ^ 3 - C a₁ * X ^ 2 : F[X]).Monic := aux (monic_X_pow 3) (by omega)
  have hsecond := aux hfirst (q := C a₂ * X) (by omega)
  exact aux hsecond (by omega)

private def statePolynomial (z : F × F × F) : F[X] :=
  C z.1 * X^2 + C (z.2.1 - a₁*z.1) * X +
    C (z.2.2 - a₁*z.2.1 - a₂*z.1)

omit [Fintype F] in
private theorem statePolynomial_natDegree (z : F × F × F) :
    (statePolynomial a₁ a₂ z).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_C_mul_X_pow_le _ _
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le (z.2.1 - a₁*z.1) 1).trans
        (by decide : 1 ≤ 2)
  · exact (natDegree_C _).le.trans (by decide)

omit [Fintype F] in
private theorem statePolynomial_injective : Function.Injective (statePolynomial a₁ a₂) := by
  intro z w h
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  have h1 := congrArg (fun p : F[X] => p.coeff 1) h
  have h2 := congrArg (fun p : F[X] => p.coeff 2) h
  simp [statePolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at h0 h1 h2
  rw [h2, sub_left_inj] at h1
  rw [h2, h1, sub_left_inj, sub_left_inj] at h0
  exact Prod.ext h2 (Prod.ext h1 h0)

section ProjectiveQuotient

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def scalarUnits : Subgroup Lˣ := (Units.map (algebraMap K L).toMonoidHom).range

def unitClass (a : Lˣ) : Lˣ ⧸ scalarUnits K L := QuotientGroup.mk a

private theorem unitClass_pow_eq_one_iff (a : Lˣ) (d : ℕ) :
    unitClass K L a ^ d = 1 ↔ ∃ c : K, c ≠ 0 ∧ (a : L) ^ d = algebraMap K L c := by
  unfold unitClass
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c, c.ne_zero, congrArg Units.val hc.symm⟩
  · rintro ⟨c, hc, he⟩
    exact ⟨Units.mk0 c hc, Units.ext he.symm⟩

end ProjectiveQuotient

section Root

variable [Fact (Irreducible (characteristic a₁ a₂ a₃))]

local notation "P" => characteristic a₁ a₂ a₃
local notation "E" => AdjoinRoot P
local notation "α" => AdjoinRoot.root P

omit [Fintype F] in
private theorem root_ne_zero : α ≠ 0 := by
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (characteristic_monic a₁ a₂ a₃) X_ne_zero
  simp [characteristic_natDegree a₁ a₂ a₃]

private def encode (z : F × F × F) : E := AdjoinRoot.mk P (statePolynomial a₁ a₂ z)

omit [Fintype F] [Fact (Irreducible P)] in
private theorem encode_injective : Function.Injective (encode a₁ a₂ a₃) := by
  intro z w h
  have hd := AdjoinRoot.mk_eq_mk.mp h
  have hdeg : (statePolynomial a₁ a₂ z - statePolynomial a₁ a₂ w).natDegree ≤ 2 :=
    natDegree_sub_le_of_le (statePolynomial_natDegree a₁ a₂ _) (statePolynomial_natDegree a₁ a₂ _)
  apply statePolynomial_injective a₁ a₂
  apply sub_eq_zero.mp
  by_contra hne
  have := natDegree_le_of_dvd hd hne
  rw [characteristic_natDegree a₁ a₂ a₃] at this
  omega

omit [Fintype F] in
private theorem encode_eq (z : F × F × F) :
    encode a₁ a₂ a₃ z =
    observable (AdjoinRoot.of P a₁) (AdjoinRoot.of P a₂) α
      (AdjoinRoot.of P z.1, AdjoinRoot.of P z.2.1, AdjoinRoot.of P z.2.2) := by
  simp only [encode, statePolynomial, map_add, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, map_sub, observable]
  ring

omit [Fintype F] in
private theorem encode_smul (c : F) (z : F × F × F) :
    encode a₁ a₂ a₃ (c • z) = AdjoinRoot.of P c * encode a₁ a₂ a₃ z := by
  rcases z with ⟨x,y,z⟩
  rw [encode_eq, encode_eq]
  simp only [Prod.smul_mk, smul_eq_mul, map_mul]
  unfold observable
  dsimp only
  ring

omit [Fintype F] in
private theorem encode_state (n : ℕ) : encode a₁ a₂ a₃ (state a₁ a₂ a₃ n) = α ^ n := by
  have hmap : (P).map (AdjoinRoot.of P) =
      characteristic (AdjoinRoot.of P a₁) (AdjoinRoot.of P a₂) (AdjoinRoot.of P a₃) := by
    change Polynomial.map (AdjoinRoot.of P) (X ^ 3 - C a₁ * X ^ 2 - C a₂ * X - C a₃) =
      X ^ 3 - C (AdjoinRoot.of P a₁) * X ^ 2 - C (AdjoinRoot.of P a₂) * X -
        C (AdjoinRoot.of P a₃)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hα' : (characteristic (AdjoinRoot.of P a₁) (AdjoinRoot.of P a₂)
      (AdjoinRoot.of P a₃)).IsRoot α := hmap ▸ AdjoinRoot.isRoot_root P
  induction n with
  | zero => simp [encode, state, initial, statePolynomial]
  | succ n ih =>
    rw [state_succ, encode_eq]
    conv_rhs => rw [pow_succ', ← ih, encode_eq]
    have h := observable_companion _ _ _ hα'
      (AdjoinRoot.of P (state a₁ a₂ a₃ n).1, AdjoinRoot.of P (state a₁ a₂ a₃ n).2.1,
        AdjoinRoot.of P (state a₁ a₂ a₃ n).2.2)
    simpa [companion] using h

omit [Fintype F] in
private theorem zeroPeriod_iff_root_power (d : ℕ) :
    ZeroPeriod a₁ a₂ a₃ d ↔ ∃ c : F, c ≠ 0 ∧ α ^ d = AdjoinRoot.of P c := by
  rw [zeroPeriod_iff_scalar_return]
  have hbase (c : F) : encode a₁ a₂ a₃ (c • initial) = AdjoinRoot.of P c := by
    have h := encode_state a₁ a₂ a₃ 0
    change encode a₁ a₂ a₃ initial = α ^ 0 at h
    rw [encode_smul, h, pow_zero, mul_one]
  constructor
  · rintro ⟨c, hc, h⟩
    have he : state a₁ a₂ a₃ d = c • initial := by rw [state, h]; rfl
    exact ⟨c, hc, by rw [← encode_state, he, hbase]⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, scalar_return_of_state a₁ a₂ a₃ (encode_injective a₁ a₂ a₃ ?_)⟩
    rwa [encode_state, hbase]

/-- The class of the distinguished cubic root in the multiplicative quotient by base units. -/
private def rootClass : Eˣ ⧸ scalarUnits F E :=
  unitClass F E (Units.mk0 α (root_ne_zero a₁ a₂ a₃))

omit [Fintype F] in
private theorem zeroPeriod_iff_rootClass_pow (d : ℕ) :
    ZeroPeriod a₁ a₂ a₃ d ↔ rootClass a₁ a₂ a₃ ^ d = 1 := by
  rw [zeroPeriod_iff_root_power, rootClass, unitClass_pow_eq_one_iff]
  rfl

private theorem rootClass_order_of_success
    (hv : ZeroPeriod a₁ a₂ a₃ (projectiveLength F))
    (hdiff : PerfectDifferences a₁ a₂ a₃ (projectiveLength F)) :
    orderOf (rootClass a₁ a₂ a₃) = projectiveLength F := by
  rw [orderOf_eq_iff (show 0 < projectiveLength F by unfold projectiveLength; omega)]
  refine ⟨(zeroPeriod_iff_rootClass_pow a₁ a₂ a₃ _).mp hv, ?_⟩
  intro d hdv hd h
  exact no_short_period a₁ a₂ a₃ hv hdiff hd hdv
    ((zeroPeriod_iff_rootClass_pow a₁ a₂ a₃ d).mpr h)

end Root

omit [Fintype F] in
private theorem state_ne_zero_of_period {v : ℕ} (hv : ZeroPeriod a₁ a₂ a₃ v)
    (i : Fin v) : state a₁ a₂ a₃ i ≠ 0 := by
  intro hz
  obtain ⟨c, hc, hcv⟩ := (zeroPeriod_iff_scalar_return a₁ a₂ a₃ v).mp hv
  have h := state_add a₁ a₂ a₃ (v - i) i
  rw [Nat.sub_add_cancel i.isLt.le, hz, map_zero] at h
  simp [state, hcv, initial, hc] at h

private theorem orbit_bijective
    {v : ℕ} (hvcard : v = projectiveLength F)
    (hv : ZeroPeriod a₁ a₂ a₃ v)
    (hshort : ∀ d : ℕ, 0 < d → d < v → ¬ ZeroPeriod a₁ a₂ a₃ d) :
    Function.Bijective (fun i : Fin v => Projectivization.mk F (state a₁ a₂ a₃ i)
      (state_ne_zero_of_period a₁ a₂ a₃ hv i)) := by
  classical
  let := Fintype.ofFinite (Projectivization F (F × F × F))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · have strict (i j : Fin v) (hij : i < j) :
        Projectivization.mk F (state a₁ a₂ a₃ j) (state_ne_zero_of_period a₁ a₂ a₃ hv j) ≠
        Projectivization.mk F (state a₁ a₂ a₃ i) (state_ne_zero_of_period a₁ a₂ a₃ hv i) := by
      intro h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
      exact no_proportional_states a₁ a₂ a₃ hv hshort hij j.isLt c.ne_zero hc.symm
    intro i j h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (strict i j hlt h.symm).elim
    · exact heq
    · exact (strict j i hgt h).elim
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank F (F × F × F) (n := 3)]
    · simp [hvcard, projectiveLength, Nat.card_eq_fintype_card, Finset.sum_range_succ,
        add_comm, add_left_comm, add_assoc]
    · simp [Module.finrank_prod]

private def shiftedFirst (r : ℕ) : (F × F × F) →ₗ[F] F :=
  (LinearMap.fst F F (F × F)).comp (companion a₁ a₂ a₃ ^ r)

omit [Fintype F] in
private theorem scalar_of_shiftedFirst (r : ℕ) (c : F)
    (h : ∀ z, shiftedFirst a₁ a₂ a₃ r z = c * z.1) :
    companion a₁ a₂ a₃ ^ r = c • (1 : Module.End F (F × F × F)) := by
  let M := companion a₁ a₂ a₃
  have hc (k : ℕ) (z : F×F×F) : (M ^ r) ((M ^ k) z) = (M ^ k) ((M ^ r) z) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · exact h z
  · apply Prod.ext
    · have h1 := h ((M ^ 1) z)
      change ((M ^ r) ((M ^ 1) z)).1 = c * ((M ^ 1) z).1 at h1
      rw [hc] at h1
      change ((M ^ r) z).2.1 = c * z.2.1
      rw [pow_one] at h1
      exact h1
    · have h2 := h ((M ^ 2) z)
      change ((M ^ r) ((M ^ 2) z)).1 = c * ((M ^ 2) z).1 at h2
      rw [hc] at h2
      change ((M ^ r) z).2.2 = c * z.2.2
      rw [pow_two, Module.End.mul_apply, Module.End.mul_apply] at h2
      exact h2

omit [Fintype F] in
private theorem shiftedFirst_coords (r : ℕ) (x y z : F) :
    shiftedFirst a₁ a₂ a₃ r (x,y,z) =
      x * shiftedFirst a₁ a₂ a₃ r (1,0,0) +
      y * shiftedFirst a₁ a₂ a₃ r (0,1,0) + z * shiftedFirst a₁ a₂ a₃ r (0,0,1) := by
  have h : ((x,y,z) : F×F×F) = x • ((1,0,0) : F×F×F) +
      y • ((0,1,0) : F×F×F) + z • ((0,0,1) : F×F×F) := by
    simp
  rw [← smul_eq_mul x, ← smul_eq_mul y, ← smul_eq_mul z, ← map_smul, ← map_smul, ← map_smul,
    ← map_add, ← map_add, ← h]

private theorem perfectDifferences_of_minimal_period {v : ℕ} (hvcard : v = projectiveLength F)
    (hv : ZeroPeriod a₁ a₂ a₃ v)
    (hshort : ∀ d : ℕ, 0 < d → d < v → ¬ ZeroPeriod a₁ a₂ a₃ d) :
    PerfectDifferences a₁ a₂ a₃ v := by
  intro r hr hrv
  let f := shiftedFirst a₁ a₂ a₃ r
  let A := f (0,1,0)
  let B := f (0,0,1)
  have hab : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    let c := f (1,0,0)
    have hscalar := scalar_of_shiftedFirst a₁ a₂ a₃ r c (fun ⟨x,y,z⟩ => by
      change f (x,y,z) = c * x
      rw [shiftedFirst_coords]
      change x * c + y * A + z * B = c * x
      simp [h.1, h.2, mul_comm])
    have hc : c ≠ 0 := by
      intro hc
      have hzero := state_ne_zero_of_period a₁ a₂ a₃ hv ⟨r, hrv⟩
      apply hzero
      simp [state, hscalar, hc]
    exact hshort r hr hrv ((zeroPeriod_iff_scalar_return a₁ a₂ a₃ r).mpr ⟨c, hc, hscalar⟩)
  let w : F×F×F := (0,B,-A)
  have hwnz : w ≠ 0 := by
    intro h
    have ha := congrArg (fun u : F×F×F => u.2.2) h
    have hb := congrArg (fun u : F×F×F => u.2.1) h
    simp [w] at ha hb
    exact hab.elim (fun h => h ha) (fun h => h hb)
  have hw : f w = 0 := by
    change shiftedFirst a₁ a₂ a₃ r (0,B,-A) = 0
    rw [shiftedFirst_coords]
    change (0 : F) * f (1,0,0) + B * A + (-A) * B = 0
    ring
  have hline (z : F×F×F) (hz : z.1 = 0) (hf : f z = 0) : ∃ c : F, z = c • w := by
    rcases z with ⟨x,y,z⟩
    change x = 0 at hz
    subst x
    change shiftedFirst a₁ a₂ a₃ r (0,y,z) = 0 at hf
    rw [shiftedFirst_coords] at hf
    change (0 : F) * f (1,0,0) + y * A + z * B = 0 at hf
    simp only [zero_mul, zero_add] at hf
    by_cases hB : B = 0
    · have hA := hab.resolve_right (not_not.mpr hB)
      have hy : y = 0 := by
        simpa [hB, hA] using hf
      refine ⟨z / -A, ?_⟩
      simp [w, hB, hy, div_mul_cancel₀ _ (neg_ne_zero.mpr hA)]
    · refine ⟨y / B, ?_⟩
      have hz : z = y / B * -A := by
        apply (mul_left_inj' hB).mp
        have he : y / B * -A * B = -(y*A) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hB]
          ring
        rw [he]
        exact eq_neg_of_add_eq_zero_right hf
      simp [w, div_mul_cancel₀ _ hB, hz]
  let orb (i : Fin v) := Projectivization.mk F (state a₁ a₂ a₃ i)
    (state_ne_zero_of_period a₁ a₂ a₃ hv i)
  have horb : Function.Bijective orb := orbit_bijective a₁ a₂ a₃ hvcard hv hshort
  obtain ⟨i, hi⟩ := horb.2 (Projectivization.mk F w hwnz)
  have hpair (j : Fin v) :
      seq a₁ a₂ a₃ j = 0 ∧ seq a₁ a₂ a₃ ((j.val + r) % v) = 0 ↔
      (state a₁ a₂ a₃ j).1 = 0 ∧ f (state a₁ a₂ a₃ j) = 0 := by
    rw [zero_mod_iff a₁ a₂ a₃ hv, Nat.add_comm j.val r]
    unfold seq
    rw [state_add]
    rfl
  have hi' : (state a₁ a₂ a₃ i).1 = 0 ∧ f (state a₁ a₂ a₃ i) = 0 := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hi
    rw [← hc, map_smul, hw, smul_zero]
    simp [w]
  have hz := (hpair i).mpr hi'
  refine ⟨i.val, ⟨i.isLt, hz.1, hz.2⟩, ?_⟩
  rintro j ⟨hj, hj₁, hj₂⟩
  have hj' := (hpair ⟨j,hj⟩).mp ⟨hj₁,hj₂⟩
  obtain ⟨c, hc⟩ := hline _ hj'.1 hj'.2
  have he : orb ⟨j,hj⟩ = orb i :=
    ((Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, hc.symm⟩).trans hi.symm
  exact congrArg Fin.val (horb.1 he)


private theorem success_of_rootClass_order
    [Fact (Irreducible (characteristic a₁ a₂ a₃))]
    (ho : orderOf (rootClass a₁ a₂ a₃) = projectiveLength F) :
    ZeroPeriod a₁ a₂ a₃ (projectiveLength F) ∧
      PerfectDifferences a₁ a₂ a₃ (projectiveLength F) := by
  rw [orderOf_eq_iff (show 0 < projectiveLength F by unfold projectiveLength; omega)] at ho
  have hv := (zeroPeriod_iff_rootClass_pow a₁ a₂ a₃ _).mpr ho.1
  exact ⟨hv, perfectDifferences_of_minimal_period a₁ a₂ a₃ rfl hv (fun d hd hdv h =>
    ho.2 d hdv hd ((zeroPeriod_iff_rootClass_pow a₁ a₂ a₃ d).mp h))⟩

private theorem success_iff_irreducible_and_projective_order :
    (ZeroPeriod a₁ a₂ a₃ (projectiveLength F) ∧
      PerfectDifferences a₁ a₂ a₃ (projectiveLength F)) ↔
    ∃ h : Irreducible (characteristic a₁ a₂ a₃),
      let := Fact.mk h
      orderOf (rootClass a₁ a₂ a₃) = projectiveLength F := by
  constructor
  · rintro ⟨hv, hd⟩
    let h := irreducible_of_success a₁ a₂ a₃ hv hd
    let := Fact.mk h
    exact ⟨h, rootClass_order_of_success a₁ a₂ a₃ hv hd⟩
  · rintro ⟨h, ho⟩
    let := Fact.mk h
    exact success_of_rootClass_order a₁ a₂ a₃ ho

section Counting

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

private theorem scalarUnits_card : Nat.card (scalarUnits K L) = Fintype.card K - 1 := by
  have h : Function.Injective (Units.map (algebraMap K L).toMonoidHom) := by
    intro a b hab
    apply Units.ext
    exact (algebraMap K L).injective (congrArg Units.val hab)
  change Nat.card (Set.range (Units.map (algebraMap K L).toMonoidHom)) = _
  rw [← Nat.card_congr (Equiv.ofInjective _ h), Nat.card_units, Nat.card_eq_fintype_card]

private theorem projective_quotient_card [Finite L] (hL : Module.finrank K L = 3) :
    Nat.card (Lˣ ⧸ scalarUnits K L) = projectiveLength K := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hcard : Nat.card L = q ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hL, Nat.card_eq_fintype_card]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (scalarUnits K L)
  rw [Nat.card_units, hcard, scalarUnits_card, show Fintype.card K = q from rfl] at h
  apply Nat.mul_right_cancel (m := q - 1) (by omega)
  unfold projectiveLength
  change Nat.card (Lˣ ⧸ scalarUnits K L) * (q - 1) = (q ^ 2 + q + 1) * (q - 1)
  rw [← h, Nat.mul_sub_left_distrib, Nat.mul_one]
  have heq : (q ^ 2 + q + 1) * q = q^3 + (q^2+q) := by ring
  rw [heq]
  omega

private def GeneratorLift : Type _ :=
  {a : Lˣ // orderOf (unitClass K L a) = projectiveLength K}

private theorem card_generator_lifts [Finite L] (hL : Module.finrank K L = 3) :
    Nat.card (GeneratorLift K L) =
      (Fintype.card K - 1) * Nat.totient (projectiveLength K) := by
  classical
  let := Fintype.ofFinite L
  let Q := Lˣ ⧸ scalarUnits K L
  let := Fintype.ofFinite Q
  let T : Set Q := {a | orderOf a = projectiveLength K}
  have hT : Nat.card T = Nat.totient (projectiveLength K) := by
    have hQ : Fintype.card Q = projectiveLength K :=
      Fintype.card_eq_nat_card.trans (projective_quotient_card K L hL)
    have : IsCyclic Q := isCyclic_of_surjective (QuotientGroup.mk' (scalarUnits K L))
      (QuotientGroup.mk'_surjective (scalarUnits K L))
    have ht := IsCyclic.card_orderOf_eq_totient (α := Q)
      (d := projectiveLength K) (by rw [hQ])
    change Nat.card {a : Q // orderOf a = projectiveLength K} = _
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun a : Q => orderOf a = projectiveLength K))
      (fun x => Finset.mem_filter_univ x)]
    exact ht
  change Nat.card ((QuotientGroup.mk (s := scalarUnits K L)) ⁻¹' T : Set Lˣ) = _
  rw [Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet (scalarUnits K L) T),
    Nat.card_prod, scalarUnits_card, hT]

omit [Fintype K] in
private theorem projective_order_map {M : Type*} [Field M] [Algebra K M] (e : L →ₐ[K] M)
    (a : Lˣ) :
    orderOf (unitClass K M (Units.map e.toRingHom.toMonoidHom a)) =
      orderOf (unitClass K L a) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [unitClass_pow_eq_one_iff, unitClass_pow_eq_one_iff]
  constructor <;> rintro ⟨c, hc, he⟩ <;> refine ⟨c, hc, ?_⟩
  · apply e.injective
    simpa [map_pow] using he
  · simpa [map_pow] using congrArg e he

omit [Fintype K] in
private theorem characteristic_injective :
    Function.Injective (fun a : K × K × K => characteristic a.1 a.2.1 a.2.2) := by
  intro a b he
  have h0 := congrArg (fun f : K[X] => f.coeff 0) he
  have h1 := congrArg (fun f : K[X] => f.coeff 1) he
  have h2 := congrArg (fun f : K[X] => f.coeff 2) he
  simp [characteristic, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X] at h0 h1 h2
  exact Prod.ext h2 (Prod.ext h1 h0)

omit [Fintype K] in
private theorem characteristic_of_monic_cubic {p : K[X]} (hm : p.Monic) (h3 : p.natDegree = 3) :
    characteristic (-(p.coeff 2)) (-(p.coeff 1)) (-(p.coeff 0)) = p := by
  have hp : p.coeff 3 = 1 := by rw [← h3, coeff_natDegree, hm.leadingCoeff]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow, h3]
  unfold characteristic
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add, hp, map_one, one_mul, C_neg, neg_mul, sub_neg_eq_add]
  abel

private theorem minpoly_degree_of_generator [Finite L] (hL : Module.finrank K L = 3)
    (a : GeneratorLift K L) : (minpoly K ((a.1 : Lˣ) : L)).natDegree = 3 := by
  have hInt : IsIntegral K ((a.1 : Lˣ) : L) := Algebra.IsIntegral.isIntegral _
  have hd := minpoly.degree_dvd hInt
  rw [hL] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exfalso
    have hdeg : (minpoly K ((a.1 : Lˣ) : L)).degree = 1 := by
      rw [degree_eq_natDegree (minpoly.ne_zero hInt), h]
      rfl
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.mp hdeg
    have hcnz : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact a.1.ne_zero hc.symm
    have hone := (unitClass_pow_eq_one_iff K L a.1 1).mpr ⟨c, hcnz, by simpa using hc.symm⟩
    rw [pow_one, ← orderOf_eq_one_iff, a.2] at hone
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    unfold projectiveLength at hone
    omega
  · exact h

def Successful (F : Type*) [Field F] [Fintype F] :=
  {a : F × F × F // ZeroPeriod a.1 a.2.1 a.2.2 (projectiveLength F) ∧
    PerfectDifferences a.1 a.2.1 a.2.2 (projectiveLength F)}

private instance (a : Successful K) :
    Fact (Irreducible (characteristic a.1.1 a.1.2.1 a.1.2.2)) :=
  ⟨irreducible_of_success _ _ _ a.2.1 a.2.2⟩

private def rootUnit (a : Successful K) :
    (AdjoinRoot (characteristic a.1.1 a.1.2.1 a.1.2.2))ˣ :=
  Units.mk0 _ (root_ne_zero _ _ _)

private theorem order_rootUnit (a : Successful K) :
    orderOf (unitClass K _ (rootUnit K a)) = projectiveLength K :=
  rootClass_order_of_success _ _ _ a.2.1 a.2.2

private theorem card_successful_mul_three [Finite L] [IsGalois K L]
    (hL : Module.finrank K L = 3)
    (chooseIso : ∀ a : Successful K,
      AdjoinRoot (characteristic a.1.1 a.1.2.1 a.1.2.2) ≃ₐ[K] L) :
    3 * Nat.card (Successful K) = Nat.card (GeneratorLift K L) := by
  let send : Successful K × (L ≃ₐ[K] L) → GeneratorLift K L := fun ⟨a,g⟩ =>
    let e := (chooseIso a).trans g
    ⟨Units.map e.toAlgHom.toRingHom.toMonoidHom (rootUnit K a), by
      rw [projective_order_map, order_rootUnit]⟩
  have hpoly (a : Successful K) (g : L ≃ₐ[K] L) :
      characteristic a.1.1 a.1.2.1 a.1.2.2 = minpoly K ((send (a,g)).1 : L) := by
    let P := characteristic a.1.1 a.1.2.1 a.1.2.2
    apply minpoly.eq_of_irreducible_of_monic (Fact.out : Irreducible P) _
      (characteristic_monic _ _ _)
    change aeval (((chooseIso a).trans g) (AdjoinRoot.root P)) P = 0
    exact AdjoinRoot.aeval_algHom_eq_zero P (((chooseIso a).trans g).toAlgHom)
  have hsend : Function.Bijective send := by
    constructor
    · rintro ⟨a,g⟩ ⟨a',g'⟩ h
      have ha : a = a' := by
        apply Subtype.ext
        apply characteristic_injective K
        exact (hpoly a g).trans ((congrArg (fun u : GeneratorLift K L =>
          minpoly K (u.1 : L)) h).trans (hpoly a' g').symm)
      subst a'
      congr 1
      let e := chooseIso a
      have hw : (e.trans g).toAlgHom = (e.trans g').toAlgHom := by
        apply AdjoinRoot.algHom_ext
        exact congrArg (fun u : GeneratorLift K L => (u.1 : L)) h
      ext x
      have hx := DFunLike.congr_fun hw (e.symm x)
      simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] using hx
    · intro u
      let p := minpoly K (u.1 : L)
      have hInt : IsIntegral K (u.1 : L) := Algebra.IsIntegral.isIntegral _
      let a : K × K × K := (-(p.coeff 2), -(p.coeff 1), -(p.coeff 0))
      let P := characteristic a.1 a.2.1 a.2.2
      have hP : P = p := characteristic_of_monic_cubic K (minpoly.monic hInt)
        (minpoly_degree_of_generator K L hL u)
      let hi : Irreducible P := hP.symm ▸ minpoly.irreducible hInt
      let := Fact.mk hi
      have hroot : P.eval₂ (algebraMap K L) (u.1 : L) = 0 := by
        rw [hP, ← aeval_def]
        apply minpoly.aeval
      let h := AdjoinRoot.liftAlgHom P (Algebra.ofId K L) (u.1 : L) hroot
      have hval : h (AdjoinRoot.root P) = (u.1 : L) := AdjoinRoot.liftAlgHom_root _ _ _ _
      have hmap : Units.map h.toRingHom.toMonoidHom (Units.mk0 (AdjoinRoot.root P)
          (root_ne_zero _ _ _)) = u.1 := Units.ext hval
      have ho : orderOf (rootClass a.1 a.2.1 a.2.2) = projectiveLength K := by
        change orderOf (unitClass K _ (Units.mk0 (AdjoinRoot.root P) (root_ne_zero _ _ _))) = _
        rw [← projective_order_map K _ h, hmap]
        exact u.2
      let sa : Successful K := ⟨a, success_of_rootClass_order _ _ _ ho⟩
      have : Module.Finite K (AdjoinRoot P) := (characteristic_monic _ _ _).finite_adjoinRoot
      have hdim : Module.finrank K (AdjoinRoot P) = Module.finrank K L := by
        exact (finrank_quotient_span_eq_natDegree (f := P)).trans
          ((characteristic_natDegree _ _ _).trans hL.symm)
      have hbij : Function.Bijective h :=
        ⟨h.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := h.toLinearMap) hdim).mp h.injective⟩
      let ee := AlgEquiv.ofBijective h hbij
      refine ⟨(sa, (chooseIso sa).symm.trans ee), ?_⟩
      apply Subtype.ext
      apply Units.ext
      change ee ((chooseIso sa).symm ((chooseIso sa) (AdjoinRoot.root P))) = (u.1 : L)
      rw [AlgEquiv.symm_apply_apply, AlgEquiv.ofBijective_apply, hval]
  rw [← Nat.card_congr (Equiv.ofBijective send hsend), Nat.card_prod,
    IsGalois.card_aut_eq_finrank, hL, mul_comm]

theorem card_successful :
    Nat.card (Successful K) = (Fintype.card K - 1) * Nat.totient (projectiveLength K) / 3 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero 3 := ⟨by decide⟩
  let L := FiniteField.Extension K p 3
  have hL := FiniteField.finrank_extension K p 3
  have hcount := card_successful_mul_three K L hL (fun a =>
    FiniteField.algEquivExtension K p 3 _ (finrank_quotient_span_eq_natDegree.trans
      (characteristic_natDegree _ _ _)))
  rw [card_generator_lifts K L hL] at hcount
  rw [← hcount]
  omega

end Counting

section AnyRoot

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
variable (a₁ a₂ a₃ : K)

local notation "P" => characteristic a₁ a₂ a₃

private def eqvToCubicExtension [Finite L] (hL : Module.finrank K L = 3)
    [Fact (Irreducible P)] : AdjoinRoot P ≃ₐ[K] L := Nonempty.some (by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero 3 := ⟨by decide⟩
  have hP : Module.finrank K (AdjoinRoot P) = 3 :=
    finrank_quotient_span_eq_natDegree.trans (characteristic_natDegree a₁ a₂ a₃)
  exact ⟨(FiniteField.algEquivExtension K p 3 _ hP).trans
    (FiniteField.algEquivExtension K p 3 L hL).symm⟩)

omit [Fintype K] in
private theorem eval_root_ne_zero [Fact (Irreducible P)] {x : L}
    (hx : aeval x P = 0) : x ≠ 0 := by
  let e := AdjoinRoot.liftAlgHom P (Algebra.ofId K L) x hx
  have he : e (AdjoinRoot.root P) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [← he]
  exact (_root_.map_ne_zero e).mpr (root_ne_zero _ _ _)

omit [Fintype K] in
private theorem order_eq_of_eval_root [Fact (Irreducible P)] {x : L} (hx : aeval x P = 0) :
    orderOf (unitClass K L (Units.mk0 x (eval_root_ne_zero K L a₁ a₂ a₃ hx))) =
      orderOf (rootClass a₁ a₂ a₃) := by
  let e := AdjoinRoot.liftAlgHom P (Algebra.ofId K L) x hx
  have h : Units.map e.toRingHom.toMonoidHom
      (Units.mk0 (AdjoinRoot.root P) (root_ne_zero _ _ _)) =
      Units.mk0 x (eval_root_ne_zero K L a₁ a₂ a₃ hx) :=
    Units.ext (AdjoinRoot.liftAlgHom_root _ _ _ _)
  rw [← h, projective_order_map]
  rfl

/-- The coefficient criterion inside any specified cubic extension of the base field. -/
theorem success_iff_every_root_generates (hL : Module.finrank K L = 3) :
    (ZeroPeriod a₁ a₂ a₃ (projectiveLength K) ∧
      PerfectDifferences a₁ a₂ a₃ (projectiveLength K)) ↔
    (∀ x : L, aeval x P = 0 →
      ∃ u : Lˣ, (u : L) = x ∧ Subgroup.zpowers (unitClass K L u) = ⊤) := by
  let : Module.Finite K L := Module.finite_of_finrank_eq_succ hL
  let : Finite L := Module.finite_of_finite K
  simp only [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers]
  rw [projective_quotient_card K L hL, success_iff_irreducible_and_projective_order]
  constructor
  · rintro ⟨hi, ho⟩ x hx
    let := Fact.mk hi
    refine ⟨Units.mk0 x (eval_root_ne_zero K L a₁ a₂ a₃ hx), rfl, ?_⟩
    rwa [order_eq_of_eval_root K L a₁ a₂ a₃ hx]
  · intro hroots
    have hi : Irreducible P := by
      apply irreducible_of_degree_le_three_of_not_isRoot
      · simp [characteristic_natDegree]
      intro y hy
      have hyL : aeval (algebraMap K L y) P = 0 := by
        rw [aeval_algebraMap_apply_eq_algebraMap_eval, show Polynomial.eval y P = 0 from hy, map_zero]
      obtain ⟨u, hu, ho⟩ := hroots _ hyL
      have hy0 : y ≠ 0 := by
        intro h
        rw [h, map_zero] at hu
        exact u.ne_zero hu
      have hclass : unitClass K L u = 1 := by
        unfold unitClass
        rw [QuotientGroup.eq_one_iff]
        exact ⟨Units.mk0 y hy0, Units.ext hu.symm⟩
      rw [hclass, orderOf_one] at ho
      have hq : 1 < Fintype.card K := Fintype.one_lt_card
      unfold projectiveLength at ho
      omega
    let := Fact.mk hi
    let e := eqvToCubicExtension K L a₁ a₂ a₃ hL
    let x := e (AdjoinRoot.root P)
    have hx : aeval x P = 0 := AdjoinRoot.aeval_algHom_eq_zero P e.toAlgHom
    obtain ⟨u, hu, ho⟩ := hroots x hx
    have he : u = Units.mk0 x (eval_root_ne_zero K L a₁ a₂ a₃ hx) := Units.ext hu
    exact ⟨hi, (order_eq_of_eval_root K L a₁ a₂ a₃ hx).symm.trans (he ▸ ho)⟩

end AnyRoot


end D5.S3.Geometry.FiniteGeometry.AlexeevMixonConstruction15
