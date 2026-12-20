/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Tight height components give the integral and half-integral vertex alternatives. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.VertexHeights
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Integrality of height vertices with integer right-hand sides. -/

set_option autoImplicit false

open Set Function
open Fin.NatCast
open scoped BigOperators

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m : ℕ}

/-- A retained edge on which the height pair reaches its bound. -/
def Tight (g : Shape m) (b B : Fin m → ℝ) (h : Fin m → ℝ) (e : Fin m) : Prop :=
  Retained g b e ∧ h e + h (next e) = B e

/-- A nonempty union of tight components with positive heights cannot carry an
alternating signing at a vertex. The signing is zero off the selected components. -/
theorem no_signed_tight_component (g : Shape m) {b B : Fin m → ℝ} {h : Fin m → ℝ}
    (hh : h ∈ (heightRegion g b B).extremePoints ℝ) {S : Set (Fin m)} (hS : S.Nonempty)
    (hpos : ∀ v ∈ S, 0 < h v) (hclosed : ∀ e, Tight g b B h e → (e ∈ S ↔ next e ∈ S))
    (sign : Fin m → ℝ) (hsign : ∀ v ∈ S, sign v ≠ 0)
    (halt : ∀ e ∈ S, Tight g b B h e → sign (next e) = -sign e) : False := by
  classical
  let d (v : Fin m) := if v ∈ S then sign v else 0
  have hd : d = 0 := ((height_extreme_iff g b B h).mp hh).2 d (by
    intro v hv
    have hn : v ∉ S := fun hs => (hpos v hs).ne' hv
    simp [d, hn]) (by
    intro e he ht
    have hc := hclosed e ⟨he, ht⟩
    by_cases hs : e ∈ S
    · simp [d, hs, hc.mp hs, halt e hs ⟨he, ht⟩]
    · have hn : next e ∉ S := fun hn => hs (hc.mpr hn)
      simp [d, hs, hn])
  obtain ⟨v, hv⟩ := hS
  exact hsign v hv (by simpa [d, hv] using congrFun hd v)

private def signAt (v : Fin m) : ℝ := if v.val % 2 = 0 then 1 else -1

private theorem signAt_ne (v : Fin m) : signAt v ≠ 0 := by
  unfold signAt
  split_ifs <;> norm_num

private theorem signAt_next (g : Shape m) (v : Fin m) (hv : v.val + 1 < m ∨ Even m) :
    signAt (next v) = -signAt v := by
  simp only [signAt, next_val g]
  have := v.isLt
  split_ifs with hstep hnext hcur <;> try norm_num
  all_goals first | omega | obtain ⟨k, hk⟩ := hv.resolve_left hstep; omega

private theorem cut_sign (g : Shape m) (c : Fin m) :
    ∃ sign : Fin m → ℝ, (∀ v, sign v ≠ 0) ∧ ∀ e, e ≠ c → sign (next e) = -sign e := by
  have := c.neZero
  let rank (v : Fin m) := v - next c
  refine ⟨fun v => signAt (rank v), fun v => signAt_ne _, fun e he => ?_⟩
  have hr : rank (next e) = next (rank e) := by
    simp only [rank, next, finRotate_apply]
    abel
  apply hr ▸ signAt_next g (rank e) (Or.inl ?_)
  by_contra! hn
  have hz := next_val g (rank e)
  rw [ite_eq_right (not_lt.mpr hn)] at hz
  have hzero : rank (next e) = 0 := Fin.ext (by simpa only [hr, Fin.val_zero] using hz)
  exact he ((finRotate m).injective (sub_eq_zero.mp hzero))

private theorem iterate_next [NeZero m] (k : ℕ) (e : Fin m) :
    (next^[k]) e = e + (k : Fin m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, next, finRotate_apply, Nat.cast_succ, add_assoc]

private theorem cycle_antisym {A : Type*} [AddGroup A] (hm : Odd m)
    (u : Fin m → A) (hu : ∀ e, u (next e) = -u e) (e : Fin m) :
    u e = -u e := by
  have := e.neZero
  have hstep (k : ℕ) : u ((next^[2 * k]) e) = u e := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iterate_succ_apply', hu,
        iterate_succ_apply', hu, neg_neg, ih]
  obtain ⟨k, hk⟩ := hm
  have hclose : (next^[m]) e = e := by simp [iterate_next]
  calc
    u e = u ((next^[m]) e) := congrArg u hclose.symm
    _ = -u e := by
      have heq := congrArg (fun n : ℕ => u ((next^[n]) e)) hk
      change u ((next^[m]) e) = u ((next^[2 * k + 1]) e) at heq
      rw [heq, iterate_succ_apply', hu, hstep]

private theorem eq_of_next_eq {A : Type*} (u : Fin m → A)
    (hu : ∀ e, u (next e) = u e) (v w : Fin m) : u v = u w := by
  have := v.neZero
  have hstep (k : ℕ) : u ((next^[k]) w) = u w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hu, ih]
  have hv : (next^[(v - w).val]) w = v := by
    rw [iterate_next, Fin.cast_val_eq_self, add_comm, sub_add_cancel]
  rw [← hv, hstep]

/-- The all-tight equations of an odd cycle leave no height directions.
A feasible solution is therefore a height vertex. -/
theorem all_tight_odd_extreme (g : Shape m) {b B : Fin m → ℝ} {h : Fin m → ℝ}
    (hm : Odd m) (hpos : ∀ v, 0 ≤ h v) (ht : ∀ e, Tight g b B h e) :
    h ∈ (heightRegion g b B).extremePoints ℝ := by
  refine (height_extreme_iff g b B h).mpr ⟨⟨hpos, fun e _ => (ht e).2.le⟩, ?_⟩
  intro d _ hd
  funext e
  have halt i : d (next i) = -d i := by linarith [hd i (ht i).1 (ht i).2]
  have := cycle_antisym hm d halt e
  change d e = 0
  linarith

/-- A real number is integral when it is the real cast of an integer. -/
def Integral (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

private theorem integral_iff_circle (x : ℝ) : Integral x ↔ (x : AddCircle (1 : ℝ)) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [Integral, zsmul_eq_mul]

private theorem tight_integral_iff (g : Shape m) {b : Fin m → ℝ} {B : Fin m → ℤ}
    {h : Fin m → ℝ} {e : Fin m} (ht : Tight g b (fun i => (B i : ℝ)) h e) :
    Integral (h e) ↔ Integral (h (next e)) := by
  have he : h e + h (next e) = (B e : ℝ) := ht.2
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨B e - z, ?_⟩ <;> push_cast <;> linarith

/-- With integral bounds, a nonintegral height at a vertex forces every cyclic
edge to be tight and the number of blocks to be odd. -/
theorem all_tight_odd_of_nonintegral (g : Shape m) {b : Fin m → ℝ} (B : Fin m → ℤ)
    {h : Fin m → ℝ} (hh : h ∈ (heightRegion g b (fun e => (B e : ℝ))).extremePoints ℝ)
    {v : Fin m} (hv : ¬ Integral (h v)) :
    Odd m ∧ ∀ e, Tight g b (fun i => (B i : ℝ)) h e := by
  classical
  let S : Set (Fin m) := {e | ¬ Integral (h e)}
  have hS : S.Nonempty := ⟨v, hv⟩
  have hpos : ∀ i ∈ S, 0 < h i := by
    intro i hi
    exact lt_of_le_of_ne (hh.1.1 i) (fun he => hi ⟨0, by simpa using he⟩)
  have hclosed : ∀ e, Tight g b (fun i => (B i : ℝ)) h e → (e ∈ S ↔ next e ∈ S) :=
    fun e ht => not_congr (tight_integral_iff g ht)
  have ht : ∀ e, Tight g b (fun i => (B i : ℝ)) h e := by
    intro c
    by_contra hc
    obtain ⟨sign, hsign, halt⟩ := cut_sign g c
    exact no_signed_tight_component g hh hS hpos hclosed sign (fun i _ => hsign i)
      (fun e _ he => halt e (fun h => hc (h ▸ he)))
  refine ⟨?_, ht⟩
  by_contra hn
  have hm : Even m := Nat.not_odd_iff_even.mp hn
  exact no_signed_tight_component g hh hS hpos hclosed signAt (fun i _ => signAt_ne i)
    (fun i _ _ => signAt_next g i (Or.inr hm))

private theorem all_tight_half_integral (g : Shape m) {b : Fin m → ℝ} (B : Fin m → ℤ)
    {h : Fin m → ℝ} (hm : Odd m) (ht : ∀ e, Tight g b (fun i => (B i : ℝ)) h e) :
    ∀ e, Integral (2 * h e) := by
  let u (e : Fin m) : AddCircle (1 : ℝ) := h e
  have hu (e : Fin m) : u (next e) = -u e := by
    apply eq_neg_of_add_eq_zero_right
    have he : h e + h (next e) = (B e : ℝ) := (ht e).2
    simpa [u, AddCircle.coe_add] using
      (integral_iff_circle _).mp ⟨B e, he.symm⟩
  intro e
  have he := cycle_antisym hm u hu e
  apply (integral_iff_circle _).mpr
  rw [two_mul, AddCircle.coe_add]
  change u e + u e = 0
  conv_lhs => congr; rfl; rw [he]
  exact add_neg_cancel _

/-- On an odd all-tight cycle every doubled height is integral. A height is
integral exactly when the sum of the integral capacity bounds is even. -/
theorem all_tight_odd_parity (g : Shape m) {b : Fin m → ℝ} (B : Fin m → ℤ)
    {h : Fin m → ℝ} (hm : Odd m) (ht : ∀ e, Tight g b (fun i => (B i : ℝ)) h e) :
    (∀ e, Integral (2 * h e)) ∧
    ∀ e, Integral (h e) ↔ Even (∑ j, B j) := by
  classical
  have hhalf := all_tight_half_integral g B hm ht
  choose z hz using hhalf
  have hed e : z e + z (next e) = 2 * B e := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hz, hz]
    have he : h e + h (next e) = (B e : ℝ) := (ht e).2
    linarith
  have hsum : ∑ e, z e = ∑ e, B e := by
    have hs := Finset.sum_congr rfl (fun e (_ : e ∈ Finset.univ) => hed e)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hp : ∑ e, z (next e) = ∑ e, z e := Equiv.sum_comp (finRotate m) z
    rw [hp] at hs
    omega
  let p (i : Fin m) := z i % 2
  have hp e : p (next e) = p e := by
    dsimp [p]
    have := hed e
    omega
  refine ⟨fun i => ⟨z i, hz i⟩, fun e => ?_⟩
  have hremainder (i : Fin m) : z i = 2 * (z i / 2) + p e := by
    have h : z i % 2 = p e := eq_of_next_eq p hp i e
    omega
  have htot : ∑ i, z i = 2 * ∑ i, z i / 2 + (m : ℤ) * p e := by
    calc
      ∑ i, z i = ∑ i, (2 * (z i / 2) + p e) := Finset.sum_congr rfl (fun i _ => hremainder i)
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hi : Integral (h e) ↔ p e = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      have he : z e = 2 * k := by
        apply Int.cast_injective (α := ℝ)
        push_cast
        rw [hz, hk]
      dsimp [p]
      omega
    · intro hzero
      refine ⟨z e / 2, ?_⟩
      have he : z e = 2 * (z e / 2) := by linarith [hremainder e]
      have hc := congrArg (fun k : ℤ => (k : ℝ)) he
      push_cast at hc
      linarith [hz e]
  have heven : Even (2 * ∑ i, z i / 2) := even_two.mul_right _
  rw [hi, ← hsum, htot, Int.even_add]
  simp only [heven, true_iff, Int.even_mul]
  have hm' : ¬ Even (m : ℤ) := by exact_mod_cast (Nat.not_even_iff_odd.mpr hm)
  have hr : 0 ≤ p e ∧ p e < 2 := by dsimp [p]; omega
  rw [or_iff_right hm']
  rw [Int.even_iff]
  omega

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
