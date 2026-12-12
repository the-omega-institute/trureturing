/- GID: D5/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/SemiBaxter/BlockDistribution
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Finsupp.LinearCombination, mathlib/module/Mathlib.Algebra.BigOperators.Intervals, mathlib/module/Mathlib.Tactic.Abel]
   utility: none
   digest: Suffix cuts give the semi-Baxter label distribution at every positive size. -/

import D5.S3.Combinatorics.WeakAscent.WeakAscentCounting
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.SemiBaxter.BlockDistribution

open D5.S3.Combinatorics.WeakAscent.WeakAscentChildren (childLabel)
open D5.S3.Combinatorics.WeakAscent.WeakAscentCounting (treeCount)
open scoped BigOperators

/-- A list of positive block sizes, stored by their predecessors. -/
abbrev Blocks := List ℕ
abbrev Distribution (A : Type) := A →₀ ℤ
abbrev V := Distribution Blocks
abbrev Op := V →ₗ[ℤ] V

def mass : Blocks → ℕ
  | [] => 0
  | a :: v => a + 1 + mass v

noncomputable def basis {A : Type} (a : A) : Distribution A :=
  Finsupp.single a 1

noncomputable def extend {A M : Type} [AddCommGroup M]
    (f : A → M) : Distribution A →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ f

@[simp] private theorem extend_basis {A M : Type} [AddCommGroup M]
    (f : A → M) (a : A) : extend f (basis a) = f a := by
  rw [extend, basis, Finsupp.linearCombination_single, one_smul]

private theorem basis_ext {A M : Type} [AddCommGroup M]
    {f g : Distribution A →ₗ[ℤ] M} (h : ∀ a, f (basis a) = g (basis a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a c
  rw [← show c • basis a = Finsupp.single a c by simp [basis, Finsupp.smul_single]]
  rw [map_smul, map_smul, h]

/-- Each cut contributes at its cost: whole blocks plus units discarded from the next block. -/
def cuts {M : Type} [AddCommMonoid M] (f : ℕ → Blocks → M) : Blocks → M
  | [] => f 0 []
  | a :: v => (∑ d ∈ Finset.range (a + 1), f d ((a-d) :: v)) +
      cuts (fun j w => f (j+1) w) v

/-- Cuts consisting only of whole blocks. -/
def wholeCuts {M : Type} [AddCommMonoid M] (f : ℕ → Blocks → M) : Blocks → M
  | [] => f 0 []
  | a :: v => f 0 (a :: v) + wholeCuts (fun j w => f (j+1) w) v

private theorem cuts_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (A : M →ₗ[ℤ] N) (f : ℕ → Blocks → M) (v : Blocks) :
    A (cuts f v) = cuts (fun j w => A (f j w)) v := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih => simp only [cuts, map_add, map_sum, ih]

private theorem cuts_add {M : Type} [AddCommMonoid M] (f g : ℕ → Blocks → M) (v : Blocks) :
    cuts (fun j w => f j w + g j w) v = cuts f v + cuts g v := by
  induction v generalizing f g with
  | nil => rfl
  | cons a v ih => simp only [cuts, Finset.sum_add_distrib, ih, add_add_add_comm]

@[simp] private theorem cuts_zero {M : Type} [AddCommMonoid M] (v : Blocks) :
    cuts (fun _ _ => (0 : M)) v = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [cuts, ih]

private theorem cuts_sum {M I : Type} [AddCommMonoid M] (s : Finset I) (f : I → ℕ → Blocks → M)
    (v : Blocks) : cuts (fun j w => ∑ i ∈ s, f i j w) v = ∑ i ∈ s, cuts (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, cuts_add, ih]

private theorem cuts_congr {M : Type} [AddCommMonoid M] (f g : ℕ → Blocks → M) (v : Blocks)
    (h : ∀ j w, j ≤ mass v → f j w = g j w) : cuts f v = cuts g v := by
  induction v generalizing f g with
  | nil => exact h 0 [] (by simp [mass])
  | cons a v ih =>
    simp only [cuts, mass] at h ⊢
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      exact h _ _ (by omega)
    · exact ih _ _ (fun j w hj => h _ _ (by omega))

noncomputable def B : Op := extend fun
  | [] => 0
  | _ :: v => basis v

noncomputable def L : Op := extend fun
  | [] | 0 :: _ => 0
  | (a+1) :: v => basis (a :: v)

noncomputable def P (a : ℕ) : Op := extend fun v => basis (a :: v)

/-- Select the first part of size `a+1` and remove it. -/
noncomputable def H (a : ℕ) : Op := extend fun
  | [] => 0
  | b :: v => if b = a then basis v else 0

@[simp] private theorem B_nil : B (basis []) = 0 := extend_basis _ _
@[simp] private theorem B_cons (a : ℕ) (v : Blocks) : B (basis (a :: v)) = basis v := extend_basis _ _
@[simp] private theorem L_nil : L (basis []) = 0 := extend_basis _ _
@[simp] private theorem L_one (v : Blocks) : L (basis (0 :: v)) = 0 := extend_basis _ _
@[simp] private theorem L_succ (a : ℕ) (v : Blocks) :
    L (basis ((a+1) :: v)) = basis (a :: v) := extend_basis _ _
@[simp] private theorem P_basis (a : ℕ) (v : Blocks) : P a (basis v) = basis (a :: v) := extend_basis _ _
@[simp] private theorem H_nil (a : ℕ) : H a (basis []) = 0 := extend_basis _ _
@[simp] private theorem H_cons (a b : ℕ) (v : Blocks) :
    H a (basis (b :: v)) = if b = a then basis v else 0 := extend_basis _ _

noncomputable def weighted (f : ℕ → ℤ) : Op :=
  extend (cuts fun j w => f j • basis w)

noncomputable def whole (f : ℕ → ℤ) : Op :=
  extend (wholeCuts fun j w => f j • basis w)

@[simp] private theorem weighted_basis (f : ℕ → ℤ) (v : Blocks) :
    weighted f (basis v) = cuts (fun j w => f j • basis w) v := extend_basis _ _
@[simp] private theorem whole_basis (f : ℕ → ℤ) (v : Blocks) :
    whole f (basis v) = wholeCuts (fun j w => f j • basis w) v := extend_basis _ _

noncomputable def K (i : ℕ) : Op := weighted fun j => if j = i then 1 else 0
noncomputable def S (i : ℕ) : Op := weighted fun j => if i ≤ j then 1 else 0
noncomputable def T : Op := extend (cuts fun j w => basis (j :: w))

@[simp] theorem T_basis (v : Blocks) : T (basis v) = cuts (fun j w => basis (j :: w)) v :=
  extend_basis _ _

private theorem weighted_shift (f : ℕ → ℤ) (x : V) :
    weighted f x =
      L (weighted (fun j => f (j+1)) x) + whole f x := by
  have h : weighted f =
      L.comp (weighted (fun j => f (j+1))) + whole f := by
    apply basis_ext
    intro v
    induction v generalizing f with
    | nil => simp [cuts, wholeCuts]
    | cons a v ih =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, weighted_basis, whole_basis,
        cuts, wholeCuts] at ih ⊢
      rw [map_add, map_sum, ih (fun j => f (j+1))]
      have front :
          (∑ d ∈ Finset.range (a+1), f (d+1) • L (basis ((a-d) :: v))) =
            ∑ d ∈ Finset.range a, f (d+1) • basis ((a-(d+1)) :: v) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, L_one, smul_zero, add_zero]
        apply Finset.sum_congr rfl
        intro d hd
        have hsub : a-d = (a-(d+1))+1 := by have := Finset.mem_range.mp hd; omega
        rw [hsub, L_succ]
      simp only [map_smul, front]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      abel
  exact LinearMap.congr_fun h x

private theorem whole_shift (f : ℕ → ℤ) (x : V) :
    whole f x = f 0 • x + whole (fun j => f (j+1)) (B x) := by
  have h : whole f = f 0 • LinearMap.id + (whole (fun j => f (j+1))).comp B := by
    apply basis_ext
    intro v
    cases v <;> simp [wholeCuts]
  exact LinearMap.congr_fun h x

private theorem K_zero : K 0 = (LinearMap.id : Op) := by
  apply basis_ext
  intro v
  cases v with
  | nil => simp [K, cuts]
  | cons a v =>
    simp only [K, weighted_basis, cuts, LinearMap.id_coe, id_eq]
    simp only [Nat.succ_ne_zero, ite_false, ite_smul, one_smul, zero_smul, cuts_zero,
      add_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true, Nat.sub_zero]

noncomputable def C : Op := L + B
noncomputable def D : Op := B.comp L

private theorem whole_zero : whole (fun _ => (0 : ℤ)) = (0 : Op) := by
  apply basis_ext
  intro v
  induction v with
  | nil => simp [wholeCuts]
  | cons a v ih => simpa [wholeCuts] using ih

set_option maxHeartbeats 1000000 in
private theorem whole_B (f : ℕ → ℤ) (x : V) :
    B (whole f x) = whole f (B x) := by
  have h : B.comp (whole f) = (whole f).comp B := by
    apply basis_ext
    intro v
    induction v generalizing f with
    | nil => simp [wholeCuts]
    | cons a v ih =>
      change ∀ f, B (whole f (basis v)) = whole f (B (basis v)) at ih
      change B (whole f (basis (a :: v))) = whole f (B (basis (a :: v)))
      rw [whole_shift f (basis (a :: v)), map_add, map_smul, B_cons, ih]
      exact (whole_shift f (basis v)).symm
  exact LinearMap.congr_fun h x

private theorem K_one (x : V) : K 1 x = C x := by
  have hw := weighted_shift (fun j => if j = 1 then (1 : ℤ) else 0) x
  have hq := whole_shift (fun j => if j = 1 then (1 : ℤ) else 0) x
  have hq' := whole_shift (fun j => if j = 0 then (1 : ℤ) else 0) (B x)
  have hzero : (fun j : ℕ => if j+1 = 1 then (1 : ℤ) else 0) =
      (fun j : ℕ => if j = 0 then (1 : ℤ) else 0) := by
    funext j
    simp
  rw [hzero] at hw hq
  simp only [Nat.succ_ne_zero, ite_false, whole_zero, LinearMap.zero_apply, add_zero] at hq'
  change K 1 x = L (K 0 x) + _ at hw
  change whole (fun j => if j = 1 then 1 else 0) x = _ at hq
  rw [hq, hq', K_zero] at hw
  simpa [C] using hw

private theorem recurrence (f : ℕ → ℤ) (x : V) (h : f 0 = 0) :
    C (weighted (fun j => f (j+1)) x) - D (weighted (fun j => f (j+1+1)) x) =
      weighted f x := by
  have hw := weighted_shift f x
  have hw' := weighted_shift (fun j => f (j+1)) x
  have hq := whole_shift f x
  simp only [h, zero_smul, zero_add, ← whole_B] at hq
  simp only [C, D, LinearMap.add_apply, LinearMap.comp_apply]
  rw [hw, hq]
  nth_rw 2 [hw']
  rw [map_add]
  abel

private theorem K_recurrence (j : ℕ) (x : V) :
    K (j+2) x = C (K (j+1) x) - D (K j x) := by
  symm
  simpa only [K, Nat.add_left_inj] using
    recurrence (fun k => if k = j+2 then 1 else 0) x (by simp)

private theorem S_recurrence (i : ℕ) (x : V) :
    C (S (i+1) x) - D (S i x) = S (i+2) x := by
  simpa only [S, ← Nat.succ_eq_add_one, Nat.succ_le_succ_iff] using
    recurrence (fun k => if i+2 ≤ k then 1 else 0) x (by simp)

/-- Iterated decreasing of the first part. -/
noncomputable def lower : ℕ → Op
  | 0 => LinearMap.id
  | i+1 => L.comp (lower i)

private theorem lower_basis (i j : ℕ) (v : Blocks) :
    lower i (basis (j :: v)) = if i ≤ j then basis ((j-i) :: v) else 0 := by
  induction i with
  | zero => simp [lower]
  | succ i ih =>
    rw [lower, LinearMap.comp_apply, ih]
    by_cases h : i+1 ≤ j
    · rw [ite_eq_left h, ite_eq_left (by omega : i ≤ j)]
      have : j-i = (j-(i+1))+1 := by omega
      rw [this, L_succ]
    · rw [ite_eq_right h]
      by_cases hi : i ≤ j
      · rw [ite_eq_left hi, show j-i = 0 by omega, L_one]
      · rw [ite_eq_right hi, map_zero]

private theorem B_lower_T (i : ℕ) (x : V) : B (lower i (T x)) = S i x := by
  have h : B.comp ((lower i).comp T) = S i := by
    apply basis_ext
    intro v
    simp only [LinearMap.comp_apply, T_basis, S, weighted_basis, cuts_map]
    congr 1
    funext j w
    by_cases hle : i ≤ j <;> simp [lower_basis, hle]
  exact LinearMap.congr_fun h x

private theorem H_T (a : ℕ) (x : V) : H a (T x) = K a x := by
  have h : (H a).comp T = K a := by
    apply basis_ext
    intro v
    simp only [LinearMap.comp_apply, T_basis, K, weighted_basis, cuts_map]
    congr 1
    funext j w
    simp
  exact LinearMap.congr_fun h x

private theorem D_lower_T (i : ℕ) (x : V) : D (lower i (T x)) = S (i+1) x :=
  B_lower_T (i+1) x

private theorem C_lower_T (i : ℕ) (x : V) :
    C (lower i (T x)) = lower (i+1) (T x) + S i x := by
  simp only [C, LinearMap.add_apply, lower, LinearMap.comp_apply, B_lower_T]

private theorem CD_lower_T (i : ℕ) (x : V) :
    C (D (lower i (T x))) = D (C (lower i (T x))) := by
  rw [D_lower_T, C_lower_T, map_add, D_lower_T, ← S_recurrence]
  abel

/-- A finite expansion of the cut tail on any finitely supported input. -/
private theorem S_finite_of_bound (i : ℕ) (x : V) (m : ℕ) (bound : x.support.sup mass ≤ m) :
    S i x = ∑ j ∈ Finset.range (m + 1), if i ≤ j then K j x else 0 := by
  classical
  let A : Op := ∑ j ∈ Finset.range (m+1), if i ≤ j then K j else 0
  have hA (y : V) : A y = ∑ j ∈ Finset.range (m+1), if i ≤ j then K j y else 0 := by
    dsimp only [A]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≤ j <;> simp [hij]
  change S i x = _
  rw [← hA x]
  conv_lhs => rw [← Finsupp.sum_single x]
  conv_rhs => rw [← Finsupp.sum_single x]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← show x v • basis v = Finsupp.single v (x v) by simp [basis, Finsupp.smul_single]]
  rw [map_smul, map_smul, hA (basis v)]
  congr 1
  simp only [S, K, weighted_basis]
  trans ∑ a ∈ Finset.range (m+1),
    cuts (fun j w => if i ≤ a then (if j = a then (1 : ℤ) else 0) • basis w else 0) v
  swap
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : i ≤ a <;> simp [h]
  rw [← cuts_sum]
  apply cuts_congr
  intro j w hj
  have hm : j ∈ Finset.range (m+1) := by
    apply Finset.mem_range.mpr
    have : mass v ≤ m := (Finset.le_sup (f := mass) hv).trans bound
    omega
  simp only [ite_smul, one_smul, zero_smul]
  rw [show (∑ a ∈ Finset.range (m+1),
      if i ≤ a then (if j = a then basis w else 0) else 0) =
      ∑ a ∈ Finset.range (m+1), if j = a then (if i ≤ a then basis w else 0) else 0 by
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : j = a <;> simp [h]]
  rw [Finset.sum_ite_eq, ite_eq_left hm]

private theorem S_finite (i : ℕ) (x : V) :
    S i x = ∑ j ∈ Finset.range (x.support.sup mass + 1), if i ≤ j then K j x else 0 :=
  S_finite_of_bound i x _ le_rfl

noncomputable def F : ℕ → V
  | 0 => basis []
  | n+1 => T (F n)

noncomputable def orbit (n : ℕ) : Submodule ℤ V :=
  Submodule.span ℤ {x | ∃ m ≤ n, ∃ i, lower i (F m) = x}

private theorem lower_mem_orbit {m n : ℕ} (h : m ≤ n) (i : ℕ) : lower i (F m) ∈ orbit n :=
  Submodule.subset_span ⟨m, h, i, rfl⟩

private theorem orbit_mono {m n : ℕ} (h : m ≤ n) : orbit m ≤ orbit n := by
  apply Submodule.span_mono
  rintro x ⟨k, hk, i, rfl⟩
  exact ⟨k, hk.trans h, i, rfl⟩

private theorem K_stable (U : Submodule ℤ V)
    (hC : ∀ x ∈ U, C x ∈ U) (hD : ∀ x ∈ U, D x ∈ U)
    (j : ℕ) (x : V) (hx : x ∈ U) : K j x ∈ U := by
  induction j using Nat.twoStepInduction with
  | zero => simpa [K_zero] using hx
  | one => simpa only [K_one] using hC x hx
  | more j ih ih' => rw [K_recurrence]; exact U.sub_mem (hC _ ih') (hD _ ih)

private theorem S_stable (U : Submodule ℤ V)
    (hC : ∀ x ∈ U, C x ∈ U) (hD : ∀ x ∈ U, D x ∈ U)
    (i : ℕ) (x : V) (hx : x ∈ U) : S i x ∈ U := by
  rw [S_finite]
  apply Submodule.sum_mem
  intro j _
  split_ifs
  · exact K_stable U hC hD j x hx
  · exact U.zero_mem

private theorem lower_empty (i : ℕ) : lower i (basis []) = if i = 0 then basis [] else 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [lower, ih, apply_ite]

private theorem CD_stable (n : ℕ) :
    ∀ x ∈ orbit n, C x ∈ orbit n ∧ D x ∈ orbit n := by
  induction n with
  | zero =>
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, hm, i, rfl⟩
      have : m = 0 := by omega
      subst m
      simp [F, lower_empty, apply_ite, C, D]
    · simp
    · rintro x y _ _ ⟨hxC, hxD⟩ ⟨hyC, hyD⟩
      simpa only [map_add] using
        ⟨(orbit 0).add_mem hxC hyC, (orbit 0).add_mem hxD hyD⟩
    · rintro a x _ ⟨hxC, hxD⟩
      simpa only [map_smul] using ⟨(orbit 0).smul_mem a hxC, (orbit 0).smul_mem a hxD⟩
  | succ n ih =>
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, hm, i, rfl⟩
      by_cases h : m ≤ n
      · obtain ⟨hc, hd⟩ := ih _ (lower_mem_orbit h i)
        exact ⟨orbit_mono (Nat.le_succ n) hc, orbit_mono (Nat.le_succ n) hd⟩
      have : m = n+1 := by omega
      subst m
      have hF : F n ∈ orbit n := lower_mem_orbit (Nat.le_refl n) 0
      have hS (j : ℕ) : S j (F n) ∈ orbit (n+1) :=
        orbit_mono (Nat.le_succ n) (S_stable _ (fun _ hy => (ih _ hy).1)
          (fun _ hy => (ih _ hy).2) j _ hF)
      change C (lower i (T (F n))) ∈ _ ∧ D (lower i (T (F n))) ∈ _
      rw [C_lower_T, D_lower_T]
      exact ⟨(orbit (n+1)).add_mem (lower_mem_orbit (Nat.le_refl _) (i+1)) (hS i), hS (i+1)⟩
    · simp
    · rintro x y _ _ ⟨hxC, hxD⟩ ⟨hyC, hyD⟩
      simpa only [map_add] using
        ⟨(orbit (n+1)).add_mem hxC hyC, (orbit (n+1)).add_mem hxD hyD⟩
    · rintro a x _ ⟨hxC, hxD⟩
      simpa only [map_smul] using ⟨(orbit (n+1)).smul_mem a hxC, (orbit (n+1)).smul_mem a hxD⟩

private theorem CD_orbit (n : ℕ) (x : V) (hx : x ∈ orbit n) : C (D x) = D (C x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, _, i, rfl⟩
    cases m with
    | zero => simp [F, lower_empty, apply_ite, C, D]
    | succ n => exact CD_lower_T i (F n)
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro a x _ hx
    simp only [map_smul, hx]

private theorem K_CD (n : ℕ) (j : ℕ) (x : V) (hx : x ∈ orbit n) :
    K j (C x) = C (K j x) ∧ K j (D x) = D (K j x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [K_zero]
  | one => simp [K_one, CD_orbit n x hx]
  | more j ih ih' =>
    have hk := K_stable _ (fun _ hy => (CD_stable n _ hy).1)
      (fun _ hy => (CD_stable n _ hy).2)
    simp only [K_recurrence, ih.1, ih.2, ih'.1, ih'.2, map_sub,
      CD_orbit n _ (hk j _ hx), CD_orbit n _ (hk (j+1) _ hx), and_self]

private theorem cuts_commute (n i j : ℕ) (x : V) (hx : x ∈ orbit n) :
    K i (K j x) = K j (K i x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [K_zero]
  | one => simpa only [K_one] using (K_CD n i x hx).1
  | more j ih ih' =>
    have hk := K_stable _ (fun _ hy => (CD_stable n _ hy).1)
      (fun _ hy => (CD_stable n _ hy).2)
    rw [K_recurrence, map_sub, (K_CD n i _ (hk (j+1) _ hx)).1,
      (K_CD n i _ (hk j _ hx)).2, ih, ih', ← K_recurrence]

private theorem cut_tails_commute (n i k : ℕ) (x : V) (hx : x ∈ orbit n) :
    K k (S i x) = S i (K k x) := by
  classical
  let m := max (x.support.sup mass) ((K k x).support.sup mass)
  rw [S_finite_of_bound i x m (le_max_left _ _),
    S_finite_of_bound i (K k x) m (le_max_right _ _), map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j
  · simp only [ite_eq_left h, cuts_commute n k j x hx]
  · simp [h]

/-- The suffix-distribution identity at every positive level. -/
theorem suffix_distribution (n k : ℕ) :
    K k (B (F (n+1))) = S 0 (H k (F (n+1))) := by
  change K k (B (T (F n))) = S 0 (H k (T (F n)))
  rw [H_T, ← show lower 0 (T (F n)) = T (F n) from rfl, B_lower_T]
  exact cut_tails_commute n 0 k _ (lower_mem_orbit (Nat.le_refl n) 0)

/-- Ignoring the cost leaves one cut for each retained mass. -/
private theorem cuts_by_mass {M : Type} [AddCommMonoid M] (g : ℕ → M) (v : Blocks) :
    cuts (fun _ w => g (mass w)) v = ∑ r ∈ Finset.range (mass v + 1), g r := by
  induction v with
  | nil => simp [cuts, mass]
  | cons a v ih =>
    rw [cuts, ih]
    rw [show mass (a :: v) + 1 = (mass v + 1) + (a+1) by simp [mass]; omega,
      Finset.sum_range_add g (mass v + 1) (a+1), add_comm]
    congr 1
    rw [← Finset.sum_range_reflect (fun r => g ((mass v + 1) + r)) (a+1)]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    simp [mass]
    omega

noncomputable def headStep : Op := extend fun
  | [] => 0
  | a :: v => ∑ d ∈ Finset.range (a+1), basis (d :: (a-d) :: v)

noncomputable def tailStep : Op := extend fun
  | [] => 0
  | a :: v => P (a+1) (S 0 (basis v))

noncomputable def shifted : Op := extend (cuts fun j w => basis ((j+1) :: w))

noncomputable def seed : Op := extend fun
  | [] => basis [0]
  | _ :: _ => 0

private theorem T_split : T = headStep + shifted.comp B + seed := by
  apply basis_ext
  intro v
  cases v <;> simp [headStep, shifted, seed, cuts]

private theorem shifted_head (k : ℕ) (x : V) :
    H (k+1) (shifted x) = K k x := by
  have h : (H (k+1)).comp shifted = K k := by
    apply basis_ext
    intro v
    simp only [LinearMap.comp_apply, shifted, extend_basis, cuts_map, H_cons,
      Nat.add_left_inj, K, weighted_basis, ite_smul, one_smul, zero_smul]
  exact LinearMap.congr_fun h x

private theorem shifted_zero_head (x : V) : H 0 (shifted x) = 0 := by
  have h : (H 0).comp shifted = 0 := by
    apply basis_ext
    intro v
    simp [shifted, cuts_map]
  simpa using LinearMap.congr_fun h x

private theorem tail_head (k : ℕ) (x : V) :
    H (k+1) (tailStep x) = S 0 (H k x) := by
  have hP (b : ℕ) : (H (k+1)).comp (P (b+1)) =
      if b = k then LinearMap.id else 0 := by
    apply basis_ext
    intro v
    by_cases he : b = k <;> simp [he]
  have h : (H (k+1)).comp tailStep = (S 0).comp (H k) := by
    apply basis_ext
    intro v
    cases v with
    | nil => simp [tailStep]
    | cons b v =>
      simp only [LinearMap.comp_apply, tailStep, extend_basis, H_cons]
      change ((H (k+1)).comp (P (b+1))) (S 0 (basis v)) = _
      rw [hP]
      split_ifs <;> simp_all
  exact LinearMap.congr_fun h x

private theorem tail_zero_head (x : V) : H 0 (tailStep x) = 0 := by
  have hP (b : ℕ) : (H 0).comp (P (b+1)) = 0 := by
    apply basis_ext
    intro v
    simp
  have h : (H 0).comp tailStep = 0 := by
    apply basis_ext
    intro v
    cases v with
    | nil => simp [tailStep]
    | cons b v =>
      change H 0 (tailStep (basis (b :: v))) = _
      simp only [tailStep, extend_basis]
      change ((H 0).comp (P (b+1))) (S 0 (basis v)) = _
      rw [hP]
      rfl
  simpa using LinearMap.congr_fun h x

private theorem head_coeff (a : ℕ) (v : Blocks) (x : V) :
    H a x v = x (a :: v) := by
  have h : (Finsupp.lapply v).comp (H a) =
      (Finsupp.lapply (a :: v) : V →ₗ[ℤ] ℤ) := by
    apply basis_ext
    intro w
    cases w with
    | nil =>
      simp only [LinearMap.comp_apply, H_nil, Finsupp.lapply_apply, Finsupp.zero_apply]
      simp [basis]
    | cons b w =>
      simp only [LinearMap.comp_apply, H_cons, Finsupp.lapply_apply]
      by_cases he : b = a <;> simp [he, basis, Finsupp.single_apply]
  exact LinearMap.congr_fun h x

private theorem by_head {x y : V} (hnil : x [] = y []) (hcons : ∀ k, H k x = H k y) :
    x = y := by
  ext v
  cases v with
  | nil => exact hnil
  | cons a v => simpa only [head_coeff] using congrFun (congrArg DFunLike.coe (hcons a)) v

private theorem empty_coeff_shifted (x : V) : shifted x [] = 0 := by
  have h : (Finsupp.lapply [] : V →ₗ[ℤ] ℤ).comp shifted = 0 := by
    apply basis_ext
    intro v
    simp only [LinearMap.comp_apply, shifted, extend_basis, cuts_map]
    simp [basis]
  exact LinearMap.congr_fun h x

private theorem empty_coeff_tail (x : V) : tailStep x [] = 0 := by
  have hP (b : ℕ) : (Finsupp.lapply [] : V →ₗ[ℤ] ℤ).comp (P b) = 0 := by
    apply basis_ext
    intro v
    simp only [LinearMap.comp_apply, P_basis, Finsupp.lapply_apply, LinearMap.zero_apply]
    simp [basis]
  have h : (Finsupp.lapply [] : V →ₗ[ℤ] ℤ).comp tailStep = 0 := by
    apply basis_ext
    intro v
    cases v with
    | nil => simp [tailStep]
    | cons b v =>
      simp only [LinearMap.comp_apply, tailStep, extend_basis]
      change ((Finsupp.lapply [] : V →ₗ[ℤ] ℤ).comp (P (b+1))) (S 0 (basis v)) = _
      rw [hP]
      rfl
  exact LinearMap.congr_fun h x

private theorem seed_T (x : V) : seed (T x) = 0 := by
  have h : seed.comp T = 0 := by
    apply basis_ext
    intro v
    simp [cuts_map, seed]
  exact LinearMap.congr_fun h x

private theorem shifted_level (n : ℕ) : shifted (B (F (n+1))) = tailStep (F (n+1)) := by
  apply by_head
  · rw [empty_coeff_shifted, empty_coeff_tail]
  · intro k
    cases k with
    | zero => rw [shifted_zero_head, tail_zero_head]
    | succ k => rw [shifted_head, tail_head, suffix_distribution]

private theorem block_step (n : ℕ) : F (n+2) = headStep (F (n+1)) + tailStep (F (n+1)) := by
  change T (F (n+1)) = _
  rw [T_split]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, shifted_level]
  rw [show seed (F (n+1)) = 0 from seed_T (F n), add_zero]

abbrev Label := ℕ × ℕ

def label : Blocks → Label
  | [] => (0, 0)
  | a :: v => (mass v + 1, a + 1)

noncomputable def labels : V →ₗ[ℤ] Distribution Label :=
  extend fun v => basis (label v)

noncomputable def rule : Distribution Label →ₗ[ℤ] Distribution Label := extend fun (h,k) =>
  ∑ j : Fin h ⊕ Fin k, basis (childLabel h k j)

private theorem labels_head_tail : labels.comp (headStep + tailStep) = rule.comp labels := by
  apply basis_ext
  intro v
  cases v with
  | nil => simp [headStep, tailStep, labels, label, rule]
  | cons a v =>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, headStep, tailStep, labels,
      extend_basis, rule, label, map_add, map_sum, Fintype.sum_sum_type]
    have hhead :
        (∑ d ∈ Finset.range (a+1), basis (label (d :: (a-d) :: v))) =
        ∑ j : Fin (a+1), basis (childLabel (mass v+1) (a+1) (.inr j)) := by
      simp only [childLabel]
      rw [Fin.sum_univ_eq_sum_range (fun d => basis (mass v+1+(a+1)-d, d+1))]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      simp only [label, mass]
      congr 2
      omega
    have htail :
        labels (P (a+1) (S 0 (basis v))) =
        ∑ j : Fin (mass v+1), basis (childLabel (mass v+1) (a+1) (.inl j)) := by
      simp only [S, weighted_basis, Nat.zero_le, ite_true, one_smul, childLabel]
      rw [cuts_map, cuts_map, Fin.sum_univ_eq_sum_range (fun r => basis (r+1, a+1+1))]
      simp only [P_basis, labels, extend_basis, label]
      exact cuts_by_mass (fun r => basis (r+1, a+1+1)) v
    change (∑ d ∈ Finset.range (a+1), basis (label (d :: (a-d) :: v))) +
      labels (P (a+1) (S 0 (basis v))) = _
    rw [hhead, htail, add_comm]

noncomputable def semiLevel : ℕ → Distribution Label
  | 0 => basis (1, 1)
  | n+1 => rule (semiLevel n)

/-- Equality of every label multiplicity at size `n+1`. -/
theorem all_levels_labels (n : ℕ) : labels (F (n+1)) = semiLevel n := by
  induction n with
  | zero => simp [F, cuts, labels, label, mass, semiLevel]
  | succ n ih =>
    rw [semiLevel, ← ih, block_step]
    exact LinearMap.congr_fun labels_head_tail (F (n+1))

noncomputable def total {A : Type} : Distribution A →ₗ[ℤ] ℤ := extend fun _ => 1

noncomputable def descendants (d : ℕ) : Distribution Label →ₗ[ℤ] ℤ :=
  extend fun (h,k) => (treeCount d h k : ℤ)

private theorem descendants_zero : descendants 0 = total := by
  apply basis_ext
  rintro ⟨h,k⟩
  simp [descendants, treeCount, total]

private theorem descendants_step (d : ℕ) : (descendants d).comp rule = descendants (d+1) := by
  apply basis_ext
  rintro ⟨h,k⟩
  simp only [LinearMap.comp_apply, descendants, rule, extend_basis, map_sum, treeCount,
    Nat.cast_sum]

private theorem descendants_level (n d : ℕ) :
    descendants d (semiLevel n) = (treeCount (n+d) 1 1 : ℤ) := by
  induction n generalizing d with
  | zero => simp [semiLevel, descendants]
  | succ n ih =>
    rw [show descendants d (semiLevel (n+1)) = descendants (d+1) (semiLevel n)
      from LinearMap.congr_fun (descendants_step d) (semiLevel n), ih,
      show n+(d+1) = n+1+d by omega]

private theorem total_labels : total.comp labels = (total : V →ₗ[ℤ] ℤ) := by
  apply basis_ext
  intro v
  simp [total, labels]

def semiCount : ℕ → ℕ
  | 0 => 1
  | n+1 => treeCount n 1 1

/-- The ordered-block tree and the existing semi-Baxter rule have equal sizes at every level. -/
theorem all_levels_count (n : ℕ) : total (F n) = (semiCount n : ℤ) := by
  cases n with
  | zero => simp [F, total, semiCount]
  | succ n =>
    rw [← LinearMap.congr_fun total_labels (F (n+1)), LinearMap.comp_apply,
      all_levels_labels, ← descendants_zero, descendants_level, Nat.add_zero]
    rfl

end D5.S3.Combinatorics.Permutation.SemiBaxter.BlockDistribution
