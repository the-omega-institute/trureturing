/- GID: D5/S3/Arith/Additive/HooshmandProblem214c
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/HooshmandProblem214c
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Both full right subfactor algorithm number spectra occur in countably infinite abelian groups. -/

import D5.S3.Arith.Additive.HooshmandProblem214b
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Monotone.Basic

/-! # Hooshmand's Problem 2.14(c)

Separated integer heights realize prescribed differences. The finite cyclic axes
give every positive stopping index, and the integer axis permits an infinite
maximal run in one branch.
-/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandProblem214c

open D5.S3.Arith.Additive.HooshmandProblem214b
open scoped Pointwise

/-! ## Realizing prescribed differences -/

/-- A symmetric set containing zero and all nonzero heights is an exact difference set. -/
theorem exists_nonempty_sub_self_eq {H : Type*} [AddCommGroup H] [Countable H]
    (D : Set (H × ℤ)) (hzero : 0 ∈ D)
    (hneg : ∀ d ∈ D, -d ∈ D)
    (hheight : ∀ d : H × ℤ, d.2 ≠ 0 → d ∈ D) :
    ∃ A : Set (H × ℤ), A.Nonempty ∧ A - A = D := by
  have : Nonempty D := ⟨⟨0, hzero⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let d (n : ℕ) : H × ℤ := (e n).val
  let t (n : ℕ) : ℤ := (d n).2
  let width (n : ℕ) : ℤ := max (t n) (-t n)
  let s : ℕ → ℤ := Nat.rec 0 (fun n prev => prev + width n + 1)
  let x (n : ℕ) : H × ℤ := (0, s n + max 0 (-t n))
  let A : Set (H × ℤ) := {y | ∃ n, y = x n ∨ y = x n + d n}
  have hwidth (n : ℕ) : 0 ≤ width n := by
    dsimp [width]
    omega
  have hstep (n : ℕ) : s (n + 1) = s n + width n + 1 := rfl
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun n => by
    rw [hstep]
    have := hwidth n
    omega)
  have hbounds {n : ℕ} {y : H × ℤ} (hy : y = x n ∨ y = x n + d n) :
      s n ≤ y.2 ∧ y.2 ≤ s n + width n := by
    rcases hy with rfl | rfl
    · change s n ≤ s n + max 0 (-t n) ∧
        s n + max 0 (-t n) ≤ s n + max (t n) (-t n)
      omega
    · change s n ≤ s n + max 0 (-t n) + t n ∧
        s n + max 0 (-t n) + t n ≤ s n + max (t n) (-t n)
      omega
  have hseparate {m n : ℕ} {y z : H × ℤ} (hmn : m < n)
      (hy : y = x m ∨ y = x m + d m) (hz : z = x n ∨ z = x n + d n) :
      y.2 < z.2 := by
    have hbase := hs.monotone (Nat.succ_le_of_lt hmn)
    rw [hstep] at hbase
    have hy' := (hbounds hy).2
    have hz' := (hbounds hz).1
    omega
  have hd (n : ℕ) : d n ∈ D := (e n).property
  have hdiff (n : ℕ) : x n + d n - x n = d n := by
    rw [add_comm, add_sub_cancel_right]
  refine ⟨A, ⟨x 0, 0, Or.inl rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · intro u hu
    obtain ⟨y, ⟨m, hy⟩, z, ⟨n, hz⟩, rfl⟩ := Set.mem_sub.mp hu
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact hheight _ (sub_ne_zero.mpr (ne_of_lt (hseparate hlt hy hz)))
    · subst n
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simpa only [sub_self] using hzero
      · rw [← neg_sub, hdiff]
        exact hneg _ (hd m)
      · rw [hdiff]
        exact hd m
      · simpa only [sub_self] using hzero
    · exact hheight _ (sub_ne_zero.mpr (ne_of_gt (hseparate hgt hz hy)))
  · intro u hu
    obtain ⟨n, hn⟩ := he ⟨u, hu⟩
    refine Set.mem_sub.mpr ⟨x n + d n, ⟨n, Or.inr rfl⟩, x n, ⟨n, Or.inl rfl⟩, ?_⟩
    rw [hdiff]
    exact congrArg Subtype.val hn

/-! ## Greedy runs along coordinate axes -/

private abbrev Cyc (n : ℕ) := ZMod (n + 2)
private abbrev H := (Π₀ n : ℕ, Cyc n) × ℤ
private abbrev AddG := H × ℤ

private abbrev V : Option ℕ → Type
  | none => ℤ
  | some n => Cyc n

private instance (k : Option ℕ) : AddCommGroup (V k) := by cases k <;> infer_instance

private def axis (k : Option ℕ) : V k →+ AddG :=
  match k with
  | none =>
      { toFun := fun z => ((0, z), 0)
        map_zero' := rfl
        map_add' := fun _ _ => by simp }
  | some n =>
      { toFun := fun z => ((DFinsupp.single n z, 0), 0)
        map_zero' := by simp
        map_add' := fun _ _ => by simp [DFinsupp.single_add] }

private def coord (k : Option ℕ) : AddG → V k :=
  match k with
  | none => fun x => x.1.2
  | some n => fun x => x.1.1 n

private theorem coord_sub (k : Option ℕ) (x y : AddG) :
    coord k (x - y) = coord k x - coord k y := by
  cases k <;> rfl

private theorem coord_same (k : Option ℕ) (a : V k) : coord k (axis k a) = a := by
  cases k <;> simp [coord, axis]

private theorem coord_other {k l : Option ℕ} (h : k ≠ l) (a : V l) :
    coord k (axis l a) = 0 := by
  cases k <;> cases l
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact DFinsupp.single_eq_of_ne (fun e => h (congrArg some e))

private theorem axis_inj (k : Option ℕ) : Function.Injective (axis k) := by
  intro a c h
  simpa only [coord_same] using congrArg (coord k) h

private theorem axis_height (k : Option ℕ) (a : V k) : (axis k a).2 = 0 := by
  cases k <;> rfl

private def Allowed (b : Bool) (k : Option ℕ) : Prop := k = none → b = true

private def Forbidden (b : Bool) (x : AddG) : Prop :=
  ∃ k : Option ℕ, ∃ a : V k, Allowed b k ∧ a ≠ 0 ∧ x = axis k a

private theorem not_forbidden_zero (b : Bool) : ¬ Forbidden b 0 := by
  rintro ⟨k, a, _, ha, h⟩
  exact ha (axis_inj k (h.symm.trans (map_zero (axis k)).symm))

private theorem forbidden_neg {b : Bool} {x : AddG} (hx : Forbidden b x) :
    Forbidden b (-x) := by
  obtain ⟨k, a, hk, ha, rfl⟩ := hx
  exact ⟨k, -a, hk, neg_ne_zero.mpr ha, (map_neg (axis k) a).symm⟩

private theorem mixed {b : Bool} {k l : Option ℕ} (hkl : k ≠ l)
    {a : V k} {c : V l} (ha : a ≠ 0) (hc : c ≠ 0) :
    ¬ Forbidden b (axis k a - axis l c) := by
  rintro ⟨j, v, _, _, h⟩
  have hk : j = k := by
    by_contra hne
    have e := congrArg (coord k) h
    rw [coord_sub, coord_same, coord_other hkl, coord_other (Ne.symm hne), sub_zero] at e
    exact ha e
  have hl : j = l := by
    by_contra hne
    have e := congrArg (coord l) h
    rw [coord_sub, coord_other (Ne.symm hkl), coord_same, coord_other (Ne.symm hne), zero_sub] at e
    exact (neg_ne_zero.mpr hc) e
  exact hkl (hk.symm.trans hl)

/-- Right-translate membership is the complement of the forbidden-difference test. -/
private theorem translate {A : Set AddG} {b : Bool}
    (hA : A - A = {x | ¬ Forbidden b x}) (x g : AddG) :
    Multiplicative.ofAdd x ∈
      ((Multiplicative.toAdd ⁻¹' A)⁻¹ * (Multiplicative.toAdd ⁻¹' A)) *
        {Multiplicative.ofAdd g} ↔ ¬ Forbidden b (x - g) := by
  have hd : ¬ Forbidden b (x - g) ↔ x - g ∈ A - A := by rw [hA]; rfl
  rw [hd, Set.mem_sub]
  simp only [Set.mem_mul, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, h⟩
    rw [Set.mem_inv] at ha
    refine ⟨c.toAdd, hc, (a⁻¹).toAdd, ha, ?_⟩
    change a.toAdd + c.toAdd + g = x at h
    change c.toAdd - (-a.toAdd) = x - g
    rw [sub_neg_eq_add, add_comm]
    exact eq_sub_of_add_eq h
  · rintro ⟨c, hc, a, ha, h⟩
    refine ⟨_, ⟨(Multiplicative.ofAdd a)⁻¹, ?_, Multiplicative.ofAdd c, hc, rfl⟩, ?_⟩
    · rw [Set.mem_inv, inv_inv]
      exact ha
    · change -a + c + g = x
      rw [add_comm (-a) c, ← sub_eq_add_neg]
      exact eq_sub_iff_add_eq.mp h

private theorem axis_cover {b : Bool} {k : Option ℕ} {a₀ : V k} (ha₀ : a₀ ≠ 0)
    (x : AddG) : ∃ a : V k, ¬ Forbidden b (x - axis k a) := by
  classical
  by_cases hx : Forbidden b x
  · obtain ⟨l, c, _, hc, rfl⟩ := hx
    by_cases h : l = k
    · subst l
      exact ⟨c, by rw [sub_self]; exact not_forbidden_zero b⟩
    · exact ⟨a₀, mixed h hc ha₀⟩
  · exact ⟨0, by simpa using hx⟩

private theorem axis_run {ι : Type*} [LinearOrder ι] {A : Set AddG} {b : Bool}
    (hA : A - A = {x | ¬ Forbidden b x}) (k : Option ℕ) (hk : Allowed b k)
    (a₀ : V k) (ha₀ : a₀ ≠ 0) (e : ι ≃ V k) :
    let f : ι → Multiplicative AddG := fun i => Multiplicative.ofAdd (axis k (e i))
    Greedy (Multiplicative.toAdd ⁻¹' A) f ∧ Covers (Multiplicative.toAdd ⁻¹' A) f := by
  refine ⟨?_, ?_⟩
  · intro i j hij hm
    apply (translate hA _ _).mp hm
    exact ⟨k, e j - e i, hk, sub_ne_zero.mpr (e.injective.ne (ne_of_gt hij)),
      (map_sub (axis k) _ _).symm⟩
  · intro x
    obtain ⟨a, ha⟩ := axis_cover (b := b) ha₀ x.toAdd
    exact ⟨e.symm a, (translate hA x.toAdd _).mpr (by simpa only [e.apply_symm_apply] using ha)⟩

private theorem prefix_gap {ι : Type*} [LinearOrder ι] {A : Set AddG} {b : Bool}
    (hA : A - A = {x | ¬ Forbidden b x}) (k : Option ℕ) (hk : Allowed b k)
    (e : ι ≃ V k) {n j : ι} (hnj : n < j) :
    ∃ x : Multiplicative AddG, ∀ i ≤ n,
      x ∉ ((Multiplicative.toAdd ⁻¹' A)⁻¹ * (Multiplicative.toAdd ⁻¹' A)) *
        {Multiplicative.ofAdd (axis k (e i))} := by
  refine ⟨Multiplicative.ofAdd (axis k (e j)), ?_⟩
  intro i hi hm
  exact (translate hA _ _).mp hm
    ⟨k, e j - e i, hk, sub_ne_zero.mpr (e.injective.ne (ne_of_gt (lt_of_le_of_lt hi hnj))),
      (map_sub (axis k) _ _).symm⟩

/-- In the finite-axis branch, two choices fix the translated axis of the run. -/
private theorem no_infinite_false {A : Set AddG}
    (hA : A - A = {x | ¬ Forbidden false x}) :
    ¬ ∃ f : ℕ → Multiplicative AddG, Greedy (Multiplicative.toAdd ⁻¹' A) f := by
  classical
  rintro ⟨f, hf⟩
  let d (i : ℕ) := (f i).toAdd - (f 0).toAdd
  have pair {i j : ℕ} (hij : i < j) : Forbidden false ((f j).toAdd - (f i).toAdd) :=
    not_not.mp (fun h => hf hij ((translate hA _ _).mpr h))
  obtain ⟨k, a, hk, ha, hfirst⟩ := pair (show (0 : ℕ) < 1 by decide)
  have haxis (i : ℕ) : ∃ v : V k, d i = axis k v := by
    by_cases hi : i = 0
    · subst i
      exact ⟨0, by simp [d]⟩
    obtain ⟨l, c, _, hc, hcur⟩ := pair (Nat.pos_of_ne_zero hi)
    by_cases heq : l = k
    · subst l
      exact ⟨c, hcur⟩
    have hi1 : 1 < i := by
      have hne : i ≠ 1 := by
        intro e
        subst i
        have h := congrArg (coord l) (hcur.symm.trans hfirst)
        rw [coord_same, coord_other heq] at h
        exact hc h
      omega
    apply False.elim
    apply mixed heq hc ha (b := false)
    have hsub : (f i).toAdd - (f 1).toAdd = d i - d 1 :=
      (sub_sub_sub_cancel_right _ _ _).symm
    simpa only [hsub, show d i = axis l c from hcur, show d 1 = axis k a from hfirst]
      using pair hi1
  have hfin : Finite (V k) := by
    cases k with
    | none => cases hk rfl
    | some n => infer_instance
  let v : ℕ → V k := fun i => (haxis i).choose
  have hv (i : ℕ) : d i = axis k (v i) := (haxis i).choose_spec
  have hinj : Function.Injective v := by
    intro i j e
    have hd : d i = d j := (hv i).trans ((congrArg (axis k) e).trans (hv j).symm)
    have he : (f i).toAdd = (f j).toAdd := sub_left_inj.mp hd
    rcases lt_trichotomy i j with h | h | h
    · exact (not_forbidden_zero false (by simpa [he] using pair h)).elim
    · exact h
    · exact (not_forbidden_zero false (by simpa [he] using pair h)).elim
  exact @not_finite ℕ inferInstance (Finite.of_injective v hinj)

/-- Each Boolean branch realizes every positive finite stopping index on one subset.
An infinite run exists exactly in the true branch, which has a maximal infinite run. -/
theorem result (b : Bool) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Countable G) (_ : Infinite G) (A : Set G),
      A.Nonempty ∧
      (∀ N : ℕ, (∃ f : Fin (N + 1) → G, FiniteRSFA A N f) ↔ 1 ≤ N) ∧
      ((∃ f : ℕ → G, Greedy A f ∧
        ∀ n : ℕ, ∃ x : G, ∀ i ≤ n, x ∉ (A⁻¹ * A) * {f i}) ↔ b = true) ∧
      (b = true → ∃ f : ℕ → G, InfiniteMaximalRSFA A f) := by
  classical
  obtain ⟨A, hne, hA⟩ := exists_nonempty_sub_self_eq (H := H) {x | ¬ Forbidden b x}
    (not_forbidden_zero b) (fun x hx h => hx (by simpa using forbidden_neg h)) (by
      rintro x hx ⟨k, a, _, _, rfl⟩
      exact hx (axis_height k a))
  have hinfty : Infinite (Multiplicative AddG) :=
    Infinite.of_injective (fun z : ℤ => Multiplicative.ofAdd ((0, z) : AddG))
      (fun _ _ e => congrArg (fun g : Multiplicative AddG => g.toAdd.2) e)
  have hmax (hb : b = true) :
      ∃ f : ℕ → Multiplicative AddG, InfiniteMaximalRSFA (Multiplicative.toAdd ⁻¹' A) f := by
    let e : ℕ ≃ V none := (Denumerable.eqv ℤ).symm
    have hk : Allowed b none := fun _ => hb
    obtain ⟨hg, hc⟩ := axis_run hA none hk (1 : ℤ) one_ne_zero e
    exact ⟨_, fun _ _ h => e.injective (axis_inj none (congrArg Multiplicative.toAdd h)),
      hg, hc, fun n => prefix_gap hA none hk e (Nat.lt_succ_self n)⟩
  refine ⟨Multiplicative AddG, inferInstance, ?_, hinfty, Multiplicative.toAdd ⁻¹' A,
    ?_, ?_, ?_, hmax⟩
  · exact Multiplicative.toAdd.injective.countable
  · obtain ⟨a, ha⟩ := hne
    exact ⟨Multiplicative.ofAdd a, ha⟩
  · intro N
    constructor
    · rintro ⟨f, _, hcover, _⟩
      by_contra hN
      have hz : N = 0 := by omega
      subst N
      let g := (f 0).toAdd
      let a : V (some 0) := (1 : Cyc 0)
      have ha : a ≠ 0 := by decide
      obtain ⟨i, hi⟩ := hcover (Multiplicative.ofAdd (g + axis (some 0) a))
      have hi0 : i = 0 := Fin.ext (by omega)
      subst i
      apply (translate hA _ _).mp hi
      refine ⟨some 0, a, by simp [Allowed], ha, ?_⟩
      exact add_sub_cancel_left g _
    · intro hN
      let i := N - 1
      have hi : i + 2 = N + 1 := by omega
      let e : Fin (N + 1) ≃ V (some i) :=
        (finCongr hi.symm).trans (ZMod.finEquiv (i + 2)).toEquiv
      have hk : Allowed b (some i) := by simp [Allowed]
      have ha : (1 : Cyc i) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
        omega
      obtain ⟨hg, hc⟩ := axis_run hA (some i) hk (1 : Cyc i) ha e
      refine ⟨_, hg, hc, ?_⟩
      intro n hn
      exact prefix_gap hA (some i) hk e (j := Fin.last N) hn
  · constructor
    · rintro ⟨f, hf, _⟩
      cases b with
      | false => exact (no_infinite_false hA ⟨f, hf⟩).elim
      | true => rfl
    · intro hb
      obtain ⟨f, _, hg, _, hgap⟩ := hmax hb
      exact ⟨f, hg, hgap⟩

end D5.S3.Arith.Additive.HooshmandProblem214c
