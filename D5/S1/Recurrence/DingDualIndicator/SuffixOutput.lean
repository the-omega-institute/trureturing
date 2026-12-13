/- GID: D5/S1/Recurrence/DingDualIndicator/SuffixOutput
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/SuffixOutput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common kernel of the binary suffix outputs has dimension r - 1. -/

import D5.S1.Recurrence.DingDualIndicator.ResidueModel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The lifted residue blocks carry a linear output for each binary suffix.
The common kernel consists of the zero-sum combinations of paired B and C coordinates.
-/

open scoped BigOperators DirectSum

namespace D5.S1.Recurrence.DingDualIndicator

noncomputable section

/-- The digits act in the order in which they are read. -/
def wordEnd (r : ℕ) : List Bool → Module.End ℚ (StateSpace r)
  | [] => 1
  | d :: w => wordEnd r w * (if d then stepRight r else stepLeft r)

/-- Read the first coordinate after applying a binary suffix. -/
def wordOutput (r : ℕ) (w : List Bool) : Module.Dual ℚ (StateSpace r) :=
  (readState r).comp (wordEnd r w)

/-- Collect the outputs of all binary suffixes. -/
def outputMap (r : ℕ) : StateSpace r →ₗ[ℚ] (List Bool → ℚ) :=
  LinearMap.pi (wordOutput r)

@[simp] private theorem mem_ker_outputMap {r : ℕ} {v : StateSpace r} :
    v ∈ (outputMap r).ker ↔ ∀ w, wordOutput r w v = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h w => congrFun h w, fun h => funext h⟩

/-! ## Block coordinates under a right step -/

private def pairAt {r : ℕ} (k : Block r) : StateSpace r →ₗ[ℚ] (ℚ × ℚ) :=
  k.space.subtype.comp (DirectSum.component ℚ (Block r) (fun k => ↥k.space) k)

@[simp] private theorem pairAt_injectBlock {r : ℕ} (k l : Block r) (v : l.space) :
    pairAt k (injectBlock l v) = if l = k then (v : ℚ × ℚ) else 0 := by
  by_cases h : l = k
  · subst l
    simp [pairAt, injectBlock]
  · simp [pairAt, injectBlock, DirectSum.component.of, h]

private theorem stateSpace_ext {r : ℕ} {v w : StateSpace r}
    (h : ∀ k, pairAt k v = pairAt k w) : v = w := by
  apply DirectSum.ext_component ℚ
  intro k
  exact Subtype.ext (h k)

private theorem blockMap_ext {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : StateSpace r →ₗ[ℚ] M}
    (h : ∀ (k : Block r) (p : k.space), f (injectBlock k p) = g (injectBlock k p)) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro k
  ext p : 1
  exact h k p

private abbrev cBlock {r : ℕ} (j : Fin r) : Block r := .C j.castSucc
private abbrev terminalBlock (r : ℕ) : Block r := .C (Fin.last r)

private def shear : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)

private def doubleFirst : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  ((2 : ℚ) • LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.snd ℚ ℚ ℚ)

private theorem pair_zero : (0 : ℚ × ℚ) = (0, 0) := rfl

@[simp] private theorem shear_apply (p : ℚ × ℚ) : shear p = (p.1 + p.2, p.2) := rfl
@[simp] private theorem doubleFirst_apply (p : ℚ × ℚ) : doubleFirst p = (2 * p.1, p.2) := rfl

private theorem right_pairAt_injectBlock {r : ℕ} (k l : Block r) (v : l.space) :
    pairAt k (stepRight r (injectBlock l v)) =
      if l.nextRight = k then l.rightLinear v else 0 := by
  rw [stepRight_injectBlock, pairAt_injectBlock]
  rfl

/-- Keep the A and C blocks and erase the B blocks. -/
private def keepPairs (r : ℕ) : Module.End ℚ (StateSpace r) :=
  DirectSum.toModule ℚ (Block r) (StateSpace r) (fun k =>
    match k with
    | .A i j h => injectBlock (.A i j h)
    | .C j => injectBlock (.C j)
    | .B _ => 0)

@[simp] private theorem keepPairs_injectBlock {r : ℕ} (k : Block r) (v : k.space) :
    keepPairs r (injectBlock k v) = match k, v with
      | .B _, _ => 0
      | k, v => injectBlock k v := by
  cases k <;> simp [keepPairs, injectBlock]

private theorem pairAt_keepPairs {r : ℕ} (k : Block r) (v : StateSpace r) :
    pairAt k (keepPairs r v) = (match k with
      | .B _ => 0
      | _ => pairAt k v) := by
  have h : (pairAt k).comp (keepPairs r) = (match k with
      | .B _ => 0
      | _ => pairAt k) := by
    apply blockMap_ext
    intro l p
    cases l <;> cases k <;> simp [pairAt_injectBlock]
  have he := congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h
  cases k <;> exact he

private theorem keepPairs_eq_self {r : ℕ} {v : StateSpace r}
    (h : ∀ i, pairAt (.B i) v = 0) : keepPairs r v = v := by
  apply stateSpace_ext
  intro k
  rw [pairAt_keepPairs]
  cases k with
  | B i => exact (h i).symm
  | A | C => rfl

private theorem pairAt_B_right {r : ℕ} (i : Fin r) (v : StateSpace r) :
    pairAt (.B i) (stepRight r v) = 0 := by
  have h : (pairAt (.B i)).comp (stepRight r) = 0 := by
    apply blockMap_ext
    intro k p
    rw [LinearMap.comp_apply, right_pairAt_injectBlock]
    cases k <;> simp only [Block.nextRight] <;> split <;> simp
  exact congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h

private theorem right_C_nonterminal {r : ℕ} (j : Fin r) (v : StateSpace r) :
    pairAt (cBlock j) (stepRight r v) =
      doubleFirst (pairAt (.A ⟨r - 1, by have := j.isLt; omega⟩ j
        (by change j.val ≤ r - 1; omega)) v) := by
  let i : Fin r := ⟨r - 1, by have := j.isLt; omega⟩
  have hji : j ≤ i := by change j.val ≤ r - 1; omega
  have h : (pairAt (cBlock j)).comp (stepRight r) =
      doubleFirst.comp (pairAt (.A i j hji)) := by
    apply blockMap_ext
    intro k p
    simp only [LinearMap.comp_apply, right_pairAt_injectBlock, pairAt_injectBlock]
    cases k with
    | C k =>
      have hn : k.val = r → k ≠ j.castSucc := by
        intro hk he
        have hh := congrArg Fin.val he
        simp at hh
        omega
      by_cases hk : k.val < r
      · simp [Block.nextRight, hk, pair_zero]
      · simp [Block.nextRight, hk, hn (by omega : k.val = r), pair_zero]
    | A k l hkl =>
      have hs : k.val + 1 < r ↔ k ≠ i := by
        simp only [Ne, Fin.ext_iff, i]
        omega
      by_cases hk : k.val + 1 < r
      · simp [Block.nextRight, hk, hs.mp hk, pair_zero]
      · have he : k = i := by
          apply Fin.ext
          change k.val = r - 1
          omega
        subst k
        by_cases hl : l = j
        · subst l
          have he : (⟨j.val, by omega⟩ : Fin (r + 1)) = j.castSucc := rfl
          simp [Block.nextRight, hk, he, Block.rightLinear, Block.oddLinear]
        · have hn : (⟨l.val, by omega⟩ : Fin (r + 1)) ≠ j.castSucc :=
            fun h => hl (Fin.ext (congrArg (fun i : Fin (r + 1) => i.val) h))
          simp [Block.nextRight, hk, hl, hn, pair_zero]
    | B k =>
      have hn : (⟨r, by omega⟩ : Fin (r + 1)) ≠ j.castSucc := by
        intro he
        have hh := congrArg Fin.val he
        simp at hh
        omega
      by_cases hk : k.val + 1 < r
      · simp [Block.nextRight, hk, pair_zero]
      · simp [Block.nextRight, hk, hn, pair_zero]
  exact congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h

private theorem right_A_offDiagonal {r : ℕ} (i j : Fin r) (hi : i.val + 1 < r)
    (hji : j ≤ i) (v : StateSpace r) :
    pairAt (.A ⟨i.val + 1, hi⟩ j (by change j.val ≤ i.val + 1; exact Nat.le_succ_of_le hji))
        (stepRight r v) = doubleFirst (pairAt (.A i j hji) v) := by
  let i' : Fin r := ⟨i.val + 1, hi⟩
  have hji' : j ≤ i' := Nat.le_succ_of_le hji
  have hne : i' ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change i.val + 1 = j.val at hh
    change j.val ≤ i.val at hji
    omega
  have h : (pairAt (.A i' j hji')).comp (stepRight r) =
      doubleFirst.comp (pairAt (.A i j hji)) := by
    apply blockMap_ext
    intro k p
    simp only [LinearMap.comp_apply, right_pairAt_injectBlock, pairAt_injectBlock]
    cases k with
    | C k =>
      by_cases hk : k.val < r
      · let d : Fin r := ⟨k.val, hk⟩
        have hh : ¬ (d = i' ∧ d = j) := fun ⟨ha, hb⟩ => hne (ha.symm.trans hb)
        simp [Block.nextRight, hk, ← show d = ⟨k.val, hk⟩ from rfl, hh, pair_zero]
      · simp [Block.nextRight, hk, pair_zero]
    | A k l hkl =>
      by_cases hk : k.val + 1 < r
      · have he : (⟨k.val + 1, hk⟩ : Fin r) = i' ↔ k = i := by
          simp only [Fin.ext_iff, i']
          omega
        by_cases hki : k = i <;> by_cases hlj : l = j <;>
          simp [Block.nextRight, hk, hi, he, hki, hlj, i', Block.rightLinear, Block.oddLinear,
            pair_zero]
      · have hki : k ≠ i := fun he => hk (he.symm ▸ hi)
        simp [Block.nextRight, hk, hki, pair_zero]
    | B k =>
      by_cases hk : k.val + 1 < r
      · let d : Fin r := ⟨k.val + 1, hk⟩
        have hh : ¬ (d = i' ∧ d = j) := fun ⟨ha, hb⟩ => hne (ha.symm.trans hb)
        simp [Block.nextRight, hk, ← show d = ⟨k.val + 1, hk⟩ from rfl, hh, pair_zero]
      · simp [Block.nextRight, hk, pair_zero]
  exact congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h

private theorem right_A_diagonal {r : ℕ} (j : Fin r) {v : StateSpace r}
    (hv : ∀ i, pairAt (.B i) v = 0) :
    pairAt (.A j j le_rfl) (stepRight r v) = shear (pairAt (cBlock j) v) := by
  have h : (pairAt (.A j j le_rfl)).comp ((stepRight r).comp (keepPairs r)) =
      shear.comp ((pairAt (cBlock j)).comp (keepPairs r)) := by
    apply blockMap_ext
    intro k p
    simp only [LinearMap.comp_apply]
    cases k with
    | C k =>
      simp only [keepPairs_injectBlock, right_pairAt_injectBlock, pairAt_injectBlock]
      by_cases hk : k.val < r
      · have he : (⟨k.val, hk⟩ : Fin r) = j ↔ k = j.castSucc := by
          simp only [Fin.ext_iff, Fin.val_castSucc]
        by_cases hkj : k = j.castSucc <;>
          simp [Block.nextRight, hk, he, hkj, Block.rightLinear, Block.oddLinear, pair_zero]
      · have hkj : k ≠ j.castSucc := by
          intro he
          subst k
          exact hk j.isLt
        simp [Block.nextRight, hk, hkj, pair_zero]
    | A i k hki =>
      simp only [keepPairs_injectBlock, right_pairAt_injectBlock, pairAt_injectBlock]
      by_cases hi : i.val + 1 < r
      · have hn : ¬ ((⟨i.val + 1, hi⟩ : Fin r) = j ∧ k = j) := by
          rintro ⟨he, rfl⟩
          have h₁ := congrArg Fin.val he
          change i.val + 1 = k.val at h₁
          change k.val ≤ i.val at hki
          omega
        simp [Block.nextRight, hi, hn, pair_zero]
      · simp [Block.nextRight, hi, pair_zero]
    | B _ => simp [pair_zero]
  simpa only [LinearMap.comp_apply, keepPairs_eq_self hv] using
    congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h

private theorem right_C_terminal {r : ℕ} {v : StateSpace r} (hv : ∀ i, pairAt (.B i) v = 0) :
    pairAt (terminalBlock r) (stepRight r v) = shear (pairAt (terminalBlock r) v) := by
  have h : (pairAt (terminalBlock r)).comp ((stepRight r).comp (keepPairs r)) =
      shear.comp ((pairAt (terminalBlock r)).comp (keepPairs r)) := by
    apply blockMap_ext
    intro k p
    simp only [LinearMap.comp_apply]
    cases k with
    | C k =>
      simp only [keepPairs_injectBlock, right_pairAt_injectBlock, pairAt_injectBlock]
      by_cases hk : k.val < r
      · have hne : k ≠ Fin.last r := by
          intro he
          subst k
          exact (Nat.lt_irrefl r) hk
        simp [Block.nextRight, hk, hne, pair_zero]
      · have he : k = Fin.last r := Fin.ext (by simpa using (show k.val = r by omega))
        subst k
        simp [Block.nextRight, Block.rightLinear, Block.oddLinear]
    | A i j hji =>
      have hn : (⟨j.val, by omega⟩ : Fin (r + 1)) ≠ Fin.last r := by
        intro he
        have hh := congrArg Fin.val he
        simp at hh
        omega
      simp only [keepPairs_injectBlock, right_pairAt_injectBlock, pairAt_injectBlock]
      by_cases hi : i.val + 1 < r <;> simp [Block.nextRight, hi, hn, pair_zero]
    | B _ => simp [pair_zero]
  simpa only [LinearMap.comp_apply, keepPairs_eq_self hv] using
    congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h

/-! ## Right-step arrivals and returns -/

private def runRight (r t : ℕ) : Module.End ℚ (StateSpace r) := stepRight r ^ t

@[simp] private theorem runRight_zero (r : ℕ) (v : StateSpace r) : runRight r 0 v = v := rfl

private theorem runRight_add (r a b : ℕ) (v : StateSpace r) :
    runRight r (a + b) v = runRight r a (runRight r b v) := by
  simp [runRight, pow_add, Module.End.mul_apply]

@[simp] private theorem runRight_one (r : ℕ) (v : StateSpace r) :
    runRight r 1 v = stepRight r v := by simp [runRight]

private theorem runRight_succ (r t : ℕ) (v : StateSpace r) :
    runRight r (t + 1) v = runRight r t (stepRight r v) := by
  rw [runRight_add, runRight_one]

private theorem pairAt_B_runRight {r : ℕ} {v : StateSpace r} (h : ∀ i, pairAt (.B i) v = 0)
    (t : ℕ) (i : Fin r) : pairAt (.B i) (runRight r t v) = 0 := by
  cases t with
  | zero => simpa only [runRight_zero] using h i
  | succ t =>
    rw [show t + 1 = 1 + t by omega, runRight_add, runRight_one, pairAt_B_right]

private def lastAIndex {r : ℕ} (j : Fin r) : Fin r :=
  ⟨r - 1, by have := j.isLt; omega⟩

/-- Phase A(i,j) reaches C(j) after exactly r-i steps, each doubling x. -/
private theorem pairAt_A_arrival {r : ℕ} (i j : Fin r) (hji : j ≤ i) (v : StateSpace r) :
    pairAt (cBlock j) (runRight r (r - i.val) v) =
      ((2 : ℚ) ^ (r - i.val) * (pairAt (.A i j hji) v).1, (pairAt (.A i j hji) v).2) := by
  generalize hd : r - i.val = d
  induction d using Nat.strong_induction_on generalizing i v with
  | h d ih =>
    by_cases hi : i.val + 1 < r
    · let i' : Fin r := ⟨i.val + 1, hi⟩
      have hji' : j ≤ i' := Nat.le_succ_of_le hji
      have he : d = (r - i'.val) + 1 := by dsimp [i']; omega
      have hlt : r - i'.val < d := by omega
      rw [he, runRight_succ, ih _ hlt i' hji' (stepRight r v) rfl,
        right_A_offDiagonal i j hi hji v, doubleFirst_apply, pow_succ]
      simp only [mul_assoc]
    · have he : d = 1 := by omega
      have hil : i = lastAIndex j := by
        apply Fin.ext
        change i.val = r - 1
        omega
      subst i
      rw [he, runRight_one, right_C_nonterminal, doubleFirst_apply, pow_one]
      rfl

private def period {r : ℕ} (j : Fin (r + 1)) : ℕ := r - j.val + 1

@[simp] private theorem period_castSucc {r : ℕ} (j : Fin r) :
    period j.castSucc = r - j.val + 1 := rfl

@[simp] private theorem period_last (r : ℕ) : period (Fin.last r) = 1 := by simp [period]

/-- The full turn starts with the shear and then doubles the first coordinate
at each remaining step. -/
private theorem pairAt_C_turn {r : ℕ} {v : StateSpace r} (h : ∀ i, pairAt (.B i) v = 0)
    (j : Fin (r + 1)) :
    pairAt (.C j) (runRight r (period j) v) =
      ((2 : ℚ) ^ (period j - 1) * ((pairAt (.C j) v).1 + (pairAt (.C j) v).2),
        (pairAt (.C j) v).2) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [period_last, runRight_one, right_C_terminal h]
    simp [terminalBlock]
  · rw [period_castSucc, runRight_succ, pairAt_A_arrival k k le_rfl,
      right_A_diagonal k h, shear_apply, Nat.add_sub_cancel]

/-- Before the first positive return to C(j), the C coordinate reads an
initial A phase. It therefore vanishes on vectors supported on C. -/
private theorem pairAt_C_before_turn {r : ℕ} {v : StateSpace r}
    (hA : ∀ (i j : Fin r) (hji : j ≤ i), pairAt (.A i j hji) v = 0)
    (j : Fin (r + 1)) {t : ℕ} (ht : 0 < t) (hlt : t < period j) :
    pairAt (.C j) (runRight r t v) = 0 := by
  by_cases hj : j.val < r
  · let k : Fin r := ⟨j.val, hj⟩
    let i : Fin r := ⟨r - t, by unfold period at hlt; omega⟩
    have hki : k ≤ i := by
      change j.val ≤ r - t
      unfold period at hlt
      omega
    have he : r - i.val = t := by dsimp [i]; unfold period at hlt; omega
    have harr := pairAt_A_arrival i k hki v
    rw [he, hA i k hki] at harr
    change pairAt (.C j) (runRight r t v) = (0, 0)
    simpa [cBlock, k] using harr
  · have he : j = Fin.last r := Fin.ext (by simpa using (show j.val = r by omega))
    rw [he, period_last] at hlt
    omega

/-- A C coordinate that starts at zero stays zero for a C-supported state. -/
private theorem pairAt_C_runRight_eq_zero {r : ℕ} {v : StateSpace r}
    (hA : ∀ (i j : Fin r) (hji : j ≤ i), pairAt (.A i j hji) v = 0)
    (hB : ∀ i, pairAt (.B i) v = 0) (j : Fin (r + 1)) (hj : pairAt (.C j) v = 0)
    (t : ℕ) : pairAt (.C j) (runRight r t v) = 0 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simpa only [runRight_zero] using hj
    by_cases hlt : t < period j
    · exact pairAt_C_before_turn hA j ht hlt
    · have hp : 0 < period j := Nat.succ_pos _
      have hdec : t - period j < t := by omega
      calc
        _ = pairAt (.C j) (runRight r (period j + (t - period j)) v) :=
          congrArg (fun n => pairAt (.C j) (runRight r n v)) (by omega)
        _ = 0 := by
          rw [runRight_add, pairAt_C_turn (pairAt_B_runRight hB _), ih _ hdec]
          simp

/-! ## Recovery of the first coordinates -/

private def putC {r : ℕ} (j : Fin (r + 1)) : (ℚ × ℚ) →ₗ[ℚ] StateSpace r :=
  (injectBlock (.C j)).comp ((LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)).codRestrict _
    (fun _ => Submodule.mem_top))

private def putB {r : ℕ} (i : Fin r) : ℚ →ₗ[ℚ] StateSpace r :=
  (injectBlock (.B i)).comp
    (((LinearMap.id : ℚ →ₗ[ℚ] ℚ).prod ((2 : ℚ) • LinearMap.id)).codRestrict _
      (fun x => by change 2 * x = 2 * x; rfl))

@[simp] private theorem pairAt_putC {r : ℕ} (k : Block r) (j : Fin (r + 1)) (p : ℚ × ℚ) :
    pairAt k (putC j p) = if .C j = k then p else 0 := by
  unfold putC
  rw [LinearMap.comp_apply, pairAt_injectBlock]
  rfl

@[simp] private theorem pairAt_putB {r : ℕ} (k : Block r) (i : Fin r) (x : ℚ) :
    pairAt k (putB i x) = if .B i = k then (x, 2 * x) else 0 := by
  unfold putB
  rw [LinearMap.comp_apply, pairAt_injectBlock]
  rfl

private def leftDifference (r : ℕ) : Module.End ℚ (StateSpace r) :=
  stepLeft r * stepLeft r - stepLeft r

@[simp] private theorem leftDifference_apply {r : ℕ} (v : StateSpace r) :
    leftDifference r v = stepLeft r (stepLeft r v) - stepLeft r v := rfl

private theorem left_C {r : ℕ} (j : Fin (r + 1)) (p : ℚ × ℚ) :
    stepLeft r (putC j p) = putC j (p.1, p.1 + p.2) := by
  change stepLeft r (injectBlock (.C j) ⟨p, _⟩) = _
  rw [stepLeft_injectBlock]
  rfl

private theorem left_A {r : ℕ} (i j : Fin r) (hji : j ≤ i) (p : (Block.A i j hji).space) :
    stepLeft r (injectBlock (.A i j hji) p) = putB i (p.val.1) := by
  rw [stepLeft_injectBlock]
  rfl

@[simp] private theorem left_putB {r : ℕ} (i : Fin r) (x : ℚ) :
    stepLeft r (putB i x) = putB i x := by
  change stepLeft r (injectBlock (.B i) ⟨(x, 2 * x), _⟩) = _
  rw [stepLeft_injectBlock]
  rfl

private theorem leftDifference_putC {r : ℕ} (j : Fin (r + 1)) (p : ℚ × ℚ) :
    leftDifference r (putC j p) = putC j (0, p.1) := by
  rw [leftDifference_apply, left_C, left_C, ← map_sub]
  congr 1
  apply Prod.ext
  · exact sub_self _
  · change p.1 + (p.1 + p.2) - (p.1 + p.2) = p.1
    ring

private theorem leftDifference_inject {r : ℕ} (k : Block r) (p : k.space) :
    leftDifference r (injectBlock k p) =
      match k with
      | .C j => putC j (0, p.val.1)
      | _ => 0 := by
  cases k with
  | C j => exact leftDifference_putC j p.val
  | A i j hji =>
    rw [leftDifference_apply, left_A, left_putB, sub_self]
  | B i =>
    have he : injectBlock (.B i) p = putB i p.val.1 := by
      change injectBlock (.B i) p = injectBlock (.B i) ⟨(p.val.1, 2 * p.val.1), _⟩
      congr 1
      exact Subtype.ext (Prod.ext rfl ((mem_slopeTwo p.val).mp p.property))
    rw [he]
    simp

private def verticalize : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (0 : (ℚ × ℚ) →ₗ[ℚ] ℚ).prod (LinearMap.fst ℚ ℚ ℚ)

private theorem pairAt_leftDifference {r : ℕ} (k : Block r) (v : StateSpace r) :
    pairAt k (leftDifference r v) = match k with
      | .C _ => (0, (pairAt k v).1)
      | _ => 0 := by
  have h : (pairAt k).comp (leftDifference r) =
      match k with
      | .C _ => verticalize.comp (pairAt k)
      | _ => 0 := by
    apply blockMap_ext
    intro l p
    simp only [LinearMap.comp_apply, leftDifference_inject]
    cases k <;> cases l
    all_goals try solve
      | simp [verticalize, pairAt_injectBlock]
      | simp [verticalize, pairAt_injectBlock]
        rfl
    rename_i a b
    by_cases he : b = a
    · simp [verticalize, pairAt_injectBlock, he]
    · simp [verticalize, pairAt_injectBlock, he]
      rfl
  have he := congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ × ℚ => f v) h
  cases k <;> exact he

private theorem read_right_putC {r : ℕ} (j : Fin (r + 1)) (p : ℚ × ℚ) :
    readState r (stepRight r (putC j p)) = p.1 + p.2 := by
  change readState r (stepRight r (injectBlock (.C j) ⟨p, _⟩)) = _
  rw [stepRight_injectBlock, readState_injectBlock]
  rfl

private theorem read_right_leftDifference {r : ℕ} (v : StateSpace r) :
    readState r (stepRight r (leftDifference r v)) =
      ∑ j : Fin (r + 1), (pairAt (.C j) v).1 := by
  let first (j : Fin (r + 1)) :=
    (LinearMap.fst ℚ ℚ ℚ).comp (pairAt (.C j))
  have h : (readState r).comp ((stepRight r).comp (leftDifference r)) = ∑ j, first j := by
    apply blockMap_ext
    intro k p
    simp only [LinearMap.comp_apply, leftDifference_inject, LinearMap.sum_apply, first]
    cases k with
    | A i j hji => simp [pairAt_injectBlock]
    | B i => simp [pairAt_injectBlock]
    | C j =>
      simp only [read_right_putC, zero_add, pairAt_injectBlock, Block.C.injEq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.fst_apply, first] using
    congrArg (fun f : StateSpace r →ₗ[ℚ] ℚ => f v) h

private theorem outputKer_left {r : ℕ} {v : StateSpace r} (h : v ∈ (outputMap r).ker) :
    stepLeft r v ∈ (outputMap r).ker := by
  rw [mem_ker_outputMap] at h ⊢
  intro w
  exact h (false :: w)

private theorem outputKer_right {r : ℕ} {v : StateSpace r} (h : v ∈ (outputMap r).ker) :
    stepRight r v ∈ (outputMap r).ker := by
  rw [mem_ker_outputMap] at h ⊢
  intro w
  exact h (true :: w)

private theorem outputKer_runRight {r : ℕ} {v : StateSpace r} (h : v ∈ (outputMap r).ker)
    (t : ℕ) : runRight r t v ∈ (outputMap r).ker := by
  induction t with
  | zero => simpa only [runRight_zero] using h
  | succ t ih => rw [show t + 1 = 1 + t by omega, runRight_add, runRight_one]
                 exact outputKer_right ih

private theorem outputKer_leftDifference {r : ℕ} {v : StateSpace r}
    (h : v ∈ (outputMap r).ker) : leftDifference r v ∈ (outputMap r).ker := by
  rw [leftDifference_apply]
  exact Submodule.sub_mem (R := ℚ) (M := StateSpace r) (outputMap r).ker
    (x := stepLeft r (stepLeft r v)) (y := stepLeft r v)
    (outputKer_left (outputKer_left h)) (outputKer_left h)

private theorem readState_eq_zero_of_outputKer {r : ℕ} {v : StateSpace r}
    (h : v ∈ (outputMap r).ker) : readState r v = 0 :=
  mem_ker_outputMap.mp h []

/-- The first-return observations are triangular in the positive return times. -/
private theorem vertical_eq_zero_of_outputKer {r : ℕ} {v : StateSpace r}
    (h : v ∈ (outputMap r).ker)
    (hA : ∀ (i j : Fin r) (hji : j ≤ i), pairAt (.A i j hji) v = 0)
    (hB : ∀ i, pairAt (.B i) v = 0)
    (hX : ∀ j : Fin (r + 1), (pairAt (.C j) v).1 = 0) : v = 0 := by
  have hC (d : ℕ) : ∀ j : Fin (r + 1), period j = d → pairAt (.C j) v = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj
      have hd : 0 < d := hj ▸ Nat.succ_pos _
      have hother (k : Fin (r + 1)) (hk : k ≠ j) :
          pairAt (.C k) (runRight r d v) = 0 := by
        rcases lt_trichotomy (period k) d with hk' | hk' | hk'
        · exact pairAt_C_runRight_eq_zero hA hB k (ih _ hk' k rfl) d
        · exfalso
          apply hk
          apply Fin.ext
          unfold period at hj hk'
          omega
        · exact pairAt_C_before_turn hA k hd hk'
      have hs := readState_eq_zero_of_outputKer (outputKer_right
        (outputKer_leftDifference (outputKer_runRight h d)))
      rw [read_right_leftDifference, Finset.sum_eq_single j] at hs
      · rw [← hj, pairAt_C_turn hB, hX j, zero_add] at hs
        have hY := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (by norm_num))
        exact Prod.ext (hX j) hY
      · intro k _ hk
        rw [hother k hk]
        rfl
      · simp
  apply stateSpace_ext
  intro k
  rw [map_zero]
  cases k with
  | C j => exact hC _ j rfl
  | A i j hji => exact hA i j hji
  | B i => exact hB i

/-- Every C first coordinate is observable after every right iterate. -/
private theorem C_first_eq_zero_of_outputKer {r : ℕ} {v : StateSpace r}
    (h : v ∈ (outputMap r).ker) (t : ℕ) (j : Fin (r + 1)) :
    (pairAt (.C j) (runRight r t v)).1 = 0 := by
  let u := runRight r t v
  have hz : leftDifference r u = 0 :=
    vertical_eq_zero_of_outputKer (outputKer_leftDifference (outputKer_runRight h t))
      (fun i k hik => pairAt_leftDifference (.A i k hik) u)
      (fun i => pairAt_leftDifference (.B i) u)
      (fun k => congrArg Prod.fst (pairAt_leftDifference (.C k) u))
  have hv := pairAt_leftDifference (.C j) u
  rw [hz, map_zero] at hv
  exact (congrArg Prod.snd hv).symm

/-- With B removed, the first arrivals recover the A coordinates and the
full turns recover the second C coordinates. -/
private theorem core_eq_zero_of_C_first {r : ℕ} {v : StateSpace r}
    (hB : ∀ i, pairAt (.B i) v = 0)
    (h : ∀ t (j : Fin (r + 1)), (pairAt (.C j) (runRight r t v)).1 = 0) : v = 0 := by
  have hC (t : ℕ) (j : Fin (r + 1)) : pairAt (.C j) (runRight r t v) = 0 := by
    have hturn := h (period j + t) j
    rw [runRight_add, pairAt_C_turn (pairAt_B_runRight hB t), h t j, zero_add] at hturn
    exact Prod.ext (h t j) ((mul_eq_zero.mp hturn).resolve_left (pow_ne_zero _ (by norm_num)))
  apply stateSpace_ext
  intro k
  rw [map_zero]
  cases k with
  | B i => exact hB i
  | C j => simpa only [runRight_zero] using hC 0 j
  | A i j hji =>
    have har := pairAt_A_arrival i j hji v
    rw [show cBlock j = Block.C j.castSucc by rfl, hC (r - i.val) j.castSucc] at har
    have hx := (congrArg Prod.fst har).symm
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (by norm_num)))
      (congrArg Prod.snd har).symm

/-! ## Exact kernel of the suffix-output map -/

/-- One B amplitude paired with its cancelling vertical C coordinate. -/
private def hiddenBasis {r : ℕ} (i : Fin r) : StateSpace r :=
  putB i 1 - putC i.succ (0, 2)

private def hidden (r : ℕ) : (Fin r → ℚ) →ₗ[ℚ] StateSpace r :=
  ∑ i : Fin r, (LinearMap.proj i).smulRight (hiddenBasis i)

private def sumB (r : ℕ) : Module.Dual ℚ (Fin r → ℚ) :=
  ∑ i : Fin r, LinearMap.proj i

@[simp] private theorem hidden_apply {r : ℕ} (c : Fin r → ℚ) :
    hidden r c = ∑ i : Fin r, c i • hiddenBasis i := by
  simp [hidden, LinearMap.sum_apply]

@[simp] private theorem sumB_apply {r : ℕ} (c : Fin r → ℚ) :
    sumB r c = ∑ i : Fin r, c i := by
  simp [sumB, LinearMap.sum_apply]

@[simp] private theorem left_hiddenBasis {r : ℕ} (i : Fin r) :
    stepLeft r (hiddenBasis i) = hiddenBasis i := by
  rw [hiddenBasis, map_sub, left_putB, left_C, zero_add]

@[simp] private theorem right_hiddenBasis {r : ℕ} (i : Fin r) :
    stepRight r (hiddenBasis i) = 0 := by
  rw [hiddenBasis, map_sub]
  apply sub_eq_zero.mpr
  change stepRight r (injectBlock (.B i) ⟨(1, 2 * 1), _⟩) =
    stepRight r (injectBlock (.C i.succ) ⟨(0, 2), _⟩)
  have hd : (Block.B i).nextRight = (Block.C i.succ).nextRight := by
    by_cases hi : i.val + 1 < r
    · have hj : i.succ.val < r := hi
      simp only [Block.nextRight, dite_eq_left hi, dite_eq_left hj]
      rfl
    · have hj : ¬ i.succ.val < r := hi
      simp only [Block.nextRight, dite_eq_right hi, dite_eq_right hj, Block.C.injEq]
      apply Fin.ext
      change r = i.val + 1
      omega
  apply stateSpace_ext
  intro k
  rw [right_pairAt_injectBlock, right_pairAt_injectBlock, hd]
  have hp : (Block.B i).rightLinear (1, 2 * 1) = (Block.C i.succ).rightLinear (0, 2) := by
    change ((2 : ℚ) * 1, (2 : ℚ) * 1) = ((0 : ℚ) + 2, 2)
    norm_num
  rw [hp]

@[simp] private theorem read_hiddenBasis {r : ℕ} (i : Fin r) :
    readState r (hiddenBasis i) = 1 := by
  rw [hiddenBasis, map_sub]
  change readState r (injectBlock (.B i) ⟨(1, 2 * 1), _⟩) -
    readState r (injectBlock (.C i.succ) ⟨(0, 2), _⟩) = 1
  simp

@[simp] private theorem left_hidden {r : ℕ} (c : Fin r → ℚ) :
    stepLeft r (hidden r c) = hidden r c := by
  simp [map_sum]

@[simp] private theorem right_hidden {r : ℕ} (c : Fin r → ℚ) :
    stepRight r (hidden r c) = 0 := by
  simp [map_sum]

@[simp] private theorem read_hidden {r : ℕ} (c : Fin r → ℚ) :
    readState r (hidden r c) = sumB r c := by
  simp [map_sum]

private def bAmplitudes (r : ℕ) : StateSpace r →ₗ[ℚ] (Fin r → ℚ) :=
  LinearMap.pi (fun i => (LinearMap.fst ℚ ℚ ℚ).comp (pairAt (.B i)))

@[simp] private theorem bAmplitudes_apply {r : ℕ} (v : StateSpace r) (i : Fin r) :
    bAmplitudes r v i = (pairAt (.B i) v).1 := rfl

@[simp] private theorem bAmplitudes_hidden {r : ℕ} (c : Fin r → ℚ) :
    bAmplitudes r (hidden r c) = c := by
  funext i
  change ((LinearMap.fst ℚ ℚ ℚ).comp (pairAt (.B i))) (hidden r c) = _
  simp only [hidden_apply, map_sum, map_smul, LinearMap.comp_apply,
    hiddenBasis, map_sub, pairAt_putB, pairAt_putC, reduceCtorEq, ite_false]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

@[simp] private theorem C_first_hidden {r : ℕ} (c : Fin r → ℚ) (j : Fin (r + 1)) :
    (pairAt (.C j) (hidden r c)).1 = 0 := by
  change ((LinearMap.fst ℚ ℚ ℚ).comp (pairAt (.C j))) (hidden r c) = _
  simp only [hidden_apply, map_sum, map_smul, LinearMap.comp_apply, hiddenBasis,
    map_sub, pairAt_putB, pairAt_putC, reduceCtorEq, ite_false]
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : i.succ = j <;> simp [he]

private theorem C_first_runRight_hidden {r : ℕ} (c : Fin r → ℚ) (t : ℕ) (j : Fin (r + 1)) :
    (pairAt (.C j) (runRight r t (hidden r c))).1 = 0 := by
  cases t with
  | zero => rw [runRight_zero, C_first_hidden]
  | succ t => rw [runRight_succ, right_hidden, map_zero, map_zero]; rfl

private theorem B_pair_eq {r : ℕ} (v : StateSpace r) (i : Fin r) :
    pairAt (.B i) v = (bAmplitudes r v i, 2 * bAmplitudes r v i) := by
  let p := DirectSum.component ℚ (Block r) (fun k => ↥k.space) (.B i) v
  exact Prod.ext rfl ((mem_slopeTwo p.val).mp p.property)

private theorem hidden_injective (r : ℕ) : Function.Injective (hidden r) := by
  intro c d h
  simpa only [bAmplitudes_hidden] using congrArg (bAmplitudes r) h

private theorem wordOutput_hidden {r : ℕ} (c : Fin r → ℚ) (hc : sumB r c = 0)
    (w : List Bool) : wordOutput r w (hidden r c) = 0 := by
  induction w with
  | nil => simpa [wordOutput, wordEnd] using hc
  | cons d w ih =>
    cases d
    · simpa [wordOutput, wordEnd] using ih
    · simp [wordOutput, wordEnd]

/-- All the unobservable vectors are the sum-zero combinations of
B(i)(1,2) − C(i+1)(0,2). -/
private theorem ker_outputMap_eq_range_hidden (r : ℕ) :
    (outputMap r).ker = LinearMap.range ((hidden r).comp (sumB r).ker.subtype) := by
  ext v
  constructor
  · intro hv
    let c := bAmplitudes r v
    let u := v - hidden r c
    have hB (i : Fin r) : pairAt (.B i) u = 0 := by
      dsimp only [u]
      rw [map_sub, B_pair_eq v, B_pair_eq (hidden r c), bAmplitudes_hidden]
      exact sub_self _
    have hC (t : ℕ) (j : Fin (r + 1)) : (pairAt (.C j) (runRight r t u)).1 = 0 := by
      dsimp only [u]
      rw [map_sub, map_sub, Prod.fst_sub, C_first_eq_zero_of_outputKer hv,
        C_first_runRight_hidden, sub_zero]
    have he : v = hidden r c := sub_eq_zero.mp (core_eq_zero_of_C_first hB hC)
    have hc : sumB r c = 0 := by
      rw [← read_hidden, ← he]
      exact readState_eq_zero_of_outputKer hv
    exact ⟨⟨c, LinearMap.mem_ker.mpr hc⟩, he.symm⟩
  · rintro ⟨c, rfl⟩
    exact mem_ker_outputMap.mpr (wordOutput_hidden c.val (LinearMap.mem_ker.mp c.property))

/-- The unobservable subspace has dimension one less than the number of B blocks. -/
theorem finrank_ker_outputMap {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℚ (outputMap r).ker = r - 1 := by
  rw [ker_outputMap_eq_range_hidden]
  have hi : Function.Injective ((hidden r).comp (sumB r).ker.subtype) :=
    (hidden_injective r).comp (sumB r).ker.injective_subtype
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq]
  have hn : sumB r ≠ 0 := by
    classical
    intro hz
    let i : Fin r := ⟨0, hr⟩
    have h := congrArg (fun f : Module.Dual ℚ (Fin r → ℚ) => f (Pi.single i 1)) hz
    simp [sumB_apply] at h
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [Module.finrank_fin_fun] at h
  omega

end

end D5.S1.Recurrence.DingDualIndicator
