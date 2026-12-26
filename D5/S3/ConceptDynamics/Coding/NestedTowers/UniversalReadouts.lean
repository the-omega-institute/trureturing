/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Towers of the readouts AND and OR: fibres, memory, counts and two invariant pieces. -/

import D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts
import D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks

/-!
# The universal readout AND and the existential readout OR

The readout `allEq c` returns `c` exactly on the word constantly equal to `c`. It is AND for
`c = true` and OR for `c = false`. A tile or a body is full if all its cells equal `c`.

* `fibre_allEq`: two towers lie over the body sequences that are full from some layer downwards and
  one over all others; two towers over the same bodies differ exactly in the corners of the layers
  `k ≤ s(b) + 2`; the corner of layer `k` records whether layer `k - 2` is full, and this bit with
  the bodies of layers `k` and `k - 1` determines layer `k`.
* `periodic_towers_allEq`: `N^n + 1` towers of period `n`, zeta function `1 / ((1 - Nz)(1 - z))`,
  `2^m N^L` stacks of `L` layers, entropy `m(m-1) log 2`, and no conjugacy to any full shift.
* `split_allEq`: the towers without a full tile form a subshift conjugate to the full shift of
  bodies; the towers with a full tile form an invariant set, are full from that tile downwards, and
  correspond bijectively to the body sequences that are full below some layer.
* `measure_filled_not_full`: every finite shift-invariant measure gives mass zero to the towers that
  contain a full tile without being full everywhere.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts

open Set SymbolicDynamics SymbolicDynamics.FullShift MeasureTheory
open D5.S1.Dynamics.Symbolic.SkewProductOrbits D5.S1.Dynamics.Symbolic.SubshiftConjugacy
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
open D5.S3.ConceptDynamics.Coding.NestedTowers.EdgeShift
open D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
open D5.S3.ConceptDynamics.Coding.NestedTowers.BinaryReadouts

-- The trace identities cited in `EdgeShift` come with a library that makes classical decidability a
-- global instance. This module uses the computing instances.
attribute [local instance 1] Classical.decEq Classical.propDecidable

variable {I : Type*} [Fintype I]

/-- The readout that returns `c` exactly on the word constantly equal to `c`. It is the universal
readout AND for `c = true` and the existential readout OR for `c = false`. -/
def allEq (c : Bool) (u : I → Bool) : Bool := if ∀ j, u j = c then c else !c

/-- For `c = true` the readout is the universal readout AND. -/
example (u : I → Bool) : allEq true u = decide (∀ j, u j = true) := by
  by_cases h : ∀ j, u j = true <;> simp [allEq, h]

/-- For `c = false` the readout is the existential readout OR. -/
example (u : I → Bool) : allEq false u = decide (∃ j, u j = true) := by
  by_cases h : ∀ j, u j = false
  · simp [allEq, h]
  · have h' : ∃ j, u j = true := by simpa using h
    simp only [allEq, ite_eq_right h, h', decide_true, Bool.not_false]

/-- A tile whose cells all equal `c`: a full tile for `c = true`, an empty tile for `c = false`. -/
def TileFull (c : Bool) (t : I → I → Bool) : Prop := ∀ i j, t i j = c

/-- A body whose cells all equal `c`. For an index set with one element this holds vacuously. -/
def BodyFull (c : Bool) {i₀ : I} (b : Body Bool i₀) : Prop := ∀ i j, b i j = c

omit [Fintype I] in
private theorem corner_eq {A : Type*} {i₀ : I} {q : (I → A) → A} {w : ℤ → I → I → A}
    (hw : IsTower i₀ q w) (k : ℤ) : w k i₀ i₀ = q fun j => q (w (k - 2) j) := by
  have h₁ := hw (k - 1) i₀
  have h₂ := fun j => hw (k - 2) j
  rw [sub_add_cancel] at h₁
  rw [show k - 2 + 1 = k - 1 by ring] at h₂
  rw [h₁]
  exact congrArg q (funext h₂)

private theorem allEq_eq_iff (c : Bool) (u : I → Bool) : allEq c u = c ↔ ∀ j, u j = c := by
  rw [allEq]
  split_ifs with h
  · simp [h]
  · simpa using h

variable [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The bodies of the layers `k` and `k - 1` and the corner of layer `k` determine layer `k`. -/
private theorem eq_of_corner_eq {A : Type*} {i₀ : I} {q : (I → A) → A} {w w' : ℤ → I → I → A}
    (hw : IsTower i₀ q w) (hw' : IsTower i₀ q w') {k : ℤ} (h : body i₀ (w k) = body i₀ (w' k))
    (h' : body i₀ (w (k - 1)) = body i₀ (w' (k - 1))) (hc : w k i₀ i₀ = w' k i₀ i₀) :
    w k = w' k := by
  classical
  funext i j
  by_cases hij : i = i₀ ∧ j = i₀
  · rw [hij.1, hij.2, hc]
  · rw [← (invOn_assemble i₀ q).2.1.1 hw, ← (invOn_assemble i₀ q).2.1.1 hw']
    simp only [assemble, h, h']
    split_ifs <;> simp_all

private theorem feed_allEq_eq_iff {c : Bool} {i₀ : I} (b : Body Bool i₀) (a : Bool) :
    feed i₀ (allEq c) b a = c ↔ BodyFull c b ∧ a = c := by
  rw [feed, allEq_eq_iff]
  constructor
  · intro h
    refine ⟨fun i j => ?_, by simpa using h i₀⟩
    have h1 := h i
    rw [dite_eq_right i.2, allEq_eq_iff] at h1
    exact h1 j
  · rintro ⟨h, ha⟩ j
    by_cases hj : j = i₀
    · simp [hj, ha]
    · rw [dite_eq_right hj, allEq_eq_iff]
      exact h ⟨j, hj⟩

private theorem feed_bijective_iff {c : Bool} {i₀ : I} (b : Body Bool i₀) :
    Function.Bijective (feed i₀ (allEq c) b) ↔ BodyFull c b := by
  have h1 := feed_allEq_eq_iff (c := c) b c
  have h2 := feed_allEq_eq_iff (c := c) b (!c)
  have key : ∀ f : Bool → Bool, Function.Bijective f ↔ f true ≠ f false := by decide
  rw [key]
  simp only [and_true] at h1
  have h3 : feed i₀ (allEq c) b (!c) ≠ c := fun h => by simpa using (h2.1 h).2
  rw [← h1]
  revert h3
  cases c <;> simp only [Bool.not_true, Bool.not_false] <;>
    cases feed i₀ (allEq _) b true <;> cases feed i₀ (allEq _) b false <;> simp

omit [DecidableEq I] in
private theorem ncard_allEq (c : Bool) (i₀ : I) (b : ℤ → Body Bool i₀) :
    ((bodyFibre i₀ (allEq c) b).ncard = 2 ↔ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)) ∧
      ((bodyFibre i₀ (allEq c) b).ncard = 1 ↔ ¬ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)) := by
  classical
  obtain ⟨h12, h2⟩ := (fibre_sizes_bool i₀ (allEq c)).1 b
  have key : (∃ k₀ : ℤ, ∀ k < k₀, Function.Bijective (feed i₀ (allEq c) (b k))) ↔
      ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k) := by
    simp only [feed_bijective_iff]
    exact ⟨fun ⟨k, h⟩ => ⟨k - 1, fun j hj => h j (by omega)⟩,
      fun ⟨k, h⟩ => ⟨k + 1, fun j hj => h j (by omega)⟩⟩
  rw [← key, ← h2]
  exact ⟨Iff.rfl, by omega⟩

private theorem orbit_down {c : Bool} {i₀ : I} {b : ℤ → Body Bool i₀} {y : ℤ → Bool}
    (hy : y ∈ orbits (feed i₀ (allEq c)) b) {k : ℤ} (hk : y k = c) :
    (∀ j ≤ k, y j = c) ∧ ∀ j < k, BodyFull c (b j) := by
  have h : ∀ n : ℕ, y (k - n) = c := by
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have h1 := hy (k - (n + 1 : ℕ))
      rw [show k - ((n + 1 : ℕ) : ℤ) + 1 = k - n by push_cast; ring, ih] at h1
      exact ((feed_allEq_eq_iff _ _).1 h1.symm).2
  have h' : ∀ j ≤ k, y j = c := by
    intro j hj
    simpa [Int.toNat_of_nonneg (sub_nonneg.2 hj)] using h (k - j).toNat
  refine ⟨h', fun j hj => ?_⟩
  have h1 := hy j
  rw [h' (j + 1) (by omega)] at h1
  exact ((feed_allEq_eq_iff _ _).1 h1.symm).1

private theorem orbit_ne_iff {c : Bool} {i₀ : I} {b : ℤ → Body Bool i₀} {y y' : ℤ → Bool}
    (hy : y ∈ orbits (feed i₀ (allEq c)) b) (hy' : y' ∈ orbits (feed i₀ (allEq c)) b)
    (hne : y ≠ y') (k : ℤ) : y k ≠ y' k ↔ ∀ j < k, BodyFull c (b j) := by
  constructor
  · intro h
    have : y k = c ∨ y' k = c := by
      revert h; cases y k <;> cases y' k <;> cases c <;> simp
    rcases this with h1 | h1
    · exact (orbit_down hy h1).2
    · exact (orbit_down hy' h1).2
  · intro h he
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hne
    rcases le_total k l with hkl | hkl
    · exact hl (Int.leInduction (motive := fun n _ => y n = y' n) he
        (fun n _ ih => by rw [hy n, hy' n, ih]) l hkl)
    · have key : ∀ z ∈ orbits (feed i₀ (allEq c)) b, ∀ n : ℕ, l + n ≤ k → z (l + n) = z l := by
        intro z hz n
        induction n with
        | zero => simp
        | succ n ih =>
          intro hn
          push_cast at hn ⊢
          have h1 := hz (l + n)
          rw [ih (by omega)] at h1
          rw [← add_assoc, h1]
          have h2 := feed_allEq_eq_iff (c := c) (b (l + n)) (z l)
          simp only [h (l + n) (by omega), true_and] at h2
          revert h2
          cases feed i₀ (allEq c) (b (l + n)) (z l) <;> cases z l <;> cases c <;> simp
      obtain ⟨n, rfl⟩ := Int.le.dest hkl
      rw [key y hy n le_rfl, key y' hy' n le_rfl] at he
      exact hl he

omit [DecidableEq I] in
private theorem ne_iff_of_mem_bodyFibre_allEq {c : Bool} {i₀ : I} {b : ℤ → Body Bool i₀}
    {w w' : ℤ → I → I → Bool} (hw : w ∈ bodyFibre i₀ (allEq c) b)
    (hw' : w' ∈ bodyFibre i₀ (allEq c) b) (hne : w ≠ w') {s : WithTop ℤ}
    (hs : IsLUB ((fun j : ℤ => (j : WithTop ℤ)) '' {j₀ | ∀ k ≤ j₀, BodyFull c (b k)}) s)
    (k : ℤ) (i j : I) :
    w k i j ≠ w' k i j ↔ i = i₀ ∧ j = i₀ ∧ (k : WithTop ℤ) ≤ s + 2 := by
  classical
  rw [((invOn_assemble i₀ (allEq c)).2.2 b).1] at hw hw'
  obtain ⟨y, hy, rfl⟩ := hw
  obtain ⟨y', hy', rfl⟩ := hw'
  have hyy : y ≠ y' := fun h => hne (by rw [h])
  have hs' : (k : WithTop ℤ) ≤ s + 2 ↔ ∀ l < k - 1, BodyFull c (b l) := by
    have h1 : (k : WithTop ℤ) ≤ s + 2 ↔ ((k - 2 : ℤ) : WithTop ℤ) ≤ s := by
      induction s using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        rw [show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_add,
          WithTop.coe_le_coe, WithTop.coe_le_coe]
        omega
    rw [h1]
    constructor
    · intro h l hl
      by_contra hnot
      have h2 : s ≤ ((l - 1 : ℤ) : WithTop ℤ) := by
        refine hs.2 ?_
        rintro _ ⟨m, hm, rfl⟩
        rw [WithTop.coe_le_coe]
        by_contra hlt
        exact hnot (hm l (by omega))
      have h3 := h.trans h2
      rw [WithTop.coe_le_coe] at h3
      omega
    · intro h
      exact hs.1 ⟨k - 2, fun l hl => h l (by omega), rfl⟩
  rw [hs', ← orbit_ne_iff hy hy' hyy]
  by_cases hi : i = i₀
  · by_cases hj : j = i₀
    · simp [assemble, hi, hj]
    · simp [assemble, hi, hj]
  · simp [assemble, hi]

omit [DecidableEq I] in
private theorem corner_eq_iff_tileFull {c : Bool} {i₀ : I} {w : ℤ → I → I → Bool}
    (hw : IsTower i₀ (allEq c) w) (k : ℤ) : w k i₀ i₀ = c ↔ TileFull c (w (k - 2)) := by
  rw [corner_eq hw k, allEq_eq_iff]
  exact forall_congr' fun j => allEq_eq_iff _ _

omit [DecidableEq I] in
private theorem eq_of_body_eq_of_tileFull_iff {c : Bool} {i₀ : I} {w w' : ℤ → I → I → Bool}
    (hw : IsTower i₀ (allEq c) w) (hw' : IsTower i₀ (allEq c) w') {k : ℤ}
    (h : body i₀ (w k) = body i₀ (w' k)) (h' : body i₀ (w (k - 1)) = body i₀ (w' (k - 1)))
    (h'' : TileFull c (w (k - 2)) ↔ TileFull c (w' (k - 2))) : w k = w' k := by
  refine eq_of_corner_eq hw hw' h h' ?_
  rw [← corner_eq_iff_tileFull hw, ← corner_eq_iff_tileFull hw'] at h''
  revert h''
  cases w k i₀ i₀ <;> cases w' k i₀ i₀ <;> cases c <;> simp

omit [DecidableEq I] in
/-- **Fibres and memory.** Over a body sequence `b` there are exactly two towers if the bodies are
full from some layer downwards, and exactly one otherwise. Two different towers over the same
bodies differ exactly in the corners of the layers `k ≤ s(b) + 2`, where `s(b)`, an integer or
`+∞`, is the supremum of the layers below which all bodies are full. The corner of layer `k` equals
`c` exactly when layer `k - 2` is full, and a layer is determined by its body, the body one layer
below and this bit. -/
theorem fibre_allEq (c : Bool) (i₀ : I) :
    (∀ b : ℤ → Body Bool i₀,
      ((bodyFibre i₀ (allEq c) b).ncard = 2 ↔ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)) ∧
      ((bodyFibre i₀ (allEq c) b).ncard = 1 ↔ ¬ ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k))) ∧
    (∀ (b : ℤ → Body Bool i₀) (w w' : ℤ → I → I → Bool), w ∈ bodyFibre i₀ (allEq c) b →
      w' ∈ bodyFibre i₀ (allEq c) b → w ≠ w' → ∀ s : WithTop ℤ,
      IsLUB ((fun j : ℤ => (j : WithTop ℤ)) '' {j₀ | ∀ k ≤ j₀, BodyFull c (b k)}) s →
      ∀ (k : ℤ) (i j : I), w k i j ≠ w' k i j ↔ i = i₀ ∧ j = i₀ ∧ (k : WithTop ℤ) ≤ s + 2) ∧
    (∀ w : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → ∀ k : ℤ,
      w k i₀ i₀ = c ↔ TileFull c (w (k - 2))) ∧
    (∀ w w' : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → IsTower i₀ (allEq c) w' → ∀ k : ℤ,
      body i₀ (w k) = body i₀ (w' k) → body i₀ (w (k - 1)) = body i₀ (w' (k - 1)) →
      (TileFull c (w (k - 2)) ↔ TileFull c (w' (k - 2))) → w k = w' k) :=
  ⟨ncard_allEq c i₀, fun _ _ _ hw hw' hne _ hs => ne_iff_of_mem_bodyFibre_allEq hw hw' hne hs,
    fun _ hw k => corner_eq_iff_tileFull hw k,
    fun _ _ hw hw' _ h h' h'' => eq_of_body_eq_of_tileFull_iff hw hw' h h' h''⟩

private theorem signedCount_allEq (c : Bool) (i₀ : I) : signedCount i₀ (allEq (I := I) c) = 1 := by
  have h1 : Nat.card {b : Body Bool i₀ // feed i₀ (allEq c) b = id} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun b b' => Subtype.ext ?_⟩, ⟨⟨fun _ _ => c, ?_⟩⟩⟩
    · have h2 : ∀ b : {b : Body Bool i₀ // feed i₀ (allEq c) b = id}, BodyFull c b.1 := fun b =>
        (feed_bijective_iff b.1).1 (by rw [b.2]; exact Function.bijective_id)
      funext i j
      rw [h2 b i j, h2 b' i j]
    · funext a
      have h2 := feed_allEq_eq_iff (c := c) (fun _ _ => c : Body Bool i₀) a
      simp only [show BodyFull c (fun _ _ => c : Body Bool i₀) from fun _ _ => rfl, true_and] at h2
      revert h2
      cases feed i₀ (allEq c) (fun _ _ => c : Body Bool i₀) a <;> cases a <;> cases c <;> simp
  have h2 : Nat.card {b : Body Bool i₀ // feed i₀ (allEq c) b = not} = 0 := by
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun b => ?_⟩
    have h3 := (feed_allEq_eq_iff (c := c) b.1 (!c)).1 (by rw [b.2]; simp)
    simpa using h3.2
  rw [signedCount, h1, h2]
  simp

omit [DecidableEq I] in
private theorem card_body_bool (i₀ : I) :
    Nat.card (Body Bool i₀) = 2 ^ (Fintype.card I * (Fintype.card I - 1)) := by
  rw [card_body]; simp

omit [DecidableEq I] in
private theorem surjective_allEq [Nonempty I] (c : Bool) :
    Function.Surjective (allEq (I := I) c) := by
  intro a
  refine ⟨fun _ => a, ?_⟩
  by_cases h : a = c
  · subst h; exact (allEq_eq_iff _ _).2 fun _ => rfl
  · have h1 : allEq c (fun _ : I => a) ≠ c := fun h1 =>
      h ((allEq_eq_iff _ _).1 h1 (Classical.arbitrary I))
    revert h h1
    cases allEq c (fun _ : I => a) <;> cases a <;> cases c <;> simp

omit [DecidableEq I] in
/-- **Counts.** For every `n ≥ 1` exactly `N^n + 1` towers have `w_{k+n} = w_k` for all `k`,
where `N = 2^{m(m-1)}`. For `|z| < 1/N` the zeta function is `1 / ((1 - N z)(1 - z))`. Exactly
`2^m N^L` stacks of `L ≥ 1` layers occur, the word growth rate is `m(m-1) log 2` per layer, and the
towers are not conjugate to any full shift. -/
theorem periodic_towers_allEq (c : Bool) (i₀ : I) :
    (∀ n : ℕ, 1 ≤ n →
      {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w ∧ ∀ k, w (k + n) = w k}.encard =
        ((2 ^ (Fintype.card I * (Fintype.card I - 1))) ^ n + 1 : ℕ)) ∧
    (∀ z : ℂ, ‖z‖ < ((2 : ℝ) ^ (Fintype.card I * (Fintype.card I - 1)))⁻¹ →
      ∃ S : ℂ, HasSum (fun k : ℕ =>
          ({w : ℤ → I → I → Bool |
            IsTower i₀ (allEq c) w ∧ ∀ j, w (j + (k + 1 : ℕ)) = w j}.ncard : ℂ) *
            z ^ (k + 1) / (k + 1)) S ∧
        Complex.exp S = ((1 - 2 ^ (Fintype.card I * (Fintype.card I - 1)) * z) * (1 - z))⁻¹) ∧
    (∀ L : ℕ, 1 ≤ L → (layerStacks i₀ (allEq c) L).ncard =
      2 ^ Fintype.card I * (2 ^ (Fintype.card I * (Fintype.card I - 1))) ^ L) ∧
    Filter.Tendsto (fun L : ℕ => Real.log (layerStacks i₀ (allEq (I := I) c) L).ncard / L)
      Filter.atTop (nhds (Fintype.card I * (Fintype.card I - 1) * Real.log 2)) ∧
    ∀ R : ℕ, ¬ Conjugate (towerShift i₀ (allEq c)) (fullShift (Fin R) ℤ) := by
  classical
  have hP := periodic_towers_bool i₀ (allEq c)
  have : Nonempty I := ⟨i₀⟩
  refine ⟨fun n hn => ?_, fun z hz => ?_, fun L hL => ?_, ?_, fun R h => ?_⟩
  · obtain ⟨h1, h2⟩ := hP.1 n hn
    rw [signedCount_allEq, one_pow, card_body_bool] at h2
    rw [← h1.cast_ncard_eq]
    exact_mod_cast h2
  · obtain ⟨S, hS, he⟩ := hP.2.1 z (by rw [card_body_bool]; simpa using hz)
    refine ⟨S, hS, ?_⟩
    rw [he, card_body_bool, signedCount_allEq]
    simp
  · rw [((((ncard_layerStacks i₀ (allEq c)).2.1 inferInstance).2 L hL).2.2).2
      (surjective_allEq c), card_body_bool]
    simp
  · simpa using (ncard_layerStacks i₀ (allEq (I := I) c)).2.2
  · have h1 := hP.2.2.1.1 ⟨R, h⟩
    rw [signedCount_allEq] at h1
    exact one_ne_zero h1

/-! ### The two invariant pieces -/

omit [DecidableEq I] in
private theorem tileFull_down {c : Bool} {i₀ : I} {w : ℤ → I → I → Bool}
    (hw : IsTower i₀ (allEq c) w) {k : ℤ} (hk : TileFull c (w k)) : ∀ j ≤ k, TileFull c (w j) := by
  have h : ∀ n : ℕ, TileFull c (w (k - n)) := by
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      intro i
      rw [← allEq_eq_iff, ← hw]
      rw [show k - ((n + 1 : ℕ) : ℤ) + 1 = k - n by push_cast; ring]
      exact ih i₀ i
  intro j hj
  simpa [Int.toNat_of_nonneg (sub_nonneg.2 hj)] using h (k - j).toNat

omit [DecidableEq I] in
private theorem noFull_iff_corner {c : Bool} {i₀ : I} {w : ℤ → I → I → Bool}
    (hw : IsTower i₀ (allEq c) w) :
    (∀ k, ¬ TileFull c (w k)) ↔ ∀ k, w k i₀ i₀ = !c := by
  have h : ∀ k, ¬ TileFull c (w (k - 2)) ↔ w k i₀ i₀ = !c := by
    intro k
    rw [← corner_eq_iff_tileFull hw]
    cases w k i₀ i₀ <;> cases c <;> simp
  constructor
  · exact fun h1 k => (h k).1 (h1 _)
  · intro h1 k
    have := (h (k + 2)).2 (h1 _)
    rwa [add_sub_cancel_right] at this

/-- The towers without a full tile, as a two-sided subshift. -/
def unfilledShift (c : Bool) (i₀ : I) : Subshift (I → I → Bool) ℤ where
  carrier := {w | IsTower i₀ (allEq c) w ∧ ∀ k, ¬ TileFull c (w k)}
  isClosed := by
    have : {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w ∧ ∀ k, ¬ TileFull c (w k)} =
        (towerShift i₀ (allEq c)).carrier ∩ ⋂ k : ℤ, {w | w k i₀ i₀ = !c} := by
      ext w
      simp only [towerShift, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      exact and_congr_right fun hw => noFull_iff_corner hw
    rw [this]
    refine (towerShift i₀ (allEq c)).isClosed.inter (isClosed_iInter fun k => ?_)
    exact isClosed_eq ((continuous_apply i₀).comp ((continuous_apply i₀).comp (continuous_apply k)))
      continuous_const
  mapsTo := fun n _ hw => ⟨(towerShift i₀ (allEq c)).mapsTo n hw.1, fun k => hw.2 (n + k)⟩

omit [DecidableEq I] in
private theorem exists_homeomorph_unfilledShift (c : Bool) (i₀ : I) :
    (unfilledShift c i₀).carrier = {w | IsTower i₀ (allEq c) w ∧ ∀ k, w k i₀ i₀ = !c} ∧
    ∃ e : (unfilledShift c i₀).carrier ≃ₜ (fullShift (Body Bool i₀) ℤ).carrier,
      (∀ w k, (e w : ℤ → Body Bool i₀) k = body i₀ ((w : ℤ → I → I → Bool) k)) ∧
      ∀ w : (unfilledShift c i₀).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → Bool), (unfilledShift c i₀).mapsTo 1 w.2⟩ :
          ℤ → Body Bool i₀) = shift 1 (e w : ℤ → Body Bool i₀) := by
  classical
  have hcar : (unfilledShift c i₀).carrier =
      {w | IsTower i₀ (allEq c) w ∧ ∀ k, w k i₀ i₀ = !c} := by
    ext w
    exact and_congr_right fun hw => noFull_iff_corner hw
  refine ⟨hcar, ?_⟩
  obtain ⟨e, he, hs⟩ := exists_homeomorph_of_letter (S := unfilledShift c i₀)
    (T := fullShift (Body Bool i₀) ℤ) (φ := body i₀) continuous_of_discreteTopology (by
      refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
      · rw [hcar]
        intro w hw w' hw' h
        have hb : ∀ k, body i₀ (w k) = body i₀ (w' k) := fun k => congrFun h k
        exact funext fun k => eq_of_corner_eq hw.1 hw'.1 (hb k) (hb _) (by rw [hw.2, hw'.2])
      · intro b _
        have hy : (fun _ => !c) ∈ orbits (feed i₀ (allEq c)) b := by
          intro k
          have h1 : feed i₀ (allEq c) (b k) (!c) ≠ c := fun h => by
            simpa using ((feed_allEq_eq_iff _ _).1 h).2
          revert h1
          cases feed i₀ (allEq c) (b k) (!c) <;> cases c <;> simp
        have hp : (b, fun _ => !c) ∈ {p : (ℤ → Body Bool i₀) × (ℤ → Bool) |
          p.2 ∈ orbits (feed i₀ (allEq c)) p.1} := hy
        have hinv := invOn_assemble i₀ (allEq c)
        refine ⟨assemble i₀ (allEq c) b fun _ => !c, ?_, congrArg Prod.fst (hinv.2.1.2 hp)⟩
        rw [hcar]
        exact ⟨(hinv.1.symm hinv.2.1.symm).mapsTo hp, fun k => by simp [assemble]⟩)
  exact ⟨e, he, hs⟩

omit [DecidableEq I] in
private theorem bijOn_body_filled (c : Bool) (i₀ : I) :
    (∀ n : ℤ, MapsTo (shift n) {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}) ∧
    BijOn (fun (w : ℤ → I → I → Bool) k => body i₀ (w k))
      {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {b | ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)} := by
  classical
  refine ⟨fun n w hw => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hw, k, hk⟩ := hw
    refine ⟨(towerShift i₀ (allEq c)).mapsTo n hw, k - n, ?_⟩
    rw [shift_apply, add_sub_cancel]
    exact hk
  · rintro w ⟨hw, k, hk⟩
    exact ⟨k, fun j hj i l => tileFull_down hw hk j hj i l⟩
  · rintro w ⟨hw, k, hk⟩ w' ⟨hw', k', hk'⟩ h
    have hb : ∀ k, body i₀ (w k) = body i₀ (w' k) := fun k => congrFun h k
    have hinv := invOn_assemble i₀ (allEq c)
    have h1 : (fun k => allEq c (w k i₀)) ∈ orbits (feed i₀ (allEq c)) fun k => body i₀ (w k) :=
      hinv.1.mapsTo hw
    have h2 : (fun k => allEq c (w' k i₀)) ∈ orbits (feed i₀ (allEq c)) fun k => body i₀ (w' k) :=
      hinv.1.mapsTo hw'
    have hbb : (fun k => body i₀ (w k)) = fun k => body i₀ (w' k) := h
    rw [← hbb] at h2
    have h3 : (fun k => allEq c (w k i₀)) = fun k => allEq c (w' k i₀) := by
      by_contra hne
      have h4 : ∀ j ≤ min k k', allEq c (w j i₀) = c ∧ allEq c (w' j i₀) = c := fun j hj =>
        ⟨(allEq_eq_iff _ _).2 (tileFull_down hw hk j (hj.trans (min_le_left _ _)) i₀),
          (allEq_eq_iff _ _).2 (tileFull_down hw' hk' j (hj.trans (min_le_right _ _)) i₀)⟩
      refine (orbit_ne_iff h1 h2 hne (min k k')).2 (fun j hj i l => ?_) ?_
      · exact tileFull_down hw hk j (hj.le.trans (min_le_left _ _)) i l
      · rw [(h4 _ le_rfl).1, (h4 _ le_rfl).2]
    exact hinv.1.injOn hw hw' (Prod.ext hbb h3)
  · rintro b hb
    have h1 := (ncard_allEq c i₀ b).1.2 hb
    rw [ncard_eq_two] at h1
    obtain ⟨w, w', hne, hww⟩ := h1
    have hw : w ∈ bodyFibre i₀ (allEq c) b := hww ▸ by simp
    have hw' : w' ∈ bodyFibre i₀ (allEq c) b := hww ▸ by simp
    by_cases h2 : ∃ k, TileFull c (w k)
    · exact ⟨w, ⟨hw.1, h2⟩, funext hw.2⟩
    · by_cases h3 : ∃ k, TileFull c (w' k)
      · exact ⟨w', ⟨hw'.1, h3⟩, funext hw'.2⟩
      · push Not at h2 h3
        exfalso
        have h4 := (noFull_iff_corner hw.1).1 h2
        have h5 := (noFull_iff_corner hw'.1).1 h3
        exact hne (funext fun k => eq_of_corner_eq hw.1 hw'.1 ((hw.2 _).trans (hw'.2 _).symm)
          ((hw.2 _).trans (hw'.2 _).symm) (by rw [h4, h5]))

omit [DecidableEq I] in
/-- **The two invariant pieces.** A tower has no full tile iff all its corners differ from `c`; the
towers without a full tile form a subshift, and the body map is a conjugacy from it onto the full
shift over the set of bodies. The towers with a full tile form a shift-invariant set; a tower is
full below every full tile; and the body map sends the towers with a full tile bijectively onto the
body sequences that are full from some layer downwards. -/
theorem split_allEq (c : Bool) (i₀ : I) :
    (unfilledShift c i₀).carrier = {w | IsTower i₀ (allEq c) w ∧ ∀ k, w k i₀ i₀ = !c} ∧
    (∃ e : (unfilledShift c i₀).carrier ≃ₜ (fullShift (Body Bool i₀) ℤ).carrier,
      (∀ w k, (e w : ℤ → Body Bool i₀) k = body i₀ ((w : ℤ → I → I → Bool) k)) ∧
      ∀ w : (unfilledShift c i₀).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → Bool), (unfilledShift c i₀).mapsTo 1 w.2⟩ :
          ℤ → Body Bool i₀) = shift 1 (e w : ℤ → Body Bool i₀)) ∧
    (∀ n : ℤ, MapsTo (shift n) {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}) ∧
    (∀ w : ℤ → I → I → Bool, IsTower i₀ (allEq c) w → ∀ k, TileFull c (w k) →
      ∀ j ≤ k, TileFull c (w j)) ∧
    BijOn (fun (w : ℤ → I → I → Bool) k => body i₀ (w k))
      {w | IsTower i₀ (allEq c) w ∧ ∃ k, TileFull c (w k)}
      {b | ∃ j₀ : ℤ, ∀ k ≤ j₀, BodyFull c (b k)} := by
  obtain ⟨h1, h2⟩ := exists_homeomorph_unfilledShift c i₀
  obtain ⟨h3, h4⟩ := bijOn_body_filled c i₀
  exact ⟨h1, h2, h3, fun _ hw _ hk => tileFull_down hw hk, h4⟩

omit [DecidableEq I] in
/-- **Invariant measures.** A finite measure on sequences of tiles that is invariant under the layer
shift gives mass zero to the towers that contain a full tile without being full everywhere. -/
theorem measure_filled_not_full (c : Bool) (i₀ : I) (μ : Measure (ℤ → I → I → Bool))
    [IsFiniteMeasure μ] (hμ : MeasurePreserving (shift (1 : ℤ)) μ μ) :
    μ {w | IsTower i₀ (allEq c) w ∧ (∃ k, TileFull c (w k)) ∧ ¬ ∀ k, TileFull c (w k)} = 0 := by
  let U : ℤ → Set (ℤ → I → I → Bool) := fun k => {w | IsTower i₀ (allEq c) w ∧ TileFull c (w k)}
  have hcell : ∀ (k : ℤ) (i j : I), Measurable fun w : ℤ → I → I → Bool => w k i j := fun k i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hTm : MeasurableSet {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w} := by
    have : {w : ℤ → I → I → Bool | IsTower i₀ (allEq c) w} =
        ⋂ k : ℤ, ⋂ j : I, {w | w (k + 1) i₀ j = allEq c (w k j)} := by ext w; simp [IsTower]
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hcell _ _ _) ?_
    exact (measurable_of_finite (allEq c)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply k))
  have hUm : ∀ k, MeasurableSet (U k) := by
    intro k
    have : U k = {w | IsTower i₀ (allEq c) w} ∩ ⋂ i : I, ⋂ j : I, {w | w k i j = c} := by
      ext w; simp [U, TileFull]
    rw [this]
    exact hTm.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hcell _ _ _) measurable_const)
  have hUsub : ∀ k, U (k + 1) ⊆ U k := fun k w hw => ⟨hw.1, tileFull_down hw.1 hw.2 k (by omega)⟩
  have hUpre : ∀ k, shift (1 : ℤ) ⁻¹' U k = U (k + 1) := by
    intro k
    ext w
    have h1 : IsTower i₀ (allEq c) (shift (1 : ℤ) w) ↔ IsTower i₀ (allEq c) w := by
      constructor
      · intro h l j
        have := h (l - 1) j
        simp only [shift_apply] at this
        rwa [show (1 : ℤ) + (l - 1 + 1) = l + 1 by ring, show (1 : ℤ) + (l - 1) = l by ring] at this
      · exact fun h => (towerShift i₀ (allEq c)).mapsTo 1 h
    simp only [U, mem_preimage, mem_ofPred_eq, h1, shift_apply, add_comm (1 : ℤ)]
  have hUeq : ∀ k, μ (U k \ U (k + 1)) = 0 := by
    intro k
    rw [measure_sdiff (hUsub k) (hUm _).nullMeasurableSet (measure_ne_top _ _), ← hUpre k,
      hμ.measure_preimage (hUm k).nullMeasurableSet, tsub_self]
  refine measure_mono_null (fun w hw => ?_) (measure_iUnion_null hUeq)
  obtain ⟨hw, ⟨k, hk⟩, hnot⟩ := hw
  by_contra hcon
  simp only [mem_iUnion, mem_sdiff, not_exists, not_and, not_not] at hcon
  apply hnot
  have hup : ∀ n : ℕ, TileFull c (w (k + n)) := by
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      have := (hcon (k + n) ⟨hw, ih⟩).2
      rwa [add_assoc] at this
  intro j
  rcases le_total j k with hj | hj
  · exact tileFull_down hw hk j hj
  · obtain ⟨n, rfl⟩ := Int.le.dest hj
    exact hup n

end D5.S3.ConceptDynamics.Coding.NestedTowers.UniversalReadouts
