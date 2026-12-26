/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/LayerStacks
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Exact count of stacks of consecutive layers of towers, its bounds, and the entropy. -/

import D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stacks of consecutive layers

The coarse step `Φ(S)` collects the readouts `q(u)` of words `u` with `u(i₀) ∈ S` and every other
letter a readout value; the persistent letters `E*` are those that survive every number of coarse
steps.

* `ncard_layerStacks`: for every readout and every `L ≥ 1` there are exactly
  `|E*| |q(A^I)|^{m-1} N^L` stacks of `L` consecutive layers, where `m = |I|` and `N` is the number
  of bodies. Over a nonempty alphabet this lies between `N^L` and `|A|^m N^L`, with equality on the
  right exactly for surjective readouts. The entropy is `m(m-1) log |A|` per layer.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks

open Set
open D5.S1.Dynamics.Symbolic.SkewProductOrbits
open D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

variable {A I : Type*}

/-- The stacks of `L` consecutive layers that occur in some tower. -/
def layerStacks (i₀ : I) (q : (I → A) → A) (L : ℕ) : Set (Fin L → I → I → A) :=
  {v | ∃ w, IsTower i₀ q w ∧ ∃ k : ℤ, ∀ i : Fin L, v i = w (k + (i : ℕ))}

/-- The coarse step `Φ(S)`: the letters `q(u)` read off words `u` with `u(i₀) ∈ S` and every other
letter a value of `q`. -/
def coarseStep (i₀ : I) (q : (I → A) → A) (S : Set A) : Set A :=
  {a | ∃ u : I → A, u i₀ ∈ S ∧ (∀ j, j ≠ i₀ → u j ∈ range q) ∧ q u = a}

/-- The persistent letters `E* = ⋂ₙ Φⁿ(A)`. -/
def persistentLetters (i₀ : I) (q : (I → A) → A) : Set A := ⋂ n : ℕ, (coarseStep i₀ q)^[n] univ

private theorem coarseStep_mono (i₀ : I) (q : (I → A) → A) : Monotone (coarseStep i₀ q) :=
  fun _ _ h _ ⟨u, hu, h', h''⟩ => ⟨u, h hu, h', h''⟩

private theorem pastImage_congr {B : Type*} {g : B → A → A} {b b' : ℤ → B} {k : ℤ}
    (h : ∀ j < k, b j = b' j) : pastImage g b k = pastImage g b' k := by
  refine iInter_congr fun n => ?_
  congr 2
  apply List.ext_getElem
  · simp [block]
  · intro i h₁ _
    simp only [block, List.length_ofFn] at h₁
    simp only [block, List.getElem_ofFn]
    exact h _ (by omega)

variable [DecidableEq I]

private theorem mem_coarseStep_iff (i₀ : I) (q : (I → A) → A) (S : Set A) (a : A) :
    a ∈ coarseStep i₀ q S ↔ ∃ a' ∈ S, ∃ b : Body A i₀, a = feed i₀ q b a' := by
  constructor
  · rintro ⟨u, hu, h, rfl⟩
    have : Nonempty (I → A) := ⟨u⟩
    choose! f hf using h
    refine ⟨u i₀, hu, fun j => f j, ?_⟩
    rw [feed]
    congr 1
    funext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj, hf j hj]
  · rintro ⟨a', ha', b, rfl⟩
    exact ⟨_, by simpa using ha', fun j hj => by simp [hj], rfl⟩

omit [DecidableEq I] in
private theorem coarseStep_persistent [Finite A] (i₀ : I) (q : (I → A) → A) :
    coarseStep i₀ q (persistentLetters i₀ q) = persistentLetters i₀ q := by
  have anti : Antitone fun n : ℕ => (coarseStep i₀ q)^[n] univ :=
    (coarseStep_mono i₀ q).antitone_iterate_of_map_le (subset_univ _)
  obtain ⟨n₀, h⟩ := WellFoundedLT.antitone_chain_condition anti
  have key : ∀ n ≥ n₀, persistentLetters i₀ q = (coarseStep i₀ q)^[n] univ := by
    intro n hn
    refine Subset.antisymm (iInter_subset _ n) (subset_iInter fun m => ?_)
    rcases le_total n₀ m with hm | hm
    · exact ((h n hn).symm.trans (h m hm)).le
    · exact anti (hm.trans hn)
  calc coarseStep i₀ q (persistentLetters i₀ q)
      = coarseStep i₀ q ((coarseStep i₀ q)^[n₀] univ) := congrArg _ (key n₀ le_rfl)
    _ = (coarseStep i₀ q)^[n₀ + 1] univ := (Function.iterate_succ_apply' _ _ _).symm
    _ = persistentLetters i₀ q := (key (n₀ + 1) (Nat.le_succ _)).symm

private theorem mem_persistent_of_orbit {i₀ : I} {q : (I → A) → A} {b : ℤ → Body A i₀} {y : ℤ → A}
    (hy : y ∈ orbits (feed i₀ q) b) (k : ℤ) : y k ∈ persistentLetters i₀ q := by
  refine mem_iInter.2 fun n => ?_
  induction n generalizing k with
  | zero => exact mem_univ _
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_coarseStep_iff]
    refine ⟨y (k - 1), ih _, b (k - 1), ?_⟩
    have := hy (k - 1)
    rwa [sub_add_cancel] at this

private theorem exists_orbit_of_persistent [Finite A] {i₀ : I} {q : (I → A) → A} {a : A}
    (ha : a ∈ persistentLetters i₀ q) :
    ∃ (b : ℤ → Body A i₀) (y : ℤ → A), y ∈ orbits (feed i₀ q) b ∧ y 0 = a := by
  obtain ⟨y, hy0, hy⟩ := exists_biinfinite (S := fun _ => persistentLetters i₀ q)
    (r := fun _ a a' => ∃ b : Body A i₀, a' = feed i₀ q b a)
    (fun _ a ha => ⟨feed i₀ q (fun _ _ => a) a, by
      rw [← coarseStep_persistent, mem_coarseStep_iff]; exact ⟨a, ha, _, rfl⟩, _, rfl⟩)
    (fun _ a' ha' => by
      rw [← coarseStep_persistent, mem_coarseStep_iff] at ha'
      exact ha') 0 ha
  choose b hb using fun k => (hy k).2
  exact ⟨b, y, hb, hy0⟩

private theorem tile_ext {i₀ : I} {t t' : I → I → A} (h : t i₀ = t' i₀)
    (h' : body i₀ t = body i₀ t') : t = t' := by
  funext i
  by_cases hi : i = i₀
  · rw [hi, h]
  · exact congrFun h' ⟨i, hi⟩

private theorem image_stacks [Finite A] (i₀ : I) (q : (I → A) → A) (m : ℕ) :
    (fun v : Fin (m + 1) → I → I → A => (v 0 i₀, fun i => body i₀ (v i))) ''
        layerStacks i₀ q (m + 1) =
      (univ.pi fun j => if j = i₀ then persistentLetters i₀ q else range q) ×ˢ univ := by
  apply Subset.antisymm
  · rintro _ ⟨v, ⟨w, hw, k, hv⟩, rfl⟩
    refine ⟨fun j _ => ?_, mem_univ _⟩
    have h := hw (k - 1) j
    rw [sub_add_cancel] at h
    have hv0 : v 0 = w k := by simpa using hv 0
    simp only [hv0, h]
    split_ifs with hj
    · subst hj
      exact mem_persistent_of_orbit ((invOn_assemble _ q).1.mapsTo hw) (k - 1)
    · exact mem_range_self _
  · rintro ⟨c, d⟩ ⟨hc, -⟩
    have hc0 : c i₀ ∈ persistentLetters i₀ q := by simpa using hc i₀ (mem_univ _)
    have hc1 : ∀ j, j ≠ i₀ → ∃ u, q u = c j := fun j hj => by simpa [hj] using hc j (mem_univ _)
    have : Nonempty (I → A) := ⟨c⟩
    choose! β hβ using hc1
    obtain ⟨b, y, hy, hy0⟩ := exists_orbit_of_persistent hc0
    let b' : ℤ → Body A i₀ := fun k =>
      if k < 0 then b k else if k = 0 then fun j => β j else d (Fin.ofNat (m + 1) (k - 1).toNat)
    have hmem : c i₀ ∈ pastImage (feed i₀ q) b' 0 := by
      rw [pastImage_congr (b' := b) fun j hj => by simp [b', hj], (ncard_orbits _ b).2.1]
      exact ⟨y, hy, hy0⟩
    rw [(ncard_orbits _ b').2.1] at hmem
    obtain ⟨y', hy', hy0'⟩ := hmem
    have hp : (b', y') ∈ {p : (ℤ → Body A i₀) × (ℤ → A) | p.2 ∈ orbits (feed i₀ q) p.1} := hy'
    have hbij := (invOn_assemble i₀ q).1.symm (invOn_assemble i₀ q).2.1.symm
    have hbody : ∀ k, body i₀ (assemble i₀ q b' y' k) = b' k :=
      congrFun (congrArg Prod.fst ((invOn_assemble i₀ q).2.1.2 hp))
    refine ⟨fun i => assemble i₀ q b' y' (1 + (i : ℕ)),
      ⟨_, hbij.mapsTo hp, 1, fun i => rfl⟩,
      Prod.ext (funext fun j => ?_) (funext fun i => ?_)⟩
    · by_cases hj : j = i₀
      · simpa [assemble, hj] using hy0'
      · simp [assemble, hj, b', hβ j hj]
    · simp only [hbody]
      have h1 : ¬ (1 + ((i : ℕ) : ℤ) < 0) := by omega
      have h2 : ¬ (1 + ((i : ℕ) : ℤ) = 0) := by omega
      simp only [b', h1, h2, ite_false]
      congr 1
      apply Fin.ext
      simp

private theorem injOn_stacks (i₀ : I) (q : (I → A) → A) (m : ℕ) :
    InjOn (fun v : Fin (m + 1) → I → I → A => (v 0 i₀, fun i => body i₀ (v i)))
      (layerStacks i₀ q (m + 1)) := by
  rintro v ⟨w, hw, k, hv⟩ v' ⟨w', hw', k', hv'⟩ h
  have h0 : v 0 i₀ = v' 0 i₀ := congrArg Prod.fst h
  have hb : ∀ i, body i₀ (v i) = body i₀ (v' i) := fun i => congrFun (congrArg Prod.snd h) i
  have key : ∀ n : ℕ, ∀ hn : n < m + 1, v ⟨n, hn⟩ = v' ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; exact tile_ext h0 (hb 0)
    | succ n ih =>
      intro hn
      refine tile_ext ?_ (hb _)
      funext j
      have h1 := ih (by omega)
      rw [hv, hv'] at h1 ⊢
      have h2 := hw (k + n) j
      have h3 := hw' (k' + n) j
      simp only at h1 ⊢
      push_cast
      rw [← add_assoc, ← add_assoc, h2, h3, h1]
  funext i
  exact key i i.2

variable [Finite I] [Finite A]

omit [DecidableEq I] in
/-- **Word count.** For every readout and every `L ≥ 1`, the number of stacks of `L` consecutive
layers is `|E*| |q(A^I)|^{m-1} N^L`, with `E*` the set of persistent letters and `N` the number of
bodies. -/
private theorem ncard_stacks (i₀ : I) (q : (I → A) → A) {L : ℕ} (hL : 1 ≤ L) :
    (layerStacks i₀ q L).ncard =
      (persistentLetters i₀ q).ncard * (range q).ncard ^ (Nat.card I - 1) *
        Nat.card (Body A i₀) ^ L := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have := Fintype.ofFinite I
  rw [← (injOn_stacks i₀ q m).ncard_image, image_stacks, ncard_prod, ncard_univ, Nat.card_fun,
    Nat.card_fin]
  congr 1
  have h1 : (univ.pi fun j => if j = i₀ then persistentLetters i₀ q else range q).encard =
      (∏ j : I, if j = i₀ then (persistentLetters i₀ q).ncard else (range q).ncard : ℕ) := by
    rw [encard_pi_eq_prod_encard]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> exact (toFinite _).cast_ncard_eq.symm
  rw [Set.ncard, h1, ENat.toNat_natCast, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  simp only [ite_true]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => (range q).ncard)
    fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]

omit [DecidableEq I] [Finite I] [Finite A] in
private theorem persistent_subset (i₀ : I) (q : (I → A) → A) :
    persistentLetters i₀ q ⊆ range q := by
  intro a ha
  obtain ⟨u, -, -, h⟩ := mem_iInter.1 ha 1
  exact ⟨u, h⟩

omit [Finite I] in
private theorem persistent_nonempty [Nonempty A] (i₀ : I) (q : (I → A) → A) :
    (persistentLetters i₀ q).Nonempty := by
  let b : ℤ → Body A i₀ := fun _ _ _ => Classical.arbitrary A
  have hne : (orbits (feed i₀ q) b).Nonempty := by
    obtain ⟨-, -, -, hr, hle, -⟩ := ncard_orbits (feed i₀ q) b
    exact nonempty_of_ncard_ne_zero (by have := hr.2 ‹_›; omega)
  obtain ⟨y, hy⟩ := hne
  exact ⟨_, mem_persistent_of_orbit hy 0⟩

omit [DecidableEq I] in
/-- **Bounds for the word count.** There are at least `N^L` and at most `|A|^m N^L` stacks of
`L ≥ 1` layers, and the upper bound is attained exactly for surjective readouts. -/
private theorem ncard_stacks_bounds [Nonempty A] (i₀ : I) (q : (I → A) → A) {L : ℕ} (hL : 1 ≤ L) :
    Nat.card (Body A i₀) ^ L ≤ (layerStacks i₀ q L).ncard ∧
      (layerStacks i₀ q L).ncard ≤ Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ∧
      ((layerStacks i₀ q L).ncard = Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ↔
        Function.Surjective q) := by
  classical
  have hN : 0 < Nat.card (Body A i₀) ^ L := pow_pos Nat.card_pos _
  have hI : 0 < Nat.card I := Nat.card_pos_iff.2 ⟨⟨i₀⟩, inferInstance⟩
  have h1 : 1 ≤ (persistentLetters i₀ q).ncard :=
    (ncard_pos (toFinite _)).2 (persistent_nonempty _ _)
  have h2 : (persistentLetters i₀ q).ncard ≤ (range q).ncard :=
    ncard_le_ncard (persistent_subset _ _)
  have h3 : (range q).ncard ≤ Nat.card A := ncard_le_card _
  have h4 : (persistentLetters i₀ q).ncard * (range q).ncard ^ (Nat.card I - 1) ≤
      (range q).ncard ^ Nat.card I := by
    calc _ ≤ (range q).ncard * (range q).ncard ^ (Nat.card I - 1) := Nat.mul_le_mul_right _ h2
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hI]
  rw [ncard_stacks i₀ q hL]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos h1 (pow_pos (h1.trans h2) _))
  · exact Nat.mul_le_mul_right _ (h4.trans (Nat.pow_le_pow_left h3 _))
  · rw [Nat.mul_left_inj hN.ne']
    constructor
    · intro h
      rw [← range_eq_univ]
      by_contra hne
      have h5 : (range q).ncard ^ Nat.card I < Nat.card A ^ Nat.card I :=
        Nat.pow_lt_pow_left (ncard_lt_card hne) hI.ne'
      omega
    · intro h
      have h5 : persistentLetters i₀ q = univ := by
        refine iInter_eq_univ.2 fun n => ?_
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, eq_univ_iff_forall]
          intro a
          obtain ⟨u, rfl⟩ := h a
          exact ⟨u, mem_univ _, fun j _ => h _, rfl⟩
      rw [h5, h.range_eq, ncard_univ, ← pow_succ', Nat.sub_add_cancel hI]

omit [DecidableEq I] in
/-- **Entropy.** For every readout the layer shift has word growth rate `m(m-1) log |A|`. -/
private theorem tendsto_log_ncard_stacks (i₀ : I) (q : (I → A) → A) :
    Filter.Tendsto (fun L : ℕ => Real.log (layerStacks i₀ q L).ncard / L) Filter.atTop
      (nhds (Nat.card I * (Nat.card I - 1) * Real.log (Nat.card A))) := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · have h : ∀ L, layerStacks i₀ q L = ∅ := fun L =>
      eq_empty_of_forall_notMem fun v ⟨w, _⟩ => hA.elim (w 0 i₀ i₀)
    simp [h]
  have hI : 1 ≤ Nat.card I := Nat.card_pos_iff.2 ⟨⟨i₀⟩, inferInstance⟩
  have hN : (Nat.card (Body A i₀) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (persistentLetters i₀ q).ncard * (range q).ncard ^ (Nat.card I - 1) :=
    ⟨_, rfl⟩
  have hc0 : (c : ℝ) ≠ 0 := by
    have h1 : 0 < (persistentLetters i₀ q).ncard :=
      (ncard_pos (toFinite _)).2 (persistent_nonempty _ _)
    have h2 := h1.trans_le (ncard_le_ncard (persistent_subset i₀ q))
    rw [hc]
    exact_mod_cast (Nat.mul_pos h1 (pow_pos h2 _)).ne'
  have hlog : (Nat.card I * (Nat.card I - 1) * Real.log (Nat.card A) : ℝ) =
      0 + Real.log (Nat.card (Body A i₀)) := by
    rw [card_body, Nat.cast_pow, Real.log_pow]
    push_cast [Nat.cast_sub hI]
    ring
  rw [hlog]
  refine ((tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add_const _).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [ncard_stacks i₀ q hL, ← hc, Nat.cast_mul, Nat.cast_pow, Real.log_mul hc0 (pow_ne_zero _ hN),
    Real.log_pow]
  field_simp

omit [DecidableEq I] in
/-- **Stacks of consecutive layers.** For every readout and every `L ≥ 1` the number of stacks of
`L` consecutive layers is `|E*| |q(A^I)|^{m-1} N^L`, where `E*` is the set of persistent letters,
`m = |I|` and `N` is the number of bodies. Over a nonempty alphabet `E*` is nonempty, there are at
least `N^L` and at most `|A|^m N^L` stacks, and the upper bound is attained exactly for surjective
readouts. For every readout the word growth rate is `m(m-1) log |A|` per layer. -/
theorem ncard_layerStacks (i₀ : I) (q : (I → A) → A) :
    (∀ L : ℕ, 1 ≤ L → (layerStacks i₀ q L).ncard =
      (persistentLetters i₀ q).ncard * (range q).ncard ^ (Nat.card I - 1) *
        Nat.card (Body A i₀) ^ L) ∧
    (Nonempty A → (persistentLetters i₀ q).Nonempty ∧ ∀ L : ℕ, 1 ≤ L →
      Nat.card (Body A i₀) ^ L ≤ (layerStacks i₀ q L).ncard ∧
        (layerStacks i₀ q L).ncard ≤ Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ∧
        ((layerStacks i₀ q L).ncard = Nat.card A ^ Nat.card I * Nat.card (Body A i₀) ^ L ↔
          Function.Surjective q)) ∧
    Filter.Tendsto (fun L : ℕ => Real.log (layerStacks i₀ q L).ncard / L) Filter.atTop
      (nhds (Nat.card I * (Nat.card I - 1) * Real.log (Nat.card A))) := by
  classical
  exact ⟨fun L hL => ncard_stacks i₀ q hL, fun _ => ⟨persistent_nonempty i₀ q,
    fun L hL => ncard_stacks_bounds i₀ q hL⟩, tendsto_log_ncard_stacks i₀ q⟩

end D5.S3.ConceptDynamics.Coding.NestedTowers.LayerStacks
