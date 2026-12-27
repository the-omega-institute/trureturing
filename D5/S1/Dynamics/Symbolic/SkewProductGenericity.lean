/- GID: D5/S1/Dynamics/Symbolic/SkewProductGenericity
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/SkewProductGenericity
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: The fewest orbits over a letter sequence occur on a dense G-delta and almost surely. -/

import D5.S1.Dynamics.Symbolic.SkewProductOrbits
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Topology.GDelta.Basic

/-!
# Typical letter sequences of a skew product

For a family of maps `g : B → A → A` on a finite set, every letter sequence carries at least `r`
orbits, where `r` is the least image size of a composite of the maps.

* `isGδ_and_dense_minimal_orbits`: the sequences carrying exactly `r` orbits form a dense `G_δ` of
  the product space `B^ℤ` of a discrete alphabet; for a nonempty alphabet the sequences carrying
  `|A|` orbits are dense as well exactly if some map `g_c` is bijective.
* `ae_ncard_orbits_eq_minRank`: for independent letters with a common law that charges every letter
  of one word of image size `r`, almost every sequence carries exactly `r` orbits.
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.SkewProductGenericity

open Set MeasureTheory Filter
open D5.S1.Dynamics.Symbolic.SkewProductOrbits

variable {A B : Type*}

private theorem ncard_eq_minRank_iff [Finite A] (g : B → A → A) (b : ℤ → B) :
    (orbits g b).ncard = minRank g ↔ ∀ K : ℤ, ∃ l : ℤ, ∃ n : ℕ, l + n ≤ K ∧
      (range (wordMap g (block b l n))).ncard = minRank g :=
  (ncard_orbits g b).2.2.2.2.2.2.1

/-- A set of bi-infinite sequences is dense if every sequence can be matched on every right
half-line by a member of the set. -/
private theorem dense_of_agree {B : Type*} [TopologicalSpace B] {s : Set (ℤ → B)}
    (h : ∀ (b₀ : ℤ → B) (M : ℤ), ∃ b ∈ s, ∀ i ≥ M, b i = b₀ i) : Dense s := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨b₀, hb₀⟩
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.1 hU b₀ hb₀
  obtain ⟨M, hM⟩ := F.bddBelow
  obtain ⟨b, hb, hF⟩ := h b₀ M
  exact ⟨b, hsub fun i hi => by rw [hF i (hM hi)]; exact (hu i hi).2, hb⟩

private theorem isOpen_block {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    (P : List B → Prop) (l : ℤ) (n : ℕ) : IsOpen {b : ℤ → B | P (block b l n)} := by
  have hc : Continuous fun (b : ℤ → B) (i : Fin n) => b (l + (i : ℕ)) :=
    continuous_pi fun i => continuous_apply _
  exact (isOpen_discrete {c : Fin n → B | P (List.ofFn c)}).preimage hc

private theorem exists_periodic {B : Type*} (u : List B) (hu : 0 < u.length) :
    ∃ τ : ℤ → B, (∀ j i : ℤ, τ (j * u.length + i) = τ i) ∧
      ∀ j : ℤ, block τ (j * u.length) u.length = u := by
  have hpos : (0 : ℤ) < u.length := by exact_mod_cast hu
  refine ⟨fun k => u[(k % u.length).toNat]'(by
    have := Int.emod_lt_of_pos k hpos
    have := Int.emod_nonneg k hpos.ne'
    omega), fun j i => ?_, fun j => ?_⟩
  · simp only [Int.mul_add_emod_self_right]
  · apply List.ext_getElem
    · simp [block]
    · intro i h₁ h₂
      simp only [block, List.getElem_ofFn, Int.mul_add_emod_self_right]
      congr 1
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      simp

private theorem isGδ_minimal [Finite A] [TopologicalSpace B] [DiscreteTopology B]
    (g : B → A → A) : IsGδ {b : ℤ → B | (orbits g b).ncard = minRank g} := by
  have : {b : ℤ → B | (orbits g b).ncard = minRank g} =
      ⋂ K : ℤ, ⋃ l : ℤ, ⋃ n : ℕ, ⋃ _ : l + n ≤ K,
        {b | (range (wordMap g (block b l n))).ncard = minRank g} := by
    ext b
    simp only [mem_ofPred_eq, ncard_eq_minRank_iff, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  exact IsGδ.iInter_of_isOpen fun K => isOpen_iUnion fun l => isOpen_iUnion fun n =>
    isOpen_iUnion fun _ => isOpen_block (fun u => (range (wordMap g u)).ncard = minRank g) l n

private theorem dense_minimal [Finite A] [TopologicalSpace B] (g : B → A → A) :
    Dense {b : ℤ → B | (orbits g b).ncard = minRank g} := by
  obtain ⟨u, hu⟩ : ∃ u : List B, (range (wordMap g u)).ncard = minRank g :=
    Nat.sInf_mem (range_nonempty _)
  apply dense_of_agree
  intro b₀ M
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · refine ⟨b₀, (ncard_eq_minRank_iff g b₀).2 fun K => ⟨K, 0, by simp, ?_⟩, fun _ _ => rfl⟩
    rw [List.length_eq_zero_iff.1 h0] at hu
    simpa [block] using hu
  · obtain ⟨τ, -, hτ⟩ := exists_periodic u hpos
    refine ⟨fun k => if M ≤ k then b₀ k else τ k, ?_, fun i hi => by simp [ge_iff_le.1 hi]⟩
    refine (ncard_eq_minRank_iff g _).2 fun K => ?_
    have hpos' : (1 : ℤ) ≤ u.length := by exact_mod_cast hpos
    have hle : (min K M - 1 - |min K M|) * u.length ≤ min K M - 1 - |min K M| := by
      have : min K M - 1 - |min K M| ≤ 0 := by have := le_abs_self (min K M); omega
      nlinarith
    have hN : min K M - 1 - |min K M| ≤ min K M - 1 := by have := abs_nonneg (min K M); omega
    refine ⟨(min K M - 1 - |min K M| - 1) * u.length, u.length, ?_, ?_⟩
    · have : (min K M - 1 - |min K M| - 1) * (u.length : ℤ) + u.length =
        (min K M - 1 - |min K M|) * u.length := by ring
      have := min_le_left K M
      omega
    · convert hu using 4
      conv_rhs => rw [← hτ (min K M - 1 - |min K M| - 1)]
      apply List.ext_getElem
      · simp [block]
      · intro i h₁ h₂
        simp only [block, List.length_ofFn] at h₁
        simp only [block, List.getElem_ofFn]
        rw [ite_eq_right]
        have : (min K M - 1 - |min K M| - 1) * (u.length : ℤ) + u.length =
          (min K M - 1 - |min K M|) * u.length := by ring
        have := min_le_right K M
        omega

private theorem ae_minimal [Finite A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (g : B → A → A) (ν : Measure B) [IsProbabilityMeasure ν]
    (hν : ∃ u : List B, (range (wordMap g u)).ncard = minRank g ∧ ∀ c ∈ u, ν {c} ≠ 0) :
    ∀ᵐ b ∂Measure.infinitePi (fun _ : ℤ => ν), (orbits g b).ncard = minRank g := by
  obtain ⟨u, hu, hν⟩ := hν
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · refine ae_of_all _ fun b => (ncard_eq_minRank_iff g b).2 fun K => ⟨K, 0, by simp, ?_⟩
    rw [List.length_eq_zero_iff.1 h0] at hu
    simpa [block] using hu
  obtain ⟨τ, hper, hτ⟩ := exists_periodic u hpos
  set n := u.length with hn
  let T : ℕ → Finset ℤ := fun j => (Finset.range n).image fun i : ℕ => (-(j : ℤ) - 1) * n + i
  let s : ℕ → Set (ℤ → B) := fun j => (T j : Set ℤ).pi fun i => {τ i}
  have hT : ∀ j k, k ∈ T j ↔ (-(j : ℤ) - 1) * n ≤ k ∧ k < (-(j : ℤ) - 1) * n + n := by
    intro j k
    simp only [T, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h₁, h₂⟩; exact ⟨(k - (-(j : ℤ) - 1) * n).toNat, by omega, by omega⟩
  have hdisj : ∀ j j' : ℕ, j < j' → Disjoint (T j) (T j') := by
    intro j j' hj
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [hT] at hk hk'
    have : (-(j' : ℤ) - 1) * n + n ≤ (-(j : ℤ) - 1) * n := by
      have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hj
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      nlinarith
    omega
  have hm : ∀ j, MeasurableSet (s j) := fun j =>
    MeasurableSet.pi (Finset.countable_toSet _) fun i _ => measurableSet_singleton _
  have hμ : ∀ S : Finset ℕ, Measure.infinitePi (fun _ : ℤ => ν) (⋂ j ∈ S, s j) =
      ∏ j ∈ S, ∏ i ∈ T j, ν {τ i} := by
    intro S
    have : (⋂ j ∈ S, s j) = ((S.biUnion T : Finset ℤ) : Set ℤ).pi fun i => {τ i} := by
      ext b
      simp only [s, mem_iInter, Set.mem_pi, Finset.coe_biUnion, mem_iUnion, Finset.mem_coe,
        exists_prop, forall_exists_index, and_imp]
      exact ⟨fun h i j hj hi => h j hj i hi, fun h j hj i hi => h i j hj hi⟩
    rw [this, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _, Finset.prod_biUnion]
    intro j _ j' _ hjj'
    rcases lt_or_gt_of_ne hjj' with h | h
    · exact hdisj _ _ h
    · exact (hdisj _ _ h).symm
  have hμ1 : ∀ j, Measure.infinitePi (fun _ : ℤ => ν) (s j) = ∏ i ∈ T j, ν {τ i} := by
    intro j; simpa using hμ {j}
  have hconst : ∀ j, ∏ i ∈ T j, ν {τ i} = ∏ i ∈ Finset.range n, ν {τ i} := by
    intro j
    rw [Finset.prod_image fun _ _ _ _ h => by simpa using h]
    exact Finset.prod_congr rfl fun i _ => by rw [hper]
  have hind : ProbabilityTheory.iIndepSet s (Measure.infinitePi fun _ : ℤ => ν) := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hm]
    intro S
    rw [hμ]
    exact Finset.prod_congr rfl fun j _ => (hμ1 j).symm
  have hlim : Measure.infinitePi (fun _ : ℤ => ν) (limsup s atTop) = 1 := by
    refine ProbabilityTheory.measure_limsup_eq_one hm hind ?_
    simp only [hμ1, hconst]
    refine ENNReal.tsum_const_eq_top_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi => hν _ ?_)
    rw [← hτ 0]
    simp only [block, List.mem_ofFn]
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, by simp⟩
  have hae := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2 hlim
  filter_upwards [hae] with b hb
  rw [mem_limsup_iff_frequently_mem] at hb
  refine (ncard_eq_minRank_iff g b).2 fun K => ?_
  obtain ⟨j, hj, hbj⟩ := frequently_atTop.1 hb K.natAbs
  refine ⟨(-(j : ℤ) - 1) * n, n, ?_, ?_⟩
  · have h1 : -(j : ℤ) ≤ K := by omega
    have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hpos
    have h3 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    nlinarith
  · convert hu using 4
    conv_rhs => rw [← hτ (-(j : ℤ) - 1)]
    apply List.ext_getElem
    · simp [block]
    · intro i h₁ h₂
      simp only [block, List.length_ofFn] at h₁
      simp only [block, List.getElem_ofFn]
      exact hbj _ (Finset.mem_coe.2 ((hT _ _).2 (by omega)))

/-- **The fewest orbits are generic.** For a discrete alphabet of letters, the letter sequences
carrying exactly `minRank g` orbits form a dense `G_δ` of `B^ℤ`. For a nonempty alphabet the
sequences carrying `|A|` orbits are dense as well exactly if some map `g_c` is bijective. -/
theorem isGδ_and_dense_minimal_orbits [Finite A] [TopologicalSpace B] [DiscreteTopology B]
    (g : B → A → A) :
    IsGδ {b : ℤ → B | (orbits g b).ncard = minRank g} ∧
      Dense {b : ℤ → B | (orbits g b).ncard = minRank g} ∧
      (Nonempty B → (Dense {b : ℤ → B | (orbits g b).ncard = Nat.card A} ↔
        ∃ c, Function.Bijective (g c))) := by
  refine ⟨isGδ_minimal g, dense_minimal g, fun _ => ⟨fun h => ?_, fun ⟨c, hc⟩ =>
    dense_of_agree fun b₀ M => ?_⟩⟩
  · obtain ⟨b, hb⟩ := h.nonempty
    obtain ⟨k₀, hk⟩ := (ncard_orbits g b).2.2.2.2.2.2.2.1 hb
    exact ⟨_, hk (k₀ - 1) (by omega)⟩
  refine ⟨fun k => if M ≤ k then b₀ k else c, ?_, fun i hi => by simp [ge_iff_le.1 hi]⟩
  refine (ncard_orbits g _).2.2.2.2.2.2.2.2 ⟨M, fun k hk => ?_⟩
  simpa [not_le.2 hk] using hc

/-- **The fewest orbits are almost sure.** If the letters are independent with a common law `ν`
that gives positive mass to every letter of one word with `minRank g` values, then almost every
letter sequence carries exactly `minRank g` orbits. This holds in particular if every letter has
positive mass. -/
theorem ae_ncard_orbits_eq_minRank [Finite A] [MeasurableSpace B] [MeasurableSingletonClass B]
    (g : B → A → A) (ν : Measure B) [IsProbabilityMeasure ν]
    (hν : ∃ u : List B, (range (wordMap g u)).ncard = minRank g ∧ ∀ c ∈ u, ν {c} ≠ 0) :
    ∀ᵐ b ∂Measure.infinitePi (fun _ : ℤ => ν), (orbits g b).ncard = minRank g :=
  ae_minimal g ν hν

/-- Independent uniform letters over a finite nonempty alphabet satisfy the hypothesis. -/
example {A B : Type} [Finite A] [Finite B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (g : B → A → A) :
    ∀ᵐ b ∂Measure.infinitePi (fun _ : ℤ => ProbabilityTheory.uniformOn (univ : Set B)),
      (orbits g b).ncard = minRank g := by
  obtain ⟨u, hu⟩ : ∃ u : List B, (range (wordMap g u)).ncard = minRank g :=
    Nat.sInf_mem (range_nonempty _)
  refine ae_ncard_orbits_eq_minRank g _ ⟨u, hu, fun c _ h => ?_⟩
  rw [ProbabilityTheory.uniformOn_eq_zero_iff (toFinite _)] at h
  simp at h

end D5.S1.Dynamics.Symbolic.SkewProductGenericity
