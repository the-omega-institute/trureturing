/- GID: D5/S3/Entropy/CsirmazIngleton/JournalEquationFour
   generality: G
   mirror-B: D5/B/S3/Entropy/CsirmazIngleton/JournalEquationFour
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The Csirmaz journal inequality for discrete and almost-entropic laws. -/

/-
admission_basis: open-problem-resolution for Csirmaz, Mathematics 14(16), 3015,
section 6, equation (4), and preregistration #40669.
proof_shape: content for the almost-entropic and discrete endpoints.
escape_witness: the closed linear halfspace on 63 coordinates and simultaneous convergence
of marginal entropies under finite coarsening of one joint PMF.
Direct dependencies: the finite journal row and the normalized finite entropy profiles.
Escape audit exception: https://github.com/the-omega-institute/trureturing/issues/40696.
-/

import D5.S3.Entropy.CsirmazIngleton.FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

set_option autoImplicit false

namespace D5.S3.Entropy.CsirmazIngleton

open Filter
open scoped ENNReal Topology

noncomputable section

variable {α β : Type*}

def realMass (p : PMF α) (a : α) : ℝ := (p a).toReal

def entropyAtom (p : PMF α) (a : α) : ℝ := Real.negMulLog (realMass p a)

def discreteEntropy (p : PMF α) : ℝ := ∑' a, entropyAtom p a

private theorem realMass_nonneg (p : PMF α) (a : α) : 0 ≤ realMass p a :=
  ENNReal.toReal_nonneg

private theorem sum_realMass [Fintype α] (p : PMF α) : ∑ a, realMass p a = 1 := by
  have h := ENNReal.tsum_toReal_eq p.apply_ne_top
  rw [p.tsum_coe, ENNReal.toReal_one, tsum_fintype] at h
  exact h.symm

private theorem entropyAtom_nonneg (p : PMF α) (a : α) : 0 ≤ entropyAtom p a :=
  Real.negMulLog_nonneg (realMass_nonneg p a)
    (by simpa [realMass] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a))

private theorem realMass_map_fiber (p : PMF α) (f : α → β) (b : β) :
    realMass (p.map f) b = ∑' a : {a // f a = b}, realMass p a := by
  classical
  unfold realMass
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
  · let fiber : Set α := {a | f a = b}
    calc
      _ = ∑' a, fiber.indicator (fun a => (p a).toReal) a := by
        apply tsum_congr
        intro a
        by_cases ha : f a = b
        · simp [fiber, Set.indicator, ha]
        · simp [fiber, Set.indicator, ha, Ne.symm ha]
      _ = _ := (tsum_subtype fiber (fun a => (p a).toReal)).symm
  · intro a
    split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

private theorem entropyAtom_map_le_fiber (p : PMF α) (f : α → β)
    (hp : Summable (entropyAtom p)) (b : β) :
    entropyAtom (p.map f) b ≤ ∑' a : {a // f a = b}, entropyAtom p a := by
  let q := realMass (p.map f) b
  let m := fun a : {a // f a = b} => realMass p a
  have hmass : Summable m := (ENNReal.summable_toReal p.tsum_coe_ne_top).subtype _
  have hq : q = ∑' a, m a := realMass_map_fiber p f b
  have hle (a : {a // f a = b}) : m a ≤ q := by
    rw [hq]
    exact hmass.le_tsum a (fun i _ => realMass_nonneg p i)
  have hatom (a : {a // f a = b}) : m a * -Real.log q ≤ entropyAtom p a := by
    have hm : 0 ≤ m a := realMass_nonneg p a
    rcases hm.eq_or_lt with hm | hm
    · simp [entropyAtom, ← hm, m]
    · rw [entropyAtom, Real.negMulLog_def]
      change m a * -Real.log q ≤ -(m a) * Real.log (m a)
      rw [neg_mul, mul_neg]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hm (hle a)) hm.le)
  calc
    entropyAtom (p.map f) b = q * -Real.log q := by
      simp [entropyAtom, Real.negMulLog_def, q]
    _ = ∑' a, m a * -Real.log q := by rw [hmass.tsum_mul_right, ← hq]
    _ ≤ _ := (hmass.mul_right _).tsum_le_tsum hatom (hp.subtype _)

/-- The entropy atoms of a deterministic image are summable and their sum is at most the
entropy of the source. Each fiber is bounded by the sum of the source entropy atoms in it. -/
private theorem entropy_map_bound (p : PMF α) (f : α → β) (hp : Summable (entropyAtom p)) :
    Summable (entropyAtom (p.map f)) ∧ discreteEntropy (p.map f) ≤ discreteEntropy p := by
  let e := Equiv.sigmaFiberEquiv f
  have h : Summable (entropyAtom p ∘ e) := e.summable_iff.mpr hp
  have hbound := entropyAtom_map_le_fiber p f hp
  have hq := Summable.of_nonneg_of_le (entropyAtom_nonneg (p.map f)) hbound h.sigma
  refine ⟨hq, (hq.tsum_le_tsum hbound h.sigma).trans_eq ?_⟩
  exact h.tsum_sigma.symm.trans (e.tsum_eq (entropyAtom p))

private theorem map_at_singleton_fiber (p : PMF α) (f : α → β) (a : α)
    (ha : ∀ x, f x = f a → x = a) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro x hx
    rw [ite_eq_right (fun h => hx (ha x h.symm))]

/-- If a finite collection of points has singleton fibers, the entropy lost in the finite
image is bounded by the sum left over after taking those points' entropy atoms. -/
private theorem entropy_map_residual [Fintype β] (p : PMF α) (f : α → β)
    (hp : Summable (entropyAtom p)) (s : Finset α)
    (hs : ∀ a ∈ s, ∀ x, f x = f a → x = a) :
    0 ≤ discreteEntropy p - discreteEntropy (p.map f) ∧
      discreteEntropy p - discreteEntropy (p.map f) ≤
        discreteEntropy p - ∑ a ∈ s, entropyAtom p a := by
  classical
  have hinj : Set.InjOn f s := fun a ha b _ hab => (hs a ha b hab.symm).symm
  have hsum : ∑ a ∈ s, entropyAtom p a ≤ discreteEntropy (p.map f) := by
    unfold discreteEntropy
    rw [tsum_fintype]
    calc
      ∑ a ∈ s, entropyAtom p a = ∑ b ∈ s.image f, entropyAtom (p.map f) b := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun a ha => by
          simp only [entropyAtom, realMass, map_at_singleton_fiber p f a (hs a ha)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => entropyAtom_nonneg _ b)
  exact ⟨sub_nonneg.mpr (entropy_map_bound p f hp).2, sub_le_sub_left hsum _⟩

/-- Finite coarsenings whose fibers eventually isolate each input point recover
the full entropy of a summable law. The finite alphabets can vary with the index. -/
private theorem tendsto_entropy_finite_maps {ι : Type*} {L : Filter ι} {β : ι → Type*}
    [∀ i, Fintype (β i)] (p : PMF α) (hp : Summable (entropyAtom p))
    (f : ∀ i, α → β i) (hf : ∀ a, ∀ᶠ i in L, ∀ x, f i x = f i a → x = a) :
    Tendsto (fun i => discreteEntropy (p.map (f i))) L (𝓝 (discreteEntropy p)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnet : Tendsto (fun s : Finset α => ∑ a ∈ s, entropyAtom p a)
      atTop (𝓝 (discreteEntropy p)) := hp.hasSum
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp hnet) ε hε).exists
  filter_upwards [(Filter.eventually_all_finset s).mpr (fun a _ => hf a)] with i hi
  have hres := entropy_map_residual p (f i) hp s hi
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hres.1))]
  rw [neg_sub]
  apply hres.2.trans_lt
  have hle : ∑ a ∈ s, entropyAtom p a ≤ discreteEntropy p :=
    hp.sum_le_tsum s (fun a _ => entropyAtom_nonneg p a)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hs
  exact hs

end

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open Original Set

noncomputable section

/-- The journal row as a continuous linear functional on the full profile. -/
private def journalFourLinear (k : ℕ) : Profile Original →L[ℝ] ℝ :=
  let eval : Finset Original → (Profile Original →L[ℝ] ℝ) :=
    ContinuousLinearMap.proj
  let info (X Y W : Finset Original) :=
    eval (X ∪ W) + eval (Y ∪ W) - eval W - eval (X ∪ Y ∪ W)
  let X : Finset Original := {.x}
  let Y : Finset Original := {.y}
  let A : Finset Original := {.a}
  let B : Finset Original := {.b}
  let C : Finset Original := {.c}
  let D : Finset Original := {.d}
  let ing (P Q : Finset Original) := info X Y P + info X Y Q + info P Q ∅ - info X Y ∅
  let delta (P : Finset Original) := info X P Y + info Y P X
  (2 ^ k - 1 : ℝ) • (ing A B + ing C D + delta B) +
    (((k : ℝ) + 1) * 2 ^ k - 1) • delta A +
    (((k : ℝ) - 1) * (2 ^ k - 1)) • delta B + info X Y A

private theorem journalFour_iff_linear (H : Profile Original) (k : ℕ) :
    journalFour H k ↔ 0 ≤ journalFourLinear k H := by
  simp only [journalFour, journalFourLinear, ingleton, remainder, defect, cmi,
    add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.union_empty]

abbrev NonemptyCoordinate := {S : Finset Original // S.Nonempty}

example : Fintype.card NonemptyCoordinate = 63 := by decide

def nonemptyCoordinates (H : Profile Original) : NonemptyCoordinate → ℝ :=
  fun S => H S

/-- Fill in the empty coordinate with its Shannon value. -/
private def withEmptyZero : (NonemptyCoordinate → ℝ) →L[ℝ] Profile Original :=
  ContinuousLinearMap.pi fun S =>
    if hS : S.Nonempty then ContinuousLinearMap.proj (⟨S, hS⟩ : NonemptyCoordinate) else 0

private theorem withEmptyZero_nonemptyCoordinates {H : Profile Original} (hH : H ∅ = 0) :
    withEmptyZero (nonemptyCoordinates H) = H := by
  funext S
  by_cases hS : S.Nonempty
  · simp [withEmptyZero, nonemptyCoordinates, hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa [withEmptyZero] using hH.symm

/-- On the nonempty coordinates the row is again a closed linear halfspace. -/
private theorem isClosed_journalFour_nonempty (k : ℕ) :
    IsClosed {h | journalFour (withEmptyZero h) k} := by
  simp only [journalFour_iff_linear]
  exact isClosed_Ici.preimage ((journalFourLinear k).comp withEmptyZero).continuous

universe u

/-- The finite-law profiles on the nonempty coordinates, in entropy units scaled by c. -/
def finiteEntropyVectors (c : ℝ) : Set (NonemptyCoordinate → ℝ) :=
  {h | ∃ (Ω : Type u) (α : Original → Type u) (_ : Fintype Ω)
      (_ : ∀ l, Fintype (α l)) (p : Ω → ℝ) (f : Ω → ∀ l, α l),
      ((∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) ∧
      h = nonemptyCoordinates (c • finiteProfile p f)}

/-- Almost-entropic in the 63 nonempty coordinates, with the empty coordinate set to zero.
For base b > 1 take c = 1 / log b. For nats take c = 1. -/
def AlmostEntropic (c : ℝ) (H : Profile Original) : Prop :=
  H ∅ = 0 ∧ nonemptyCoordinates H ∈ closure (finiteEntropyVectors.{u} c)

private theorem journal_four_almostEntropic {c : ℝ} (hc : 0 ≤ c) {H : Profile Original}
    (hH : AlmostEntropic.{u} c H) (k : ℕ) : journalFour H k := by
  let K := withEmptyZero ⁻¹' {G | journalFour G k}
  have hclosed : IsClosed K := isClosed_journalFour_nonempty k
  have hsub : finiteEntropyVectors.{u} c ⊆ K := by
    rintro h ⟨Ω, α, _, _, p, f, hp, rfl⟩
    change journalFour (withEmptyZero (nonemptyCoordinates (c • finiteProfile p f))) k
    rw [withEmptyZero_nonemptyCoordinates]
    · rw [journalFour_iff_linear, map_smul, smul_eq_mul]
      exact mul_nonneg hc ((journalFour_iff_linear _ _).mp (journal_four_finite p hp f k))
    · simp [finiteProfile_empty p f hp]
  have hmem := closure_minimal hsub hclosed hH.2
  change journalFour (withEmptyZero (nonemptyCoordinates H)) k at hmem
  rwa [withEmptyZero_nonemptyCoordinates hH.1] at hmem

/-- The almost-entropic inequality in the logarithm base used to define the profiles. -/
theorem journal_four_almostEntropic_base {b : ℝ} (hb : 1 < b) {H : Profile Original}
    (hH : AlmostEntropic.{u} (Real.log b)⁻¹ H) (k : ℕ) (_hk : 1 ≤ k) : journalFour H k :=
  journal_four_almostEntropic (inv_nonneg.mpr (Real.log_pos hb).le) hH k

end

end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open Filter Set
open scoped Topology

open D5.S3.Entropy.MaxEntropy (shannonEntropy)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)

noncomputable section

universe u v

variable {Ω : Type v} {α : Original → Type u}

/-- Each marginal of a discrete joint law is the PMF of the corresponding coordinate readout. -/
def discreteProfile (p : PMF Ω) (f : Ω → ∀ l, α l) : Profile Original :=
  fun S => discreteEntropy (p.map fun ω => S.restrict (f ω))

/-- Nonnegative entropy series are finite exactly when summable. -/
def FiniteMarginalEntropy (p : PMF Ω) (f : Ω → ∀ l, α l) : Prop :=
  ∀ S : Finset Original, Summable (entropyAtom (p.map fun ω => S.restrict (f ω)))

private theorem discreteProfile_empty (p : PMF Ω) (f : Ω → ∀ l, α l) :
    discreteProfile p f ∅ = 0 := by
  let : Unique ((i : (∅ : Finset Original)) → α i) :=
    { default := fun i => False.elim (Finset.notMem_empty i.1 i.2)
      uniq := fun _ => funext fun i => False.elim (Finset.notMem_empty i.1 i.2) }
  let q := p.map fun ω => (∅ : Finset Original).restrict (f ω)
  have hm := sum_realMass q
  rw [Fintype.sum_unique] at hm
  change discreteEntropy q = 0
  simp [discreteEntropy, tsum_fintype, entropyAtom, hm]

private theorem realMass_map_eq_pushforward {A B : Type*} [Fintype A] (p : PMF A) (f : A → B) :
    realMass (p.map f) = pushforward f (realMass p) := by
  classical
  funext b
  rw [realMass, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · unfold pushforward
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f a = b
    · simp [h, realMass]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

private theorem finiteProfile_realMass {A : Type*} [Fintype A] {β : Original → Type*}
    [∀ i, Fintype (β i)] (p : PMF A) (f : A → ∀ i, β i) :
    finiteProfile (realMass p) f = discreteProfile p f := by
  funext S
  unfold finiteProfile discreteProfile discreteEntropy
  rw [← realMass_map_eq_pushforward]
  simp only [shannonEntropy, tsum_fintype, entropyAtom]

private abbrev Retained (s : Finset (Sigma α)) (i : Original) :=
  {a : α i // Sigma.mk i a ∈ s}

private instance (s : Finset (Sigma α)) (i : Original) : Fintype (Retained s i) :=
  Fintype.ofInjective (fun a => (⟨⟨i, a.1⟩, a.2⟩ : s)) (by
    intro a b hab
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val hab)).2)

private abbrev Coarse (s : Finset (Sigma α)) (i : Original) := Option (Retained s i)

/-- Keep the selected atoms and send all other values of the coordinate to one symbol. -/
private def coarsen (s : Finset (Sigma α)) (i : Original) (a : α i) : Coarse s i := by
  classical
  exact if ha : Sigma.mk i a ∈ s then some ⟨a, ha⟩ else none

private def coarsenMarginal (S : Finset Original) (s : Finset (Sigma α))
    (a : ∀ i : S, α i) : ∀ i : S, Coarse s i :=
  fun i => coarsen s i (a i)

private theorem eventually_singleton_marginal (S : Finset Original) (a : ∀ i : S, α i) :
    ∀ᶠ s : Finset (Sigma α) in atTop,
      ∀ x, coarsenMarginal S s x = coarsenMarginal S s a → x = a := by
  classical
  filter_upwards [Filter.eventually_all.mpr
    (fun i : S => eventually_finset_mem_atTop (⟨i, a i⟩ : Sigma α))] with s ha
  intro x hx
  funext i
  have heq := congrFun hx i
  change coarsen s i (x i) = coarsen s i (a i) at heq
  by_cases hxi : (⟨i, x i⟩ : Sigma α) ∈ s
  · simpa [coarsen, hxi, ha i] using heq
  · simp [coarsen, hxi, ha i] at heq

private def coarsenedLaw (p : PMF Ω) (f : Ω → ∀ l, α l) (s : Finset (Sigma α)) :
    PMF (∀ i, Coarse s i) :=
  p.map fun ω i => coarsen s i (f ω i)

private def coarsenedProfile (p : PMF Ω) (f : Ω → ∀ l, α l) (s : Finset (Sigma α)) :
    Profile Original :=
  finiteProfile (realMass (coarsenedLaw p f s)) id

/-- Restriction of the coarsened joint law is coarsening of the original restricted law.
The same coarsened joint law supplies every entropy coordinate. -/
private theorem coarsenedProfile_eq (p : PMF Ω) (f : Ω → ∀ l, α l)
    (s : Finset (Sigma α)) (S : Finset Original) :
    coarsenedProfile p f s S =
      discreteEntropy ((p.map fun ω => S.restrict (f ω)).map (coarsenMarginal S s)) := by
  unfold coarsenedProfile coarsenedLaw
  rw [finiteProfile_realMass]
  unfold discreteProfile
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem tendsto_coarsenedProfile (p : PMF Ω) (f : Ω → ∀ l, α l)
    (hp : FiniteMarginalEntropy p f) :
    Tendsto (coarsenedProfile p f) atTop (𝓝 (discreteProfile p f)) := by
  apply tendsto_pi_nhds.mpr
  intro S
  simp only [coarsenedProfile_eq, discreteProfile]
  exact tendsto_entropy_finite_maps _ (hp S) (coarsenMarginal S)
    (eventually_singleton_marginal S)

/-- A joint discrete law with finite marginal entropies is in the Euclidean
closure of finite-alphabet entropy profiles. -/
private theorem discreteProfile_almostEntropic (p : PMF Ω) (f : Ω → ∀ l, α l)
    (hp : FiniteMarginalEntropy p f) (c : ℝ) :
    AlmostEntropic.{u} c (c • discreteProfile p f) := by
  classical
  refine ⟨by simp [discreteProfile_empty p f], ?_⟩
  have ht : Tendsto (fun s => nonemptyCoordinates (c • coarsenedProfile p f s))
      atTop (𝓝 (nonemptyCoordinates (c • discreteProfile p f))) := by
    apply tendsto_pi_nhds.mpr
    intro S
    exact tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_coarsenedProfile p f hp) S.1)
  apply mem_closure_of_tendsto ht
  refine Filter.Eventually.of_forall fun s => ?_
  exact ⟨_, _, inferInstance, inferInstance, realMass (coarsenedLaw p f s), id,
    ⟨realMass_nonneg _, sum_realMass _⟩, rfl⟩

/-- Journal equation (4) for all discrete joint laws of finite marginal entropy in
any fixed logarithm base b > 1. -/
theorem journal_four_discrete (p : PMF Ω) (f : Ω → ∀ l, α l)
    (hp : FiniteMarginalEntropy p f) (b : ℝ) (hb : 1 < b)
    (k : ℕ) (_hk : 1 ≤ k) :
    journalFour ((Real.log b)⁻¹ • discreteProfile p f) k :=
  journal_four_almostEntropic (inv_nonneg.mpr (Real.log_pos hb).le)
    (discreteProfile_almostEntropic p f hp _) k

end

end D5.S3.Entropy.CsirmazIngleton
