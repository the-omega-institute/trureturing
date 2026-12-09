/- GID: D5/S1/FixedPoints/FairPruningStabilization
   generality: G
   mirror-B: D5/B/S1/FixedPoints/FairPruningStabilization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fair pruning reaches the greatest common fixed subset with sharp call bounds. -/

module

public import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat

/-!
# Fair pruning on finite sets

Quantum Geometry §24.1 concerns the repeated use of one contracting update.
Here the calls use indexed monotone deletion rules. Krzysztof R. Apt,
*The Essence of Constraint Propagation*, §2.1, Chaotic Iteration Theorem 7 and
Stabilization Corollary 8 (pp. 184–185), gives the qualitative result in the
dual order. See the Verified locators in
https://github.com/the-omega-institute/trureturing/issues/42168,
DOI 10.1016/S0304-3975(99)00032-8, https://ir.cwi.nl/pub/17342/17342A.pdf.
The call bounds and the schedules attaining them give the quantitative extension.
-/

namespace D5.S1.FixedPoints.FairPruningStabilization

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

variable {X : Type u} {R : Type v}

/-- Call index `n` maps the state after `n` calls to the state after `n + 1` calls. -/
@[expose] public def states (U : R → Set X → Set X) (σ : ℕ → R) (A₀ : Set X) : ℕ → Set X
  | 0 => A₀
  | n + 1 => U (σ n) (states U σ A₀ n)

/-- Each rule is used arbitrarily late. -/
@[expose] public def Fair (σ : ℕ → R) : Prop :=
  ∀ n r, ∃ k, n ≤ k ∧ σ k = r

/-- Each half-open window of `B` call indices uses every rule. -/
@[expose] public def Bounded (B : ℕ) (σ : ℕ → R) : Prop :=
  ∀ n r, ∃ k, n ≤ k ∧ k < n + B ∧ σ k = r

/-- The union of all common fixed subsets of the initial set. -/
@[expose] public def core (U : R → Set X → Set X) (A₀ : Set X) : Set X :=
  ⋃₀ {A | A ⊆ A₀ ∧ ∀ r, U r A = A}

variable {U : R → Set X → Set X} {σ : ℕ → R} {A₀ : Set X}

private theorem core_greatest
    (hmono : ∀ r, Monotone (U r)) (hdel : ∀ r A, U r A ⊆ A) :
    IsGreatest {A | A ⊆ A₀ ∧ ∀ r, U r A = A} (core U A₀) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Set.sUnion_subset fun _ h => h.1
  · intro r
    apply Set.Subset.antisymm (hdel r _)
    apply Set.sUnion_subset
    intro A hA
    rw [← hA.2 r]
    exact hmono r (Set.subset_sUnion_of_mem hA)
  · intro A hA
    exact Set.subset_sUnion_of_mem hA

private theorem states_antitone (hdel : ∀ r A, U r A ⊆ A) :
    Antitone (states U σ A₀) :=
  antitone_nat_of_succ_le fun n => hdel (σ n) (states U σ A₀ n)

private theorem fixed_subset_states (hmono : ∀ r, Monotone (U r))
    {A : Set X} (hA : A ⊆ A₀) (hfix : ∀ r, U r A = A) (n : ℕ) :
    A ⊆ states U σ A₀ n := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    change A ⊆ U (σ n) (states U σ A₀ n)
    rw [← hfix (σ n)]
    exact hmono (σ n) ih

/-- A fair schedule stabilizes at the greatest common fixed subset of the initial set. -/
public theorem fair_stabilizes_at_core [Finite X]
    (hmono : ∀ r, Monotone (U r)) (hdel : ∀ r A, U r A ⊆ A) (hfair : Fair σ) :
    let C := core U A₀
    IsGreatest {A | A ⊆ A₀ ∧ ∀ r, U r A = A} C ∧
    ∃ N, ∀ n, N ≤ n → states U σ A₀ n = C := by
  have hcore := core_greatest (A₀ := A₀) hmono hdel
  have hanti : Antitone (states U σ A₀) := states_antitone hdel
  obtain ⟨N, htail⟩ := WellFoundedLT.antitone_chain_condition hanti
  have hfixed (r : R) : U r (states U σ A₀ N) = states U σ A₀ N := by
    obtain ⟨k, hk, hkr⟩ := hfair N r
    calc
      U r (states U σ A₀ N) = U (σ k) (states U σ A₀ k) := by
        rw [hkr, htail k hk]
      _ = states U σ A₀ (k + 1) := rfl
      _ = states U σ A₀ N := (htail _ (by omega)).symm
  have hle : states U σ A₀ N ⊆ core U A₀ :=
    hcore.2 ⟨hanti (Nat.zero_le N), hfixed⟩
  have hge := fixed_subset_states (σ := σ) hmono hcore.1.1 hcore.1.2 N
  exact ⟨hcore, N, fun n hn => (htail n hn).symm.trans (Set.Subset.antisymm hle hge)⟩

private theorem bounded_window_strict
    (hmono : ∀ r, Monotone (U r)) (hdel : ∀ r A, U r A ⊆ A)
    {B n : ℕ} (hbound : Bounded B σ) (hn : states U σ A₀ n ≠ core U A₀) :
    states U σ A₀ (n + B) ⊂ states U σ A₀ n := by
  have hanti : Antitone (states U σ A₀) := states_antitone hdel
  refine lt_of_le_of_ne (hanti (Nat.le_add_right n B)) ?_
  intro heq
  have hsame (k : ℕ) (hl : n ≤ k) (hu : k ≤ n + B) :
      states U σ A₀ k = states U σ A₀ n := by
    apply Set.Subset.antisymm (hanti hl)
    rw [← heq]
    exact hanti hu
  have hfix (r : R) : U r (states U σ A₀ n) = states U σ A₀ n := by
    obtain ⟨k, hl, hu, hr⟩ := hbound n r
    rw [← hr, ← hsame k hl (by omega)]
    exact (hsame (k + 1) (by omega) (by omega)).trans (hsame k hl (by omega)).symm
  have hcore := core_greatest (A₀ := A₀) hmono hdel
  exact hn (Set.Subset.antisymm
    (hcore.2 ⟨hanti (Nat.zero_le n), hfix⟩)
    (fixed_subset_states hmono hcore.1.1 hcore.1.2 n))

private theorem bounded_core_by [Finite X]
    (hmono : ∀ r, Monotone (U r)) (hdel : ∀ r A, U r A ⊆ A)
    {B : ℕ} (hbound : Bounded B σ) :
    ∀ n, B * (A₀ \ core U A₀).ncard ≤ n → states U σ A₀ n = core U A₀ := by
  have hcore := core_greatest (A₀ := A₀) hmono hdel
  have hinside := fixed_subset_states (σ := σ) hmono hcore.1.1 hcore.1.2
  have hanti : Antitone (states U σ A₀) := states_antitone hdel
  let remaining (n : ℕ) := (states U σ A₀ n \ core U A₀).ncard
  have hzero (n : ℕ) (h : remaining n = 0) : states U σ A₀ n = core U A₀ := by
    change (states U σ A₀ n \ core U A₀).ncard = 0 at h
    rw [Set.ncard_eq_zero, Set.sdiff_eq_empty] at h
    exact Set.Subset.antisymm h (hinside n)
  have hcount (k : ℕ) : remaining (B * k) ≤ remaining 0 - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      by_cases heq : states U σ A₀ (B * k) = core U A₀
      · have hstay : states U σ A₀ (B * k + B) = core U A₀ := by
          apply Set.Subset.antisymm _ (hinside _)
          exact (hanti (Nat.le_add_right _ _)).trans heq.le
        simp [remaining, hstay]
      · have hstrict := bounded_window_strict hmono hdel hbound heq
        have hcard := Set.ncard_lt_ncard hstrict
        have hbefore : remaining (B * k) =
            (states U σ A₀ (B * k)).ncard - (core U A₀).ncard :=
          Set.ncard_sdiff (hinside _)
        have hafter : remaining (B * k + B) =
            (states U σ A₀ (B * k + B)).ncard - (core U A₀).ncard :=
          Set.ncard_sdiff (hinside _)
        have hle := Set.ncard_mono (hinside (B * k + B))
        omega
  intro n hn
  have heq : states U σ A₀ (B * remaining 0) = core U A₀ :=
    hzero _ (Nat.eq_zero_of_le_zero (by simpa using hcount (remaining 0)))
  exact Set.Subset.antisymm ((hanti hn).trans heq.le) (hinside n)

/-- The exact worst-case call count for `d` deletions with a positive number of rules. -/
@[expose] public def stabilizationCalls (m B d : ℕ) : ℕ :=
  match m with
  | 0 | 1 => d
  | _ + 2 => B * d

private def stabilizationPeriod (m B : ℕ) : ℕ := stabilizationCalls m B 1

private theorem stabilizationCalls_mul (m B d : ℕ) :
    stabilizationCalls m B d = stabilizationPeriod m B * d := by
  match m with
  | 0 | 1 | _ + 2 => simp [stabilizationCalls, stabilizationPeriod]

private theorem stabilizationPeriod_eq (m B : ℕ) :
    stabilizationPeriod m B = if m ≤ 1 then 1 else B := by
  match m with
  | 0 | 1 => rfl
  | k + 2 => simp [stabilizationPeriod, stabilizationCalls]

private theorem bounded_stabilizes_by
    {m B : ℕ} {U : Fin m → Set X → Set X} {σ : ℕ → Fin m} [Finite X]
    (hmono : ∀ r, Monotone (U r)) (hdel : ∀ r A, U r A ⊆ A) (hbound : Bounded B σ) :
    ∀ n, stabilizationCalls m B (A₀ \ core U A₀).ncard ≤ n →
      states U σ A₀ n = core U A₀ := by
  by_cases hm : m ≤ 1
  · have : Subsingleton (Fin m) := ⟨fun a b => Fin.ext (by omega)⟩
    have hone : Bounded 1 σ := fun n r =>
      ⟨n, le_rfl, Nat.lt_succ_self n, Subsingleton.elim _ r⟩
    simpa [stabilizationCalls_mul, stabilizationPeriod_eq, hm] using
      bounded_core_by (A₀ := A₀) hmono hdel hone
  · simpa [stabilizationCalls_mul, stabilizationPeriod_eq, hm] using
      bounded_core_by (A₀ := A₀) hmono hdel hbound

private theorem window_residue {P : ℕ} (hP : 0 < P) (n : ℕ) {r : ℕ} (hr : r < P) :
    ∃ k, n ≤ k ∧ k < n + P ∧ (k + 1) % P = r := by
  have hdiv := Nat.div_add_mod (n + 1) P
  have hrem := Nat.mod_lt (n + 1) hP
  let start := P * ((n + 1) / P)
  change start + (n + 1) % P = n + 1 at hdiv
  by_cases h : (n + 1) % P ≤ r
  · refine ⟨start + r - 1, by omega, by omega, ?_⟩
    rw [show start + r - 1 + 1 = start + r by omega]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · refine ⟨start + P + r - 1, by omega, by omega, ?_⟩
    rw [show start + P + r - 1 + 1 = start + P + r by omega]
    rw [show start + P = P * ((n + 1) / P + 1) by simp [start, Nat.mul_succ]]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private def periodicSchedule {m : ℕ} (hm : 0 < m) (P : ℕ) (n : ℕ) : Fin m :=
  ⟨min ((n + 1) % P) (m - 1), by omega⟩

private theorem periodic_bounded {m P B : ℕ} (hm : 0 < m) (hmP : m ≤ P) (hPB : P ≤ B) :
    Bounded B (periodicSchedule hm P) := by
  intro n r
  have hr : r.val < P := r.isLt.trans_le hmP
  obtain ⟨k, hn, hk, hmod⟩ := window_residue (hm.trans_le hmP) n hr
  refine ⟨k, hn, by omega, Fin.ext ?_⟩
  have hrm := r.isLt
  simp [periodicSchedule, hmod, Nat.min_eq_left (show r.val ≤ m - 1 by omega)]

private theorem bounded_schedule_exists_iff {m B : ℕ} (hm : 0 < m) :
    (∃ σ : ℕ → Fin m, Bounded B σ) ↔ m ≤ B := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hsurj : Function.Surjective (fun k : Fin B => σ k.val) := by
      intro r
      obtain ⟨k, _, hk, hr⟩ := hσ 0 r
      exact ⟨⟨k, by simpa using hk⟩, hr⟩
    simpa using Fintype.card_le_of_surjective _ hsurj
  · intro h
    exact ⟨periodicSchedule hm B, periodic_bounded hm h le_rfl⟩

private def dropLargest {d : ℕ} (A : Set (Fin d)) : Set (Fin d) :=
  {i ∈ A | ∃ j ∈ A, i < j}

private theorem dropLargest_segment {d t : ℕ} (ht : t ≤ d) :
    dropLargest {i : Fin d | i.val < t} = {i : Fin d | i.val < t - 1} := by
  ext i
  change (i.val < t ∧ ∃ j : Fin d, j.val < t ∧ i.val < j.val) ↔ i.val < t - 1
  constructor
  · rintro ⟨_, j, hj, hij⟩
    omega
  · intro hi
    refine ⟨by omega, ⟨i.val + 1, by omega⟩, ?_, ?_⟩
    · change i.val + 1 < t
      omega
    · change i.val < i.val + 1
      omega

private theorem sharp_stabilization_witness {m B : ℕ} (hm : 0 < m) (hB : m ≤ B) (d : ℕ) :
    ∃ (U : Fin m → Set (Fin d) → Set (Fin d)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Bounded B σ ∧
      core U Set.univ = ∅ ∧ (Set.univ \ core U Set.univ).ncard = d ∧
      ∀ n, states U σ Set.univ n = core U Set.univ ↔
        stabilizationCalls m B d ≤ n := by
  let P := stabilizationPeriod m B
  have hmP : m ≤ P := by
    rw [show P = stabilizationPeriod m B by rfl, stabilizationPeriod_eq]
    split <;> omega
  have hPB : P ≤ B := by
    rw [show P = stabilizationPeriod m B by rfl, stabilizationPeriod_eq]
    split <;> omega
  have hP := hm.trans_le hmP
  let σ := periodicSchedule hm P
  let U (r : Fin m) (A : Set (Fin d)) : Set (Fin d) :=
    if r.val = 0 then dropLargest A else A
  have hmono (r : Fin m) : Monotone (U r) := by
    intro A S hAS
    dsimp only [U]
    split
    · rintro i ⟨hi, j, hj, hij⟩
      exact ⟨hAS hi, j, hAS hj, hij⟩
    · exact hAS
  have hdel (r : Fin m) (A : Set (Fin d)) : U r A ⊆ A := by
    dsimp only [U]
    split
    · exact fun _ hi => hi.1
    · exact Set.Subset.rfl
  have hactive (n : ℕ) : (σ n).val = 0 ↔ (n + 1) % P = 0 := by
    change min ((n + 1) % P) (m - 1) = 0 ↔ (n + 1) % P = 0
    by_cases h : m = 1
    · have hp : P = 1 := by simp [P, h, stabilizationPeriod, stabilizationCalls]
      simp [h, hp, Nat.mod_one]
    · omega
  have horbit (n : ℕ) : states U σ Set.univ n = {i : Fin d | i.val < d - n / P} := by
    induction n with
    | zero => ext i; simp [states]
    | succ n ih =>
      change U (σ n) (states U σ Set.univ n) = _
      rw [ih]
      by_cases h : (n + 1) % P = 0
      · rw [show U (σ n) _ = dropLargest _ from ite_eq_left ((hactive n).mpr h),
            dropLargest_segment (Nat.sub_le ..), Nat.succ_div_of_mod_eq_zero h]
        exact congrArg (fun t => {i : Fin d | i.val < t}) (by omega)
      · have hn : (σ n).val ≠ 0 := fun hz => h ((hactive n).mp hz)
        rw [show U (σ n) _ = _ from ite_eq_right hn, Nat.succ_div_of_mod_ne_zero h]
  have hempty (n : ℕ) : states U σ Set.univ n = ∅ ↔ P * d ≤ n := by
    rw [horbit]
    constructor
    · intro h
      by_contra hn
      have hd : ¬ d ≤ n / P := fun hle =>
        hn (Nat.mul_comm d P ▸ (Nat.le_div_iff_mul_le hP).mp hle)
      have hdpos : 0 < d := Nat.zero_le (n / P) |>.trans_lt (Nat.lt_of_not_ge hd)
      let i : Fin d := ⟨0, hdpos⟩
      have hz : i ∈ {j : Fin d | j.val < d - n / P} := by
        change 0 < d - n / P
        omega
      rwa [h] at hz
    · intro hn
      have hd : d ≤ n / P :=
        (Nat.le_div_iff_mul_le hP).mpr (Nat.mul_comm P d ▸ hn)
      ext i
      simp [Nat.sub_eq_zero_of_le hd]
  have hcore := core_greatest (A₀ := Set.univ) hmono hdel
  have hcoreEmpty : core U Set.univ = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rw [← (hempty (P * d)).mpr le_rfl]
    exact fixed_subset_states hmono hcore.1.1 hcore.1.2 _
  refine ⟨U, σ, hmono, hdel, periodic_bounded hm hmP hPB, hcoreEmpty, ?_, ?_⟩
  · simp [hcoreEmpty]
  · intro n
    rw [hcoreEmpty]
    simpa only [stabilizationCalls_mul] using hempty n

private theorem fair_delay_unbounded {m : ℕ} (hm : 2 ≤ m) (T : ℕ) :
    ∃ (U : Fin m → Set (Fin 1) → Set (Fin 1)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Fair σ ∧
      (Set.univ \ core U Set.univ).ncard = 1 ∧
      states U σ Set.univ T ≠ core U Set.univ := by
  obtain ⟨U, σ, hmono, hdel, hbound, _, hcard, htime⟩ :=
    sharp_stabilization_witness (m := m) (B := m + T) (by omega) (by omega) 1
  have hfair : Fair σ := by
    intro n r
    obtain ⟨k, hnk, _, hkr⟩ := hbound n r
    exact ⟨k, hnk, hkr⟩
  exact ⟨U, σ, hmono, hdel, hfair, hcard, fun h => by
    have hle := (htime T).mp h
    simp [stabilizationCalls_mul, stabilizationPeriod_eq, show ¬ m ≤ 1 by omega] at hle
    omega⟩

/-- Feasible windows, the attained worst-case call count, and unbounded delay under fairness. -/
public theorem exact_stabilization_time {m B : ℕ} (hm : 0 < m) :
    let calls := stabilizationCalls m B
    ((∃ σ : ℕ → Fin m, Bounded B σ) ↔ m ≤ B) ∧
    (∀ {X : Type u} [Finite X] {U : Fin m → Set X → Set X} {σ : ℕ → Fin m}
      {A₀ : Set X}, (∀ r, Monotone (U r)) → (∀ r A, U r A ⊆ A) → Bounded B σ →
      ∀ n, calls (A₀ \ core U A₀).ncard ≤ n → states U σ A₀ n = core U A₀) ∧
    (m ≤ B → ∀ d, ∃ (U : Fin m → Set (Fin d) → Set (Fin d)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Bounded B σ ∧
      core U Set.univ = ∅ ∧ (Set.univ \ core U Set.univ).ncard = d ∧
      ∀ n, states U σ Set.univ n = core U Set.univ ↔ calls d ≤ n) ∧
    (2 ≤ m → ∀ T, ∃ (U : Fin m → Set (Fin 1) → Set (Fin 1)) (σ : ℕ → Fin m),
      (∀ r, Monotone (U r)) ∧ (∀ r A, U r A ⊆ A) ∧ Fair σ ∧
      (Set.univ \ core U Set.univ).ncard = 1 ∧ states U σ Set.univ T ≠ core U Set.univ) :=
  ⟨bounded_schedule_exists_iff hm, fun hmono hdel hbound =>
    bounded_stabilizes_by hmono hdel hbound, sharp_stabilization_witness hm, fair_delay_unbounded⟩

end D5.S1.FixedPoints.FairPruningStabilization
