/- GID: D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity
   generality: G
   mirror-B: D5/B/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Tactic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.claim; result=D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.result; claim=D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/OrderedPinnacleLogConcavity.claim
   digest: Positive-size ordered pinnacle counts are log-concave. The empty word fails at one. -/

/-
Per-result admission under CLAUDE.md §3.2, preregistered in #41911:
  result:
    proof_shape: content
    admission_basis: open-problem-resolution (Question 8.6(b), Refuted)
    escape_witness: empty_counts, used to contradict the inequality at size one.
    Direct frozen dependency: D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord
      owner statement_id: sha256:ebe4f132492579b0a9c3445d205c6f52283cd4a320658e87f1f098ea2b7c64ba
  pin_succ_eq_two_mul:
    proof_shape: content
    admission_basis: escape-witness
    escape_witness: insertAtEnds_injective and insertAtEnds_surjective construct the
      preregistered exact bijection Fibre n σ ⊕ Fibre n σ ≃ Fibre (n + 1) σ for
      0 < n and n + 1 ∉ σ. Nat.card_congr applies that bijection in the proof.
    Direct frozen dependency: D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord
      owner statement_id: sha256:ebe4f132492579b0a9c3445d205c6f52283cd4a320658e87f1f098ea2b7c64ba
  positive_logConcave:
    proof_shape: content
    admission_basis: escape-witness
    escape_witness: pin_zero_of_large gives a zero preceding count when a required label
      is out of range. Otherwise the preregistered endpoint bijection via
      pin_succ_eq_two_mul is used for both consecutive steps.
    Direct frozen dependency: D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord
      owner statement_id: sha256:ebe4f132492579b0a9c3445d205c6f52283cd4a320658e87f1f098ea2b7c64ba
  nonempty_logConcave:
    proof_shape: content
    admission_basis: escape-witness
    escape_witness: the endpoint bijection on the live path through positive_logConcave
      for n ≥ 2, and nonempty_zero_start for n = 1, give the preregistered nonempty range.
    Direct frozen dependency: D5/S0/Certificates/Combinatorics/LiangSaganPinnacle/Result.pinnacleWord
      owner statement_id: sha256:ebe4f132492579b0a9c3445d205c6f52283cd4a320658e87f1f098ea2b7c64ba

Definitions (bind-only, used on the live proof paths):
  pin: claim, pin_succ_eq_two_mul, both log-concavity theorems.
  claim: result.
The open-problem-resolution basis covers result and its live support declarations.
The three general results have independent escape-witness admission under the same
preregistration. The certified-instance utility applies to the literal refutation.
-/

import D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.Result

/-!
# Log-concavity of ordered pinnacle counts

Liang and Sagan's Question 8.6(b) asks about the counts for a fixed ordered
pinnacle word. With size zero included as in Section 1, the empty word
fails the inequality centered at size one. On positive sizes the inequality
holds for every word. A nonempty word also satisfies the inequality at size one.
-/

noncomputable section
namespace D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity

open D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.Result (pinnacleWord)

/-- The number of permutations of size `n` with the ordered, one-based pinnacle word `σ`. -/
def pin (n : ℕ) (σ : List ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // (pinnacleWord π).map (fun v => v.val + 1) = σ}

private theorem word_eq_nil_of_le_two {n : ℕ} (hn : n ≤ 2) (π : Equiv.Perm (Fin n)) :
    pinnacleWord π = [] := by
  unfold pinnacleWord
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro j _
  simp only [decide_eq_true_eq]
  rintro ⟨l, r, hl, hr, _, _⟩
  have hright := r.isLt
  omega

private theorem pin_nil_of_le_two {n : ℕ} (hn : n ≤ 2) : pin n [] = n.factorial := by
  let e : {π : Equiv.Perm (Fin n) // (pinnacleWord π).map (fun v => v.val + 1) = []} ≃
      Equiv.Perm (Fin n) :=
    { toFun := Subtype.val
      invFun := fun π => ⟨π, by simp only [word_eq_nil_of_le_two hn π, List.map_nil]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [pin, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem empty_counts : pin 0 [] = 1 ∧ pin 1 [] = 1 ∧ pin 2 [] = 2 := by
  rw [pin_nil_of_le_two (n := 0) (by decide), pin_nil_of_le_two (n := 1) (by decide),
      pin_nil_of_le_two (n := 2) (by decide)]
  decide

/-- Question 8.6(b) with the sequence starting at size zero as in Section 1. -/
def claim : Prop :=
  ∀ σ : List ℕ, σ.Nodup → (∀ a ∈ σ, 0 < a) →
    ∀ n : ℕ, 1 ≤ n → pin n σ ^ 2 ≥ pin (n - 1) σ * pin (n + 1) σ

/-- The empty word gives counts `1, 1, 2` and violates the inequality at size one. -/
theorem result : ¬ claim := by
  intro h
  have h₁ := h [] List.nodup_nil (by simp) 1 (by decide)
  change pin 0 [] * pin 2 [] ≤ pin 1 [] ^ 2 at h₁
  obtain ⟨h0, h1, h2⟩ := empty_counts
  rw [h0, h1, h2] at h₁
  exact (by decide : ¬ (1 * 2 ≤ (1 : ℕ) ^ 2)) h₁

private abbrev Fibre (n : ℕ) (σ : List ℕ) :=
  {π : Equiv.Perm (Fin n) // (pinnacleWord π).map (fun v => v.val + 1) = σ}

private theorem fibre_value_le {n : ℕ} {σ : List ℕ} (π : Fibre n σ) {a : ℕ}
    (ha : a ∈ σ) : a ≤ n := by
  rw [← π.property] at ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact v.isLt

private theorem pin_zero_of_large {n : ℕ} {σ : List ℕ} {a : ℕ}
    (ha : a ∈ σ) (h : n < a) : pin n σ = 0 := by
  have hempty : IsEmpty (Fibre n σ) := ⟨fun π => (Nat.not_le_of_lt h) (fibre_value_le π ha)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private theorem nonempty_zero_start {σ : List ℕ} (h : σ ≠ []) : pin 0 σ = 0 := by
  have hempty : IsEmpty (Fibre 0 σ) := ⟨fun π => h (π.property.symm.trans (by
    rw [word_eq_nil_of_le_two (by decide : 0 ≤ 2), List.map_nil]))⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private def insertMax {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr π).trans (finSuccEquiv' (Fin.last n)).symm)

private theorem insertMax_at {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    insertMax p π p = Fin.last n := by
  simp [insertMax, finSuccEquiv'_at]

private theorem insertMax_above {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin n))
    (j : Fin n) : insertMax p π (p.succAbove j) = (π j).castSucc := by
  simp [insertMax, finSuccEquiv'_succAbove]

private theorem max_at_endpoint {n : ℕ} {σ : List ℕ} (π : Fibre (n + 1) σ)
    (h : n + 1 ∉ σ) :
    π.val.symm (Fin.last n) = 0 ∨ π.val.symm (Fin.last n) = Fin.last n := by
  classical
  let j := π.val.symm (Fin.last n)
  by_contra hn
  push Not at hn
  have hj : π.val j = Fin.last n := π.val.apply_symm_apply _
  have hlo : 0 < j.val := by
    have hh := hn.1
    change j ≠ 0 at hh
    by_contra hzero
    apply hh
    apply Fin.ext
    change j.val = 0
    omega
  have hhi : j.val < n := by
    have hh := hn.2
    change j ≠ Fin.last n at hh
    by_contra hlast
    apply hh
    apply Fin.ext
    change j.val = n
    omega
  let l : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  let r : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  apply h
  rw [← π.property]
  apply List.mem_map.mpr
  refine ⟨Fin.last n, ?_, by simp⟩
  unfold pinnacleWord
  apply List.mem_map.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, hj⟩
  simp only [decide_eq_true_eq]
  refine ⟨l, r, by dsimp [l]; omega, rfl, ?_, ?_⟩
  all_goals
    rw [hj]
    apply Fin.lt_last_iff_ne_last.mpr
    intro he
    have he' := π.val.injective (he.trans hj.symm)
    have hv := congrArg Fin.val he'
    dsimp [l, r] at hv
    omega

private def IsPeak {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∃ l r : Fin n, l.val + 1 = j.val ∧ j.val + 1 = r.val ∧ π l < π j ∧ π r < π j

private def peakPositions {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun j => decide (IsPeak π j)

private theorem pinnacleWord_eq_map_peakPositions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    pinnacleWord π = (peakPositions π).map π := by
  unfold pinnacleWord peakPositions
  apply congrArg (List.map (fun j : Fin n => π j))
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

private theorem mem_peakPositions {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n} :
    j ∈ peakPositions π ↔ IsPeak π j := by
  classical
  simp only [peakPositions, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem endpoint_offset {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) :
    ∃ offset : ℕ, ∀ j : Fin n, (p.succAbove j).val = j.val + offset := by
  rcases hp with rfl | rfl
  · exact ⟨1, fun j => by rw [Fin.succAbove_zero_apply]; rfl⟩
  · exact ⟨0, fun j => by rw [Fin.succAbove_last_apply]; rfl⟩

private theorem endpoint_not_peak {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (ρ : Equiv.Perm (Fin (n + 1))) :
    ¬ IsPeak ρ p := by
  rintro ⟨l, r, hl, hr, _, _⟩
  rcases hp with rfl | rfl
  · change l.val + 1 = 0 at hl
    omega
  · change n + 1 = r.val at hr
    have hbound := r.isLt
    omega

private theorem endpoint_peak_iff {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    IsPeak (insertMax p π) (p.succAbove j) ↔ IsPeak π j := by
  obtain ⟨offset, hoffset⟩ := endpoint_offset hp
  have lift_neighbor {a : Fin (n + 1)}
      (ha : insertMax p π a < insertMax p π (p.succAbove j)) :
      ∃ i : Fin n, p.succAbove i = a := by
    apply Fin.exists_succAbove_eq
    intro he
    rw [he, insertMax_at] at ha
    exact (not_lt_of_ge (Fin.le_last _)) ha
  constructor
  · rintro ⟨left, right, hprev, hnext, hleft, hright⟩
    obtain ⟨l, hl⟩ := lift_neighbor hleft
    obtain ⟨r, hr⟩ := lift_neighbor hright
    rw [← hl, insertMax_above, insertMax_above] at hleft
    rw [← hr, insertMax_above, insertMax_above] at hright
    simp only [Fin.castSucc_lt_castSucc_iff] at hleft hright
    rw [← hl, hoffset, hoffset] at hprev
    rw [← hr, hoffset, hoffset] at hnext
    exact ⟨l, r, by omega, by omega, hleft, hright⟩
  · rintro ⟨l, r, hprev, hnext, hleft, hright⟩
    refine ⟨p.succAbove l, p.succAbove r, ?_, ?_, ?_, ?_⟩
    · rw [hoffset, hoffset]
      omega
    · rw [hoffset, hoffset]
      omega
    · rw [insertMax_above, insertMax_above]
      simpa only [Fin.castSucc_lt_castSucc_iff] using hleft
    · rw [insertMax_above, insertMax_above]
      simpa only [Fin.castSucc_lt_castSucc_iff] using hright

private theorem peakPositions_sorted {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (peakPositions π).SortedLT := by
  unfold peakPositions
  exact ((List.pairwise_lt_finRange n).filter _).sortedLT

private theorem peakPositions_insertMax_endpoint {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (π : Equiv.Perm (Fin n)) :
    peakPositions (insertMax p π) = (peakPositions π).map p.succAbove := by
  apply (peakPositions_sorted _).eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    obtain ⟨offset, hoffset⟩ := endpoint_offset hp
    apply (peakPositions_sorted π).pairwise.imp
    intro a b hab
    change a.val < b.val at hab
    change (p.succAbove a).val < (p.succAbove b).val
    rw [hoffset, hoffset]
    omega
  · intro a
    constructor
    · intro ha
      have hpeak := mem_peakPositions.mp ha
      have hne : a ≠ p := by
        rintro rfl
        exact endpoint_not_peak hp _ hpeak
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact List.mem_map.mpr
        ⟨j, mem_peakPositions.mpr ((endpoint_peak_iff hp π j).mp hpeak), rfl⟩
    · intro ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact mem_peakPositions.mpr ((endpoint_peak_iff hp π j).mpr (mem_peakPositions.mp hj))

private theorem pinnacleWord_insertMax_endpoint {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (π : Equiv.Perm (Fin n)) :
    pinnacleWord (insertMax p π) = (pinnacleWord π).map Fin.castSucc := by
  rw [pinnacleWord_eq_map_peakPositions, peakPositions_insertMax_endpoint hp,
    pinnacleWord_eq_map_peakPositions]
  simp only [List.map_map, Function.comp_def, insertMax_above]

private theorem image_above_ne_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1)) (hp : π p = Fin.last n) (j : Fin n) :
    π (p.succAbove j) ≠ Fin.last n :=
  fun h => Fin.succAbove_ne p j (π.injective (h.trans hp.symm))

private def removeMax {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1)) (hp : π p = Fin.last n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun j => (π (p.succAbove j)).castPred (image_above_ne_last π p hp j)) (by
    constructor
    · intro i j h
      have habove : p.succAbove i = p.succAbove j := π.injective (by
        simpa only [Fin.castSucc_castPred] using congrArg Fin.castSucc h)
      have hsome := congrArg (finSuccEquiv' p) habove
      simpa only [finSuccEquiv'_succAbove, Option.some.injEq] using hsome
    · intro i
      have hne : π.symm i.castSucc ≠ p := by
        intro h
        have he : i.castSucc = Fin.last n := by
          rw [← hp, ← h, π.apply_symm_apply]
        exact Fin.succAbove_ne (Fin.last n) i ((Fin.succAbove_last_apply i).trans he)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      refine ⟨j, Fin.ext ?_⟩
      change (π (p.succAbove j)).val = i.val
      rw [hj, π.apply_symm_apply]
      rfl)

private theorem insertMax_removeMax {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1)) (hp : π p = Fin.last n) :
    insertMax p (removeMax π p hp) = π := by
  apply Equiv.ext
  intro j
  refine Fin.succAboveCases p (by rw [insertMax_at, hp]) ?_ j
  intro i
  rw [insertMax_above]
  exact Fin.castSucc_castPred _ (image_above_ne_last π p hp i)

private theorem labelledWord_insertMax_endpoint {n : ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (τ : Equiv.Perm (Fin n)) :
    (pinnacleWord (insertMax p τ)).map (fun v => v.val + 1) =
      (pinnacleWord τ).map (fun v => v.val + 1) := by
  rw [pinnacleWord_insertMax_endpoint hp τ, List.map_map]
  rfl

private def insertFibre {n : ℕ} {σ : List ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) (τ : Fibre n σ) : Fibre (n + 1) σ :=
  ⟨insertMax p τ.val, (labelledWord_insertMax_endpoint hp τ.val).trans τ.property⟩

private theorem insertFibre_injective {n : ℕ} {σ : List ℕ} {p : Fin (n + 1)}
    (hp : p = 0 ∨ p = Fin.last n) :
    Function.Injective (insertFibre (σ := σ) hp) := by
  intro τ υ h
  apply Subtype.ext
  apply Equiv.ext
  intro j
  have he := congrArg (fun π : Fibre (n + 1) σ => π.val (p.succAbove j)) h
  change insertMax p τ.val (p.succAbove j) = insertMax p υ.val (p.succAbove j) at he
  rw [insertMax_above, insertMax_above] at he
  exact Fin.ext (congrArg (fun v : Fin (n + 1) => v.val) he)

private theorem insertFibre_exhaustive {n : ℕ} {σ : List ℕ} (hσ : n + 1 ∉ σ)
    (π : Fibre (n + 1) σ) :
    ∃ (p : Fin (n + 1)) (hp : p = 0 ∨ p = Fin.last n) (τ : Fibre n σ),
      insertFibre hp τ = π := by
  let p := π.val.symm (Fin.last n)
  have hp : p = 0 ∨ p = Fin.last n := max_at_endpoint π hσ
  let τ := removeMax π.val p (π.val.apply_symm_apply _)
  have hi : insertMax p τ = π.val :=
    insertMax_removeMax π.val p (π.val.apply_symm_apply _)
  have hw := congrArg (fun ρ => (pinnacleWord ρ).map (fun v => v.val + 1)) hi
  exact ⟨p, hp, ⟨τ, (labelledWord_insertMax_endpoint hp τ).symm.trans
    (hw.trans π.property)⟩, Subtype.ext hi⟩

private def insertAtEnds {n : ℕ} {σ : List ℕ} :
    Fibre n σ ⊕ Fibre n σ → Fibre (n + 1) σ
  | .inl τ => insertFibre (p := 0) (Or.inl rfl) τ
  | .inr τ => insertFibre (p := Fin.last n) (Or.inr rfl) τ

private theorem insertAtEnds_injective {n : ℕ} {σ : List ℕ} (hn : 0 < n) :
    Function.Injective (insertAtEnds (n := n) (σ := σ)) := by
  have disjoint (τ υ : Fibre n σ) :
      insertAtEnds (Sum.inl τ) ≠ insertAtEnds (Sum.inr υ) := by
    intro h
    have he : insertMax 0 τ.val = insertMax (Fin.last n) υ.val := congrArg Subtype.val h
    have hlast : insertMax 0 τ.val (Fin.last n) = Fin.last n := by
      rw [he, insertMax_at]
    have hzero : insertMax 0 τ.val 0 = Fin.last n := insertMax_at _ _
    have hp := (insertMax 0 τ.val).injective (hzero.trans hlast.symm)
    have hv := congrArg Fin.val hp
    change 0 = n at hv
    omega
  intro x y h
  rcases x with τ | τ <;> rcases y with υ | υ
  · exact congrArg Sum.inl (insertFibre_injective (Or.inl rfl) h)
  · exact (disjoint τ υ h).elim
  · exact (disjoint υ τ h.symm).elim
  · exact congrArg Sum.inr (insertFibre_injective (Or.inr rfl) h)

private theorem insertAtEnds_surjective {n : ℕ} {σ : List ℕ} (hσ : n + 1 ∉ σ) :
    Function.Surjective (insertAtEnds (n := n) (σ := σ)) := by
  intro π
  obtain ⟨p, hp, τ, he⟩ := insertFibre_exhaustive hσ π
  rcases hp with h | h
  · subst p
    exact ⟨Sum.inl τ, he⟩
  · subst p
    exact ⟨Sum.inr τ, he⟩

/-- If the new largest value is absent from the word, inserting it at either
end doubles the fibre size. The previous permutation has positive size so
that the two endpoints are distinct. -/
theorem pin_succ_eq_two_mul (σ : List ℕ) :
    ∀ n : ℕ, 0 < n → n + 1 ∉ σ → pin (n + 1) σ = 2 * pin n σ := by
  intro n hn hσ
  let e : Fibre n σ ⊕ Fibre n σ ≃ Fibre (n + 1) σ :=
    Equiv.ofBijective insertAtEnds ⟨insertAtEnds_injective hn, insertAtEnds_surjective hσ⟩
  change Nat.card (Fibre (n + 1) σ) = 2 * Nat.card (Fibre n σ)
  rw [← Nat.card_congr e, Nat.card_sum, two_mul]

/-- For every fixed word, the counts on sizes starting at one are log-concave. -/
theorem positive_logConcave (σ : List ℕ) (n : ℕ) (hn : 2 ≤ n) :
    pin n σ ^ 2 ≥ pin (n - 1) σ * pin (n + 1) σ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change pin k σ * pin (k + 2) σ ≤ pin (k + 1) σ ^ 2
  by_cases h₁ : k + 1 ∈ σ
  · rw [pin_zero_of_large h₁ (by omega : k < k + 1), zero_mul]
    exact Nat.zero_le _
  by_cases h₂ : k + 2 ∈ σ
  · rw [pin_zero_of_large h₂ (by omega : k < k + 2), zero_mul]
    exact Nat.zero_le _
  rw [pin_succ_eq_two_mul σ (k + 1) (by omega) h₂,
    pin_succ_eq_two_mul σ k (by omega) h₁]
  ring_nf
  exact le_rfl

/-- A nonempty word has log-concave counts on sizes starting at zero. -/
theorem nonempty_logConcave (σ : List ℕ) (hσ : σ ≠ []) (n : ℕ) (hn : 1 ≤ n) :
    pin n σ ^ 2 ≥ pin (n - 1) σ * pin (n + 1) σ := by
  by_cases h : 2 ≤ n
  · exact positive_logConcave σ n h
  have hn₁ : n = 1 := by omega
  subst n
  change pin 0 σ * pin 2 σ ≤ pin 1 σ ^ 2
  rw [nonempty_zero_start hσ, zero_mul]
  exact Nat.zero_le _

end D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
