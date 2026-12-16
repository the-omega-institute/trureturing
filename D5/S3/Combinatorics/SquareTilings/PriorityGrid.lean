/- GID: D5/S3/Combinatorics/SquareTilings/PriorityGrid
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop priority grid for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.FirstExposure

/-! Develop priority grid for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {V : Type*} [Fintype V] [DecidableEq V]

def priorityConstraints {m : ℕ} (k : Fin m) (v : V) (strict weak : Finset V)
    (u : V) : Finset (Fin m) :=
  if u = v then {k}
  else if u ∈ strict then Finset.Iio k
  else if u ∈ weak then Finset.Iic k
  else Finset.univ

theorem mem_priorityConstraints_iff {m : ℕ} (k : Fin m) (v : V)
    (strict weak : Finset V) (hvStrict : v ∉ strict) (hvWeak : v ∉ weak)
    (hDisj : Disjoint strict weak) (label : V → Fin m) :
    label ∈ Fintype.piFinset (priorityConstraints k v strict weak) ↔
      label v = k ∧ (∀ u ∈ strict, label u < k) ∧ ∀ u ∈ weak, label u ≤ k := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa [priorityConstraints] using h v, ?_, ?_⟩
    · intro u hu
      have hne : u ≠ v := fun hEq => hvStrict (hEq ▸ hu)
      simpa [priorityConstraints, hne, hu] using h u
    · intro u hu
      have hne : u ≠ v := fun hEq => hvWeak (hEq ▸ hu)
      have hNot : u ∉ strict := fun hs => Finset.disjoint_left.mp hDisj hs hu
      simpa [priorityConstraints, hne, hNot, hu] using h u
  · rintro ⟨hv, hs, hw⟩ u
    by_cases hEq : u = v
    · subst u
      simp [priorityConstraints, hv]
    by_cases hu : u ∈ strict
    · simpa [priorityConstraints, hEq, hu] using hs u hu
    by_cases hu' : u ∈ weak
    · simpa [priorityConstraints, hEq, hu, hu'] using hw u hu'
    · simp [priorityConstraints, hEq, hu, hu']

theorem priorityConstraints_probability {m : ℕ} (k : Fin m) (v : V)
    (strict weak : Finset V) (hvStrict : v ∉ strict) (hvWeak : v ∉ weak)
    (hDisj : Disjoint strict weak) :
    ((Fintype.piFinset (priorityConstraints k v strict weak)).card : ℝ) /
        (Fintype.card (V → Fin m) : ℝ) =
      (1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ strict.card *
        (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ weak.card := by
  classical
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  rw [Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow,
    show (m : ℝ) ^ Fintype.card V = ∏ _ : V, (m : ℝ) by simp, ← Finset.prod_div_distrib]
  have hEntry (u : V) : ((priorityConstraints k v strict weak u).card : ℝ) / m =
      (if u ∈ ({v} : Finset V) then (1 : ℝ) / m else 1) *
        (if u ∈ strict then (k : ℕ) / (m : ℝ) else 1) *
          (if u ∈ weak then ((k : ℕ) + 1 : ℝ) / (m : ℝ) else 1) := by
    by_cases hEq : u = v
    · subst u
      simp [priorityConstraints, hvStrict, hvWeak]
    by_cases hs : u ∈ strict
    · have hw : u ∉ weak := fun hw => Finset.disjoint_left.mp hDisj hs hw
      simp [priorityConstraints, hEq, hs, hw, Fin.card_Iio]
    by_cases hw : u ∈ weak
    · simp [priorityConstraints, hEq, hs, hw, Fin.card_Iic]
    · simp [priorityConstraints, hEq, hs, hw, hm]
  simp only [hEntry, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.card_singleton, pow_one]

variable {M E : Type*}

def outsideMatchingVertices (vertices : E → Finset V) (edge : V → E) (v : V) (e : E) :
    Finset V :=
  ((vertices e).erase v).biUnion fun u => vertices (edge u)

omit [Fintype V] [DecidableEq V] in
theorem disjoint_matchingVertices (vertices : E → Finset V) (edge : V → E)
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v)
    {v u : V} (hne : edge v ≠ edge u) :
    Disjoint (vertices (edge v)) (vertices (edge u)) := by
  refine Finset.disjoint_left.mpr fun w hFirst hSecond => hne ?_
  exact (hSame v w hFirst).symm.trans (hSame u w hSecond)

omit [Fintype V] in
theorem outsideMatchingVertices_card (vertices : E → Finset V) (edge : V → E)
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v)
    (r : ℕ) (hSize : ∀ u, (vertices (edge u)).card = r)
    (v : V) (e : E)
    (hDistinct : Set.InjOn edge (↑((vertices e).erase v) : Set V)) :
    (outsideMatchingVertices vertices edge v e).card = ((vertices e).erase v).card * r := by
  unfold outsideMatchingVertices
  rw [Finset.card_biUnion]
  · exact Finset.sum_const_nat (fun u _ => hSize u)
  intro u hu w hw hne
  exact disjoint_matchingVertices vertices edge hSame (fun hEq => hne (hDistinct hu hw hEq))

omit [Fintype V] in
theorem disjoint_outsideMatchingVertices (vertices : E → Finset V) (edge : V → E)
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v)
    (v : V) (e : E) (hOutside : ∀ u ∈ (vertices e).erase v, edge v ≠ edge u) :
    Disjoint (vertices (edge v)) (outsideMatchingVertices vertices edge v e) := by
  refine Finset.disjoint_left.mpr ?_
  intro w hw hOuter
  obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hOuter
  exact Finset.disjoint_left.mp (disjoint_matchingVertices vertices edge hSame (hOutside u hu))
    hw hwu

omit [Fintype V] in
theorem labels_le_of_exposureCandidate [Fintype E] {m : ℕ} (label : V → Fin m)
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (seen : List V) (v : V) (hSeen : ∀ u, label v < label u → u ∈ seen)
    {e : E} (he : e ∈ exposureCandidates vertices edgeOf original seen v) :
    ∀ w ∈ outsideMatchingVertices vertices (edgeOf original) v e, label w ≤ label v := by
  classical
  rw [exposureCandidates, Finset.mem_filter] at he
  have hAvailable := he.2.2
  intro w hw
  obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp hw
  by_contra! hLater
  have hFree := hAvailable w (hSeen w hLater)
  rw [hSame u w hw] at hFree
  exact Finset.disjoint_left.mp hFree (Finset.mem_of_mem_erase hu) (hMem u)

omit [Fintype V] in
theorem uncovered_of_strict_priority {m : ℕ} (label : V → Fin m)
    (vertices : E → Finset V) (edge : V → E)
    (hMem : ∀ v, v ∈ vertices (edge v))
    (hSame : ∀ v u, u ∈ vertices (edge v) → edge u = edge v)
    (seen : List V) (v : V) (hv : v ∉ seen)
    (hSeen : ∀ u ∈ seen, label v ≤ label u)
    (hStrict : ∀ u ∈ (vertices (edge v)).erase v, label u < label v) :
    ¬ ∃ u ∈ seen, v ∈ vertices (edge u) := by
  rintro ⟨u, hu, hCov⟩
  have hEq := hSame u v hCov
  have hu' : u ∈ vertices (edge v) := hEq.symm ▸ hMem u
  have hne : u ≠ v := fun hEq => hv (hEq ▸ hu)
  exact (not_lt_of_ge (hSeen u hu)) (hStrict u (Finset.mem_erase.mpr ⟨hne, hu'⟩))

theorem exposureCandidate_priority_probability_le [Fintype E] [DecidableEq E] {m : ℕ}
    (vertices : E → Finset V) (edgeOf : M → V → E) (original : M)
    (hMem : ∀ v, v ∈ vertices (edgeOf original v))
    (hSame : ∀ v u, u ∈ vertices (edgeOf original v) → edgeOf original u = edgeOf original v)
    (k : Fin m) (v : V) (e : E) (r : ℕ) (hv : v ∈ vertices e)
    (hSize : ∀ u, (vertices (edgeOf original u)).card = r)
    (hDistinct : Set.InjOn (edgeOf original) (↑((vertices e).erase v) : Set V))
    (hOutside : ∀ u ∈ (vertices e).erase v, edgeOf original v ≠ edgeOf original u)
    (seen : (V → Fin m) → List V)
    (hSeen : ∀ (label : V → Fin m) u, label v < label u → u ∈ seen label) :
    let strict := (vertices (edgeOf original v)).erase v
    let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
    ((labels.filter (fun l => e ∈ exposureCandidates vertices edgeOf original (seen l) v)).card : ℝ) /
        (Fintype.card (V → Fin m) : ℝ) ≤
      (1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ (r - 1) *
        (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ (((vertices e).card - 1) * r) := by
  classical
  let strict := (vertices (edgeOf original v)).erase v
  let weak := outsideMatchingVertices vertices (edgeOf original) v e
  let labels := Fintype.piFinset (priorityConstraints k v strict ∅)
  change ((labels.filter (fun l =>
    e ∈ exposureCandidates vertices edgeOf original (seen l) v)).card : ℝ) / _ ≤ _
  have hDisj := disjoint_outsideMatchingVertices vertices (edgeOf original) hSame v e hOutside
  have hvStrict : v ∉ strict := Finset.notMem_erase v _
  have hvWeak : v ∉ weak := fun hw => Finset.disjoint_left.mp hDisj (hMem v) hw
  have hStrictWeak : Disjoint strict weak := hDisj.mono_left (Finset.erase_subset _ _)
  have hSub : labels.filter (fun l => e ∈ exposureCandidates vertices edgeOf original (seen l) v) ⊆
      Fintype.piFinset (priorityConstraints k v strict weak) := by
    intro label hLabel
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp hLabel
    obtain ⟨hAt, hs, _⟩ := (mem_priorityConstraints_iff k v strict ∅ hvStrict
      (by simp) (by simp) label).mp hl
    refine (mem_priorityConstraints_iff k v strict weak hvStrict hvWeak hStrictWeak label).mpr
      ⟨hAt, hs, fun w hw => ?_⟩
    rw [← hAt]
    exact labels_le_of_exposureCandidate label vertices edgeOf original hMem hSame
      (seen label) v (hSeen label) he w hw
  calc
    _ ≤ ((Fintype.piFinset (priorityConstraints k v strict weak)).card : ℝ) /
          (Fintype.card (V → Fin m) : ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub)
          (Nat.cast_nonneg _)
    _ = _ := by
      rw [priorityConstraints_probability k v strict weak hvStrict hvWeak hStrictWeak]
      have hsCard : strict.card = r - 1 := by
        dsimp [strict]
        rw [Finset.card_erase_of_mem (hMem v), hSize]
      have hwCard : weak.card = ((vertices e).card - 1) * r := by
        dsimp [weak]
        rw [outsideMatchingVertices_card vertices (edgeOf original) hSame r hSize v e hDistinct,
          Finset.card_erase_of_mem hv]
      rw [hsCard, hwCard]

end GKWSquareStage

end GKW
