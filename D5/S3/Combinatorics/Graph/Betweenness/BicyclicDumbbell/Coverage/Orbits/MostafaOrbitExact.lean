/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitExact
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove decoding and isomorphism soundness of orbit keys. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits

open SimpleGraph Finset MostafaSubdivision MostafaPerfectReversal
open scoped BigOperators

namespace MostafaLeaf

/-- Every code in the original cover, independently of its score guard,
fits in the fixed-radix slot representation. -/
theorem cover_slot_bounds {k : ℕ} {c : Code k (k+1)} (hc : c ∈ cover k) :
    k ≤ 6 ∧ ∀ i, c.extra i < 16 := by
  have hm := (mem_cover.mp hc).2.1
  unfold residualBudgets at hm
  obtain ⟨total,ht,he⟩ := List.mem_flatMap.mp hm
  have hsum := mem_budgets.mp he
  have ht' : k ≤ 6 ∧ total ≤ 11 := by
    split at ht <;> simp_all <;> omega
  refine ⟨ht'.1, fun i => ?_⟩
  have hi : c.extra i ≤ ∑ j, c.extra j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (c.extra j)) (Finset.mem_univ i)
  omega

theorem residual_slot_bounds {k : ℕ} {c : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) : k ≤ 6 ∧ ∀ i, c.extra i < 16 := by
  rw [residualCoreCover_eq_filter] at hc
  exact cover_slot_bounds (List.mem_filter.mp hc).1

/-- The minimum is taken over the entire degree-preserving group. -/
theorem orbitKey_minimal {k m : ℕ} (c : Code k m)
    (q : Equiv.Perm (Fin k)) (hq : ∀ i, fixedDegree (q i) = fixedDegree i) :
    orbitKey c ≤ movedCode c q := by
  let xs := (degreePerms k).map (movedCode c)
  have hm : movedCode c q ∈ xs := List.mem_map.mpr ⟨q,(mem_degreePerms q).mpr hq,rfl⟩
  cases h : xs.min? with
  | none =>
    rw [List.min?_eq_none_iff.mp h] at hm
    simp at hm
  | some a =>
    change xs.min?.getD _ ≤ _
    rw [h, Option.getD_some]
    exact (List.min?_eq_some_iff.mp h).2 _ hm

/-- The packed representative of every survivor decodes to a recode.
The witness is valid even for survivors which fail the candidate guard. -/
theorem survivor_orbit_recode {k : ℕ} {c : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) :
    ∃ q : Equiv.Perm (Fin k), ∃ p : Equiv.Perm (Fin (k+1)), ∃ flip : Fin (k+1) → Bool,
      (∀ i, fixedDegree (q i) = fixedDegree i) ∧
      decodeKey k (orbitKey c) = some (recode c q.symm p flip) := by
  obtain ⟨hk,hx⟩ := residual_slot_bounds hc
  obtain ⟨q,p,flip,hq,h⟩ := orbitKey_recode c
  refine ⟨q,p,flip,hq,?_⟩
  rw [h]
  exact decodeKey_serial _ (by omega) (fun i => hx (p i))

theorem survivor_has_orbitCover {k : ℕ} {c : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) :
    ∃ r ∈ orbitCover k, Nonempty (r.graph ≃g c.graph) := by
  obtain ⟨q,p,flip,_,h⟩ := survivor_orbit_recode hc
  refine ⟨recode c q.symm p flip, List.mem_filterMap.mpr
    ⟨orbitKey c,List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩),h⟩,
    ⟨recodeIso c _ _ _⟩⟩

/-- Every representative is the decoded orbit minimum of an original survivor. -/
theorem mem_orbitCover_iff {k : ℕ} {r : Code k (k+1)} :
    r ∈ orbitCover k ↔ ∃ c ∈ residualCoreCover k,
      decodeKey k (orbitKey c) = some r := by
  simp only [orbitCover, orbitKeys, List.mem_filterMap, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,hr⟩
    exact ⟨c,hc,hr⟩
  · rintro ⟨c,hc,hr⟩
    exact ⟨_,⟨c,hc,rfl⟩,hr⟩

theorem orbitCover_serial {k : ℕ} {c : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) :
    ∃ r ∈ orbitCover k, serialCode r = orbitKey c := by
  obtain ⟨q,p,flip,hq,h⟩ := orbitKey_recode c
  obtain ⟨hk,hx⟩ := residual_slot_bounds hc
  let r := recode c q.symm p flip
  refine ⟨r,mem_orbitCover_iff.mpr ⟨c,hc,?_⟩, h.symm⟩
  rw [h]
  exact decodeKey_serial r (by omega) (fun i => hx (p i))

theorem orbitCover_length (k : ℕ) : (orbitCover k).length = (orbitKeys k).length := by
  have h : ∀ xs ∈ orbitKeys k, (decodeKey k xs).isSome = true := by
    intro xs hx
    rw [orbitKeys, List.mem_eraseDups, List.mem_map] at hx
    obtain ⟨c,hc,rfl⟩ := hx
    obtain ⟨q,p,flip,_,h⟩ := survivor_orbit_recode hc
    simp [h]
  unfold orbitCover
  generalize orbitKeys k = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    cases hd : decodeKey k x with
    | none => simp [hd] at hx
    | some r => simp [hd, ht]

end MostafaLeaf
