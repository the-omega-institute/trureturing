/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitInvariant
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove invariance of the score check under orbit representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitExact

open MostafaSubdivision

namespace MostafaLeaf

theorem movedCode_relabel {k m : ℕ} (c : Code k m)
    (q r : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
    movedCode (recode c q.symm p flip) r = movedCode c (q.trans r) := by
  have hslot (i : Fin m) :
      movedSlot (recode c q.symm p flip) r i = movedSlot c (q.trans r) (p i) := by
    cases h : flip i <;> simp [movedSlot, recode, h, min_comm, max_comm]
  have he : List.ofFn (movedSlot (recode c q.symm p flip) r) =
      List.ofFn (movedSlot c (q.trans r) ∘ p) := by
    congr 1
    funext i
    exact hslot i
  rw [movedCode, movedCode, he]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · exact (List.perm_insertionSort _ _).trans
      ((p.ofFn_comp_perm _).trans (List.perm_insertionSort _ _).symm)

theorem orbitKey_attained {k m : ℕ} (c : Code k m) :
    ∃ q : Equiv.Perm (Fin k), (∀ i, fixedDegree (q i) = fixedDegree i) ∧
      orbitKey c = movedCode c q := by
  let xs := (degreePerms k).map (movedCode c)
  have hn : xs ≠ [] := by
    intro h
    have hm : movedCode c (Equiv.refl _) ∈ xs :=
      List.mem_map.mpr ⟨_, (mem_degreePerms _).mpr (fun _ => rfl), rfl⟩
    simp [h] at hm
  cases ha : xs.min? with
  | none => exact (hn (List.min?_eq_none_iff.mp ha)).elim
  | some a =>
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.min?_mem ha)
    refine ⟨q,(mem_degreePerms q).mp hq,?_⟩
    change xs.min?.getD _ = _
    rw [ha,Option.getD_some,he]

theorem orbitKey_invariant {k m : ℕ} (c : Code k m)
    (q : Equiv.Perm (Fin k)) (hq : ∀ i, fixedDegree (q i) = fixedDegree i)
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
    orbitKey (recode c q.symm p flip) = orbitKey c := by
  let d := recode c q.symm p flip
  obtain ⟨r,hr,he⟩ := orbitKey_attained d
  obtain ⟨s,hs,hf⟩ := orbitKey_attained c
  apply le_antisymm
  · rw [hf]
    have hqs (i : Fin k) : fixedDegree ((q.symm.trans s) i) = fixedDegree i := by
      change fixedDegree (s (q.symm i)) = fixedDegree i
      rw [hs,← hq (q.symm i),q.apply_symm_apply]
    have hle := orbitKey_minimal d (q.symm.trans s) hqs
    rw [show movedCode d (q.symm.trans s) = movedCode c s by
      change movedCode (recode c q.symm p flip) (q.symm.trans s) = _
      rw [movedCode_relabel]
      congr 1
      ext i
      simp] at hle
    exact hle
  · change orbitKey c ≤ orbitKey d
    rw [he]
    change orbitKey c ≤ movedCode (recode c q.symm p flip) r
    rw [movedCode_relabel]
    exact orbitKey_minimal c (q.trans r) (fun i => (hr (q i)).trans (hq i))

/-- Equality of packed orbit keys is exactly membership in the same
degree-preserving subdivision orbit on the bounded codes. -/
theorem orbitKey_eq_implies_iso {k : ℕ} {c d : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) (hd : d ∈ residualCoreCover k)
    (h : orbitKey c = orbitKey d) : Nonempty (c.graph ≃g d.graph) := by
  obtain ⟨q,p,flip,_,he⟩ := survivor_orbit_recode hc
  obtain ⟨q',p',flip',_,he'⟩ := survivor_orbit_recode hd
  rw [h,he'] at he
  have hr : recode d q'.symm p' flip' = recode c q.symm p flip :=
    Option.some.inj he
  let e := recodeIso c q.symm p flip
  let e' := recodeIso d q'.symm p' flip'
  exact ⟨e.symm.trans (hr ▸ e')⟩

end MostafaLeaf
