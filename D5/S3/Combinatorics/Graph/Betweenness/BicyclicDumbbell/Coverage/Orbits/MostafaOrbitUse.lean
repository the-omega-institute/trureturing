/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport residual candidate scores along orbit isomorphisms. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitRemaining
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.ExplicitOrbit3
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.ExplicitOrbit5

open SimpleGraph MostafaSubdivision MostafaPerfectReversal

namespace MostafaLeaf

/-- Two bounded survivors have the same key exactly when they admit a
common degree-preserving recoding. -/
theorem orbitKey_eq_iff_common_recode {k : ℕ} {c d : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) (hd : d ∈ residualCoreCover k) :
    orbitKey c = orbitKey d ↔
    ∃ q q' : Equiv.Perm (Fin k), ∃ p p' : Equiv.Perm (Fin (k+1)),
      ∃ flip flip' : Fin (k+1) → Bool,
        (∀ i, fixedDegree (q i) = fixedDegree i) ∧
        (∀ i, fixedDegree (q' i) = fixedDegree i) ∧
        recode c q.symm p flip = recode d q'.symm p' flip' := by
  constructor
  · intro h
    obtain ⟨q,p,flip,hq,he⟩ := survivor_orbit_recode hc
    obtain ⟨q',p',flip',hq',he'⟩ := survivor_orbit_recode hd
    rw [h,he'] at he
    exact ⟨q,q',p,p',flip,flip',hq,hq',(Option.some.inj he).symm⟩
  · rintro ⟨q,q',p,p',flip,flip',hq,hq',h⟩
    rw [← orbitKey_invariant c q hq p flip, h,
      orbitKey_invariant d q' hq' p' flip']

/-- Arbitrary labels reduce either to a proven structural exclusion or
to an actual candidate from the orbit-representative family. -/
theorem arbitrary_candidate_orbit_or_strict {k : ℕ} {c : Code k (k+1)}
    (hc : Candidate c) :
    (4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c) ∨
      ∃ r ∈ orbitCover k, Candidate r ∧ Nonempty (r.graph ≃g c.graph) := by
  obtain ⟨c',hm,hc',⟨e⟩⟩ := candidate_has_cover hc
  by_cases hs : skipCode c' = true
  · exact Or.inl (strict_of_iso hc' e
      (fastCheckCode_sound (fastCheckCode_of_skipCode c' hs) hc'))
  · have hm' : c' ∈ residualCoreCover k := by
      rw [residualCoreCover_eq_filter]
      exact List.mem_filter.mpr ⟨hm, by simp [hs]⟩
    obtain ⟨r,hr,hrc,⟨e'⟩⟩ := candidate_has_orbitCover hc' hm'
    exact Or.inr ⟨r,hr,hrc,⟨e'.trans e⟩⟩

/-- Scoring implementations can supply the mathematical comparison
directly on the orbit family, independently of the Boolean checker. -/
theorem strict_candidates_of_orbit_scores
    (hscore : ∀ k (r : Code k (k+1)), r ∈ orbitCover k → Candidate r →
      4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r)
    (k : ℕ) (c : Code k (k+1)) (hc : Candidate c) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  rcases arbitrary_candidate_orbit_or_strict hc with h | ⟨r,hr,hrc,⟨e⟩⟩
  · exact h
  · exact strict_of_iso hrc e (hscore k r hr hrc)

theorem orbitCover3_explicit :
    orbitCover 3 = explicitOrbitKeys3.filterMap (decodeKey 3) := by
  rw [orbitCover, explicitOrbitKeys3_eq]

theorem orbitCover5_explicit :
    orbitCover 5 = explicitOrbitKeys5.filterMap (decodeKey 5) := by
  rw [orbitCover, explicitOrbitKeys5_eq]

end MostafaLeaf
