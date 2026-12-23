/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/ForcedBits
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Forced bits for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedSearch

namespace CompatibleTriangulations

namespace PackedSignSearch

def fillWith (required : Nat → Bool) (conditions : List (List Constraint))
    (index mask : Nat) : List Nat :=
  match conditions with
  | [] => [mask]
  | ready :: rest =>
    let next bit := extendBit mask index bit
    let branch bit :=
      if ready.all (validAt (next bit)) then fillWith required rest (index+1) (next bit) else []
    if required index then branch true else branch false ++ branch true

theorem fillWith_complete (required : Nat → Bool) (checks : List (List Constraint))
    (all : List Constraint) (readout : Nat → Bool)
    (hForced : ∀ i, required i = true → readout i = true)
    (hRead : ∀ (q : Constraint), q ∈ all → oneSignChange
      (readout q.1) (readout q.2.1) (readout q.2.2.1) (readout q.2.2.2) = true) :
    ∀ (index mask : Nat),
      (∀ j (hj : j < checks.length), ∀ q ∈ checks[j]'hj, q ∈ all ∧ completeAt (index+j) q = true) →
      (∀ i < index, mask.testBit i = readout i) →
      (∀ i ≥ index, mask.testBit i = false) →
      ∃ output ∈ fillWith required checks index mask, ∀ i < index + checks.length,
        output.testBit i = readout i := by
  induction checks with
  | nil =>
      intro index mask _ hPast _
      exact ⟨mask, by simp [fillWith], by simpa using hPast⟩
  | cons ready remaining ih =>
      intro index mask hSchedule hPast hFuture
      have next : (∀ i < index+1, (extendBit mask index (readout index)).testBit i = readout i) ∧
          (∀ i ≥ index+1, (extendBit mask index (readout index)).testBit i = false) := by
        refine ⟨?_,?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · rw [extendBit_other hlt.ne.symm]
            exact hPast i hlt
          · rw [heq]
            exact extendBit_at (hFuture index le_rfl) (readout index)
        · intro i hi
          rw [extendBit_other (by omega : index ≠ i)]
          exact hFuture i (by omega)
      let nextMask := extendBit mask index (readout index)
      have hReady : ready.all (validAt nextMask) = true := by
        apply List.all_eq_true.mpr
        intro q hq
        have h := hSchedule 0 (by simp) q hq
        have hmax : max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2)) = index :=
          beq_iff_eq.mp (by simpa only [completeAt,Nat.add_zero] using h.2)
        have h₁ : q.1 ≤ index := (le_max_left _ _).trans_eq hmax
        have h₂ : q.2.1 ≤ index := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hmax
        have h₃ : q.2.2.1 ≤ index := ((le_max_left _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans_eq hmax
        have h₄ : q.2.2.2 ≤ index := ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans_eq hmax
        unfold validAt
        rw [next.1 _ (Nat.lt_succ_of_le h₁), next.1 _ (Nat.lt_succ_of_le h₂),
          next.1 _ (Nat.lt_succ_of_le h₃), next.1 _ (Nat.lt_succ_of_le h₄)]
        exact hRead q h.1
      have tailSchedule (j : Nat) (hj : j < remaining.length) (q : Constraint)
          (hq : q ∈ remaining[j]'hj) : q ∈ all ∧ completeAt (index+1+j) q = true := by
        have ht := hSchedule (j+1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj) q hq
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using ht
      obtain ⟨result, hresult, hbits⟩ := ih (index+1) nextMask tailSchedule next.1 next.2
      refine ⟨result, ?_, ?_⟩
      · rw [fillWith]
        by_cases hf : required index = true
        · have hr : ready.all (validAt (extendBit mask index true)) = true := by
            simpa only [nextMask,hForced index hf] using hReady
          simpa only [nextMask,hForced index hf,hf,hr,ite_true] using hresult
        · rw [ite_eq_right hf,List.mem_append]
          cases he : readout index
          · have hr : ready.all (validAt (extendBit mask index false)) = true := by
              simpa only [nextMask,he] using hReady
            exact Or.inl (by simpa only [nextMask,he,hr,ite_true] using hresult)
          · have hr : ready.all (validAt (extendBit mask index true)) = true := by
              simpa only [nextMask,he] using hReady
            exact Or.inr (by simpa only [nextMask,he,hr,ite_true] using hresult)
      · intro i hi
        exact hbits i (by simp only [List.length_cons] at hi; omega)

end PackedSignSearch

end CompatibleTriangulations
