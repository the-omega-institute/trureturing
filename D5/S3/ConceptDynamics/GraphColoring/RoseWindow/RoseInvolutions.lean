/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseInvolutions
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseEndpoint.normalized_fibre_involutions; instance=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseInvolutions.witnessData
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseLifts

namespace Rozman

def representative {n : ℕ} (a s k b : ZMod n) (hs : s * s = 1) (ha : s*a = a) :
    Fin 4 → Aut (rose a s) :=
  ![rotation k, rotation 1 * reflection a s, exchange a s hs ha,
    rotation (b-a) * exchange a s hs ha * reflection a s]

def qRepresentative : Fin 4 → Aut Q := representative 16 19 12 2 (by decide) (by decide)

private def decode (v : Fin 48) : QV :=
  (decide (24 ≤ v.val), (v.val % 24 : ℕ))

private theorem decode_surjective : Function.Surjective decode := by decide +kernel

private def entry (i : Fin 384) : Aut Q :=
  quotientEntry (decode ⟨i.val / 8, by have := i.isLt; omega⟩) ⟨i.val % 8, by omega⟩

private theorem entry_surjective : Function.Surjective entry := by
  intro g
  obtain ⟨v, j, rfl⟩ := quotient_exhaustion g
  obtain ⟨k, rfl⟩ := decode_surjective v
  refine ⟨⟨k.val * 8 + j.val, by have := k.isLt; have := j.isLt; omega⟩, ?_⟩
  have hk : ((⟨(k.val * 8 + j.val) / 8, by have := k.isLt; have := j.isLt; omega⟩ : Fin 48)) = k := by
    apply Fin.ext
    have := j.isLt
    dsimp
    omega
  have hj : ((⟨(k.val * 8 + j.val) % 8, by omega⟩ : Fin 8)) = j := by
    apply Fin.ext
    have := j.isLt
    dsimp
    omega
  simp only [entry, hk, hj]

/-- The checked table of conjugating entries and their representative indices. -/
def witnessData : List (Fin 384 × Fin 384 × Fin 4) :=
  [(9, 0, 1), (12, 3, 2), (25, 17, 1), (27, 44, 1), (41, 25, 1),
   (57, 29, 1), (73, 41, 1), (75, 20, 1), (89, 49, 1), (95, 26, 2),
   (96, 0, 0), (105, 48, 1), (108, 27, 2), (121, 40, 1), (123, 21, 1),
   (137, 31, 1), (153, 24, 1), (169, 16, 1), (171, 45, 1), (185, 1, 1),
   (191, 2, 2), (192, 0, 2), (198, 3, 1), (213, 26, 1), (224, 8, 2),
   (225, 5, 3), (246, 27, 1), (256, 1, 2), (261, 2, 1), (273, 0, 3),
   (274, 12, 2), (288, 24, 2), (294, 51, 1), (309, 30, 1), (320, 10, 2),
   (321, 4, 3), (342, 28, 1), (352, 25, 2), (357, 50, 1), (369, 1, 3),
   (370, 14, 2)]

private def squareFree (g : Aut Q) : Prop := ∀ v, g.val (g.val v) = v ∧ g.val v ≠ v

private instance (g : Aut Q) : Decidable (squareFree g) :=
  inferInstanceAs (Decidable (∀ v : QV, g.val (g.val v) = v ∧ g.val v ≠ v))

private def verifiedWitness {n k : ℕ} (entries : Fin n → Aut Q) (reps : Fin k → Aut Q)
    (i : Fin n) (w : Fin n × Fin n × Fin k) : Prop :=
  w.1 = i ∧ ∀ v, (entries w.2.1).val ((entries i).val v) =
    (reps w.2.2).val ((entries w.2.1).val v)

private instance {n k : ℕ} (entries : Fin n → Aut Q) (reps : Fin k → Aut Q)
    (i : Fin n) (w : Fin n × Fin n × Fin k) : Decidable (verifiedWitness entries reps i w) :=
  inferInstanceAs (Decidable (w.1 = i ∧ ∀ v : QV, (entries w.2.1).val ((entries i).val v) =
    (reps w.2.2).val ((entries w.2.1).val v)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem involutionCertificate :
    ∀ i, squareFree (entry i) →
      (witnessData.any fun w => decide (verifiedWitness entry qRepresentative i w)) = true := by
  decide +kernel

private theorem involution_checker_sound {n k : ℕ} {entries : Fin n → Aut Q}
    {reps : Fin k → Aut Q} {witnesses : List (Fin n × Fin n × Fin k)}
    (covers : Function.Surjective entries)
    (checked : ∀ i, squareFree (entries i) →
      (witnesses.any fun w => decide (verifiedWitness entries reps i w)) = true)
    (g : Aut Q) (hs : g ^ 2 = 1) (hf : ∀ v, g.val v ≠ v) :
    ∃ (c : Fin k) (k : Aut Q), k * g * k⁻¹ = reps c := by
  obtain ⟨i, rfl⟩ := covers g
  have hg : squareFree (entries i) := fun v =>
    ⟨congrArg (fun h : Aut Q => h.val v) (by simpa only [pow_two] using hs), hf v⟩
  obtain ⟨w, -, hw⟩ := List.any_eq_true.mp (checked i hg)
  have h : verifiedWitness entries reps i w := of_decide_eq_true hw
  have he : entries w.2.1 * entries i = reps w.2.2 * entries w.2.1 := by
    apply Subtype.ext
    apply Equiv.ext
    exact h.2
  refine ⟨w.2.2, entries w.2.1, ?_⟩
  rw [he, mul_assoc, mul_inv_cancel, mul_one]

theorem quotient_involution_exhaustion (g : Aut Q) (hs : g ^ 2 = 1)
    (hf : ∀ v, g.val v ≠ v) :
    ∃ (c : Fin 4) (k : Aut Q), k * g * k⁻¹ = qRepresentative c :=
  involution_checker_sound entry_surjective involutionCertificate g hs hf

theorem quotient_aut_card : Nat.card (Aut Q) = 384 := by
  have hi : Function.Injective entry := by
    intro i j h
    -- Checking the 8 stabilizer entries suffices once the root images coincide.
    have hh := congrArg (fun e : Aut Q => e.val qRoot) h
    have hm (u : QV) (j : Fin 8) : (quotientEntry u j).val qRoot = u := by
      have hj : ∀ j : Fin 8, (stabilizerEntry j).val qRoot = qRoot := by decide +kernel
      change (qMove u).val ((stabilizerEntry j).val qRoot) = u
      rw [hj, qMove_root]
    change (quotientEntry _ _).val qRoot = (quotientEntry _ _).val qRoot at hh
    rw [hm, hm] at hh
    have hd : Function.Injective decode := by decide +kernel
    have hv := congrArg Fin.val (hd hh)
    change i.val / 8 = j.val / 8 at hv
    have hinj : Function.Injective stabilizerEntry := by
      intro p q hp
      have hart : ∀ p q : Fin 8,
          (∀ v : QV, (stabilizerEntry p).val v = (stabilizerEntry q).val v) → p = q := by
        decide +kernel
      exact hart p q (fun v => congrArg (fun e : Aut Q => e.val v) hp)
    have hr (k : Fin 384) : entry k =
        quotientEntry (decode ⟨k.val / 8, by have := k.isLt; omega⟩) ⟨k.val % 8, by omega⟩ := rfl
    rw [hr i, hr j] at h
    unfold quotientEntry at h
    have hs : (⟨i.val % 8, by omega⟩ : Fin 8) = ⟨j.val % 8, by omega⟩ :=
      hinj (mul_left_cancel (by simpa only [hh] using h))
    have hs' := congrArg Fin.val hs
    apply Fin.ext
    change i.val % 8 = j.val % 8 at hs'
    omega
  exact (Nat.card_congr (Equiv.ofBijective entry ⟨hi, entry_surjective⟩).symm).trans (Nat.card_fin _)

end Rozman
