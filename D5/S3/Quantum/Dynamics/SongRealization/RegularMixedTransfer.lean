/- GID: D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every Song-admissible set is realized by a connected regular oriented graph. -/

import D5.S3.Quantum.Dynamics.SongRealization.IntegralCoordinates
import D5.S3.Quantum.Dynamics.SongRealization.WeightedSelection
import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

/-!
Song's phase-one oriented sufficiency theorem supplies the input to the frozen
regularizer. The resulting oriented graph is a regular mixed graph with the
same complete normalized set in Question 4.
-/

namespace D5.S3.Quantum.Dynamics.SongRealization

open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

attribute [local instance 5] Classical.propDecidable

noncomputable section

/-- Song's Theorem 1.1 (iv) → (ii). Every transfer is to the marked vertex of its
normalized class and has phase one. -/
theorem orientedRealization {Λ : Set (AddCircle (1 : ℝ))} (hΛ : SongAdmissible Λ) :
    Nonempty (OrientedTimeRealization Λ) := by
  classical
  let origin : Λ := ⟨0, hΛ.2.1⟩
  obtain ⟨V, _, _, B, G, p, P, hB, hconnected, hG, hP, hphase⟩ :=
    songIntegralCoordinateRealization hΛ
  let M : Set V := Set.range p
  let label (i : Λ) : M := ⟨p i, ⟨i, rfl⟩⟩
  have label_injective : Function.Injective label :=
    fun _ _ h => p.injective (congrArg Subtype.val h)
  have label_surjective : Function.Surjective label := by
    rintro ⟨v, hv⟩
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, rfl⟩
  obtain ⟨W, _, _, adjacency, hsigned, liftMark, r, hconn, hr, hsquare, hselection⟩ :=
    WeightedSelection.weighted_selection hconnected hB hG
      (M := M) ⟨p origin, ⟨origin, rfl⟩⟩
  let mark : Λ ↪ W := ⟨liftMark ∘ label, liftMark.injective.comp label_injective⟩
  let source := mark origin
  let T : ℝ := P / (r : ℝ)
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (show 0 < r from Nat.lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hTpos : 0 < T := div_pos hP hrpos
  have htime (t : ℝ) : t / T = (r : ℝ) * t / P := by
    rw [show T = P / (r : ℝ) from rfl, div_div_eq_mul_div, mul_comm t]
  have htransfer (t : ℝ) (v : W) :
      Transfers adjacency source v t ↔
        ∃ i : Λ, mark i = v ∧ ((t / T : ℝ) : AddCircle (1 : ℝ)) = i.val := by
    change Transfers adjacency (liftMark (label origin)) v t ↔ _
    rw [hselection, htime]
    constructor
    · rintro ⟨destination, hdestination, hnorm⟩
      obtain ⟨i, rfl⟩ := label_surjective destination
      exact ⟨i, hdestination, (hphase i _).1.mp hnorm⟩
    · rintro ⟨i, hi, ht⟩
      exact ⟨label i, hi, (hphase i _).1.mpr ht⟩
  have hone (t : ℝ) (v : W) (ht : Transfers adjacency source v t) :
      walk adjacency t v source = 1 := by
    obtain ⟨i, rfl, hi⟩ := (htransfer t v).mp ht
    change walk adjacency t (liftMark (label i)) (liftMark (label origin)) = 1
    rw [hsquare, (hphase i ((r : ℝ) * t)).2 (by rwa [htime] at hi), one_pow]
  have hreturn (t : ℝ) :
      Transfers adjacency source source t ↔ ((t / T : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [htransfer]
    constructor
    · rintro ⟨i, hi, ht⟩
      have : i = origin := mark.injective hi
      subst i
      exact ht
    · exact fun ht => ⟨origin, rfl, ht⟩
  have hTreturn : Transfers adjacency source source T := by
    apply (hreturn T).2
    rw [div_self hTpos.ne']
    exact AddCircle.coe_period (1 : ℝ)
  have hleast : LeastReturn adjacency source T := by
    refine ⟨⟨hTpos, hTreturn⟩, ?_⟩
    intro t ht
    obtain ⟨htpos, htreturn⟩ := ht
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_of_pos_iff (1 : ℝ) (by norm_num)
      (div_pos htpos hTpos)).mp ((hreturn t).mp htreturn)
    have hn' : (n : ℝ) = t / T := by simpa using hn
    have hnpos : 0 < n := by
      exact_mod_cast (show (0 : ℝ) < (n : ℝ) from hn'.symm ▸ div_pos htpos hTpos)
    have hnone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    have hquotient : (1 : ℝ) ≤ t / T := hn' ▸ hnone
    simpa only [one_mul] using (le_div_iff₀ hTpos).mp hquotient
  have htimes : normalizedTimes adjacency source T = Λ := by
    ext z
    constructor
    · rintro ⟨t, ⟨v, ht⟩, rfl⟩
      obtain ⟨i, _, hi⟩ := (htransfer t v).mp ht
      change ((t / T : ℝ) : AddCircle (1 : ℝ)) ∈ Λ
      rw [hi]
      exact i.property
    · intro hz
      let i : Λ := ⟨z, hz⟩
      obtain ⟨x, hx⟩ := Quotient.exists_rep z
      let t := x * T
      have hclass : ((t / T : ℝ) : AddCircle (1 : ℝ)) = i.val := by
        rw [show t = x * T from rfl, mul_div_cancel_right₀ _ hTpos.ne']
        exact hx
      exact ⟨t, ⟨mark i, (htransfer t (mark i)).mpr ⟨i, rfl, hclass⟩⟩, hclass⟩
  let X : OrientedTimeRealization Λ :=
    { vertex := W
      finiteVertex := inferInstance
      decidableVertex := inferInstance
      adjacency := adjacency
      signed := hsigned
      connected := hconn
      source := source
      period := T
      leastReturn := hleast
      phase := hone T source hTreturn
      times := htimes }
  exact ⟨X⟩

/-- Every admissible set in Song's Question 4 is the complete normalized transfer-time
set of a connected regular oriented graph of positive degree. Song's Theorem 1.1
(i) → (iv) gives the mixed-graph necessity direction. -/
theorem songRegularOrientedTimeRealization {Λ : Set (AddCircle (1 : ℝ))}
    (hΛ : SongAdmissible Λ) :
    ∃ Y : OrientedTimeRealization Λ, ∃ degree : ℕ,
      let := Y.finiteVertex
      let := Y.decidableVertex
      0 < degree ∧ (support Y.adjacency Y.signed).IsRegularOfDegree degree :=
  song_regular_oriented_realization (fun _ => orientedRealization) hΛ

end

end D5.S3.Quantum.Dynamics.SongRealization
