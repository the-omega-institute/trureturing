/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common eventual odd-radius shift remains common after deleting an axis. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
import Batteries.Tactic.OpenPrivate

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift

open Finset CooperativeFillTime ConvexFillRate
open FiniteOddRadiusOnset UniformOddRadiusPeriod OddRadiusOneExceptionCutoffLowerBound
open GroupedFillTick IntervalGroupedScore
open private coverLift liftedRows liftedRows_bij threshold_lift real_translation grid_translation
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
open private grid_invariant real_invariant
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

private theorem odd_floor_gap_lift {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m+1) → ↥M) (bij : Function.Bijective rows) (n : ℕ) :
    floorGap (coverLift k M) (liftedRows rows) (2*n+1) = floorGap M rows (2*n+1) := by
  let r := 2*n+1
  have odd : r % 2 = 1 := by dsimp [r]; omega
  let e := OrderIso.addRight (-(1 : ℝ))
  have fromScore : realScores (coverLift k M) r (liftedRows rows) = e '' realScores M r rows := by
    ext z
    rw [real_translation rows bij]
    simp only [odd, Nat.cast_one, Set.mem_image]
    constructor
    · intro hz
      exact ⟨z+1, hz, by change z+1 + -1 = z; ring⟩
    · rintro ⟨w, hw, eq⟩
      have same : z + 1 = w := by change w + -1 = z at eq; linarith
      simpa only [same] using hw
  obtain ⟨realNonempty, realBounded⟩ :=
    ArbitraryCoverOddPeriod.Score.real_interval_scores M rows bij.surjective r
  have realEq : sSup (realScores (coverLift k M) r (liftedRows rows)) =
      sSup (realScores M r rows) - 1 := by
    rw [fromScore, ← e.map_csSup' realNonempty realBounded]
    rfl
  obtain ⟨G, hg⟩ := ArbitraryCoverOddPeriod.Score.grid_score_exists M rows bij.surjective n
  change groupedBest M r rows = some G at hg
  have gridEq : groupedBest (coverLift k M) r (liftedRows rows) = some (G-1) := by
    have low : achieves (groupedBest (coverLift k M) r (liftedRows rows)) (G-1) := by
      apply (grid_translation rows bij r _).mpr
      exact ⟨G, hg, by rw [odd]; omega⟩
    obtain ⟨H, hh, lo⟩ := low
    obtain ⟨J, hj, hi⟩ := (grid_translation rows bij r H).mp ⟨H, hh, le_rfl⟩
    have same : J = G := Option.some.inj (hj.symm.trans hg)
    have eq : H = G-1 := by rw [odd, same] at hi; omega
    simpa only [eq] using hh
  change floorGap (coverLift k M) (liftedRows rows) r = floorGap M rows r
  simp only [floorGap, realEq, gridEq, hg, Option.getD_some, Int.cast_sub, Int.cast_one]
  congr 1
  ring

theorem physical_common_period_of_succ (k p : ℕ) :
    PhysicalCommonPeriod (k+1) p → PhysicalCommonPeriod k p := by
  rintro ⟨K, law⟩
  refine ⟨K, ?_⟩
  intro d L R D e M m rows reach enough cover complete n hn first next f g
  have nonempty : M.Nonempty := ⟨_, (rows 0).property⟩
  have threshold := (natural_threshold_iff_reachable_cover M nonempty).mpr
    ⟨d,L,R,D,e,reach,enough,cover⟩
  let a := M.card-1
  have pos : 0 < M.card := card_pos.mpr nonempty
  let ordered : Fin (a+1) ≃ ↥M := (Finset.equivFinOfCardEq (by dsimp [a]; omega)).symm
  let P := coverLift k M
  let orderP := liftedRows (⇑ordered)
  have completeP : Function.Surjective orderP := (liftedRows_bij _ ordered.bijective).surjective
  obtain ⟨dim, A, B, dist, ep, reachable, enoughP, exactP⟩ :=
    (natural_threshold_iff_reachable_cover P ⟨_, (orderP 0).property⟩).mp (threshold_lift threshold)
  have axes : (bilateralAxes A B).card = k+1 := by
    simpa [Axis] using (Fintype.card_congr ep).symm
  obtain ⟨_,_,_,_,_,least,_⟩ := optimal_fill_rate A B dist (axes ▸ enoughP) reachable
  have lf := least (2*n+1+1) (by omega)
  have lg := least (2*(n+p)+1+1) (by omega)
  have fP : IsLeast {t | AttainableBy A B (2*n+1+1) dist t} _ := ⟨lf.1, lf.2.1⟩
  have gP : IsLeast {t | AttainableBy A B (2*(n+p)+1+1) dist t} _ := ⟨lg.1, lg.2.1⟩
  have comparison := law dim A B dist ep P a orderP reachable enoughP exactP completeP n hn _ _ fP gP
  rw [Gap.physicalGap_eq_floorGap A B dist ep reachable enoughP P orderP completeP exactP _ _ gP,
    Gap.physicalGap_eq_floorGap A B dist ep reachable enoughP P orderP completeP exactP _ _ fP] at comparison
  change floorGap (coverLift k M) (liftedRows (⇑ordered)) (2*(n+p)+1) =
    floorGap (coverLift k M) (liftedRows (⇑ordered)) (2*n+1) at comparison
  rw [odd_floor_gap_lift _ ordered.bijective (n+p), odd_floor_gap_lift _ ordered.bijective n] at comparison
  have independent (r : ℕ) : floorGap M rows r = floorGap M ordered r := by
    rw [floorGap, floorGap, grid_invariant M r rows ordered complete ordered.surjective,
      real_invariant M r rows ordered complete ordered.surjective]
  rw [Gap.physicalGap_eq_floorGap L R D e reach enough M rows complete cover _ _ g,
    Gap.physicalGap_eq_floorGap L R D e reach enough M rows complete cover _ _ f,
    independent, independent]
  exact comparison

theorem every_common_period_above_six_dvd (k p : ℕ) (enough : 6 ≤ k)
    (common : PhysicalCommonPeriod k p) : 60 ∣ p := by
  have down (t : ℕ) : PhysicalCommonPeriod (6+t) p → PhysicalCommonPeriod 6 p := by
    induction t with
    | zero => exact id
    | succ t ih => exact fun h => ih (physical_common_period_of_succ (6+t) p h)
  apply (SixAxisExactPeriod.physicalCommonPeriod_six_iff_dvd p).mp
  apply down (k-6)
  rwa [Nat.add_sub_of_le enough]

end D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift
