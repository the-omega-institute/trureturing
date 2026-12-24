import D5.S3.Combinatorics.Polycubes.CommonSuffixFill
import Reg.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
import LeanInformationAuditInterface.Contract.Registration

/-! Readout of the nearest distance in the exact rectangular timing criterion. -/

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.MultiGapFill
open _root_.D5.S3.Combinatorics.Polycubes.CommonSuffixFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Polycubes.CommonSuffixFill

noncomputable section

private abbrev signature := OrderedFillProbe.probeArena.signature

private def zeroDistance : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev profileArena : Arena where
  signature := signature
  Law source := ∀ {d k : ℕ} {L R : Fin d → ℕ} (e : Fin k ≃ Axis L R)
    (_ : Monotone (marginGap L R ∘ e)) (D : ℕ) (hA : (signFamily L R D).Nonempty)
    (_ : (bilateralAxes L R).card ≤ D),
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (u : ℕ → ℕ),
      StrictMono g ∧ (∀ j, 0 < m j) ∧ (∀ j i, marginGap L R (e (b ⟨j,i⟩)) = g j) ∧
      let H := 2*(D : ℤ)-baseCapacity L R
      let T := requiredCapacity m g H
      let feasible (p : Fin n → ℕ) := (∀ j, p j ≤ m j) ∧ T ≤ ∑ j, g j*p j
      let pstar (j : Fin n) := u j.val-u (j.val+1)
      let S (j : ℕ) := 2*(u j : ℤ)-suffixCount m j
      (∀ j ≤ n, (∃ p, feasible p ∧ suffixCount p j = u j) ∧
        ∀ p, feasible p → u j ≤ suffixCount p j) ∧
      (∀ j ≤ n, ∀ c, u j ≤ c ↔ feasible (topCounts m j c)) ∧
      (∀ j, pstar j ≤ m j) ∧
      ((∃ p, feasible p ∧ ∀ j ≤ n, suffixCount p j = u j) ↔ feasible pstar) ∧
      (feasible pstar →
        ∃ a ≤ n, (∀ j ≤ n, S j ≤ S a) ∧
          ∀ r,
            let P := (r%2 : ℕ)*S 0 + ((r : ℤ)-(r%2 : ℕ))*S a
            gridLevel (signFamily L R D) hA r = P ∧
            (∃ t : Axis L R → Fin (r+1),
              (∀ j i, alignedCoordinate t (e (b ⟨j,i⟩)) =
                if j.val < a then ((r%2 : ℕ) : ℤ) else (r : ℤ)) ∧
                probeMin (signFamily L R D) hA t = P) ∧
            ∀ tick, AttainableBy L R (r+1) D tick ↔
              (2 : ℤ)*(r+1)*(source.readout () () D) + P ≤ 2*tick+(bilateralAxes L R).card*(r : ℤ))

private theorem zero_rejected : ¬ profileArena.Law zeroDistance := by
  classical
  intro law
  let L : Fin 1 → ℕ := fun _ => 0
  let R : Fin 1 → ℕ := fun _ => 1
  have haxes : bilateralAxes L R = ∅ := by ext i; simp [bilateralAxes, L]
  let : IsEmpty (Axis L R) := ⟨fun i => by simpa [haxes] using i.property⟩
  let e : Fin 0 ≃ Axis L R := Equiv.equivOfIsEmpty _ _
  have hmono : Monotone (marginGap L R ∘ e) := fun i => Fin.elim0 i
  let σ : Fin 1 → Bool := fun _ => true
  have hf : feasible L R 1 σ := by simp [feasible, orientedCapacity, haxes, L, R]
  have hA : (signFamily L R 1).Nonempty :=
    ⟨reversedSign L R σ, mem_signFamily.mpr ⟨σ, hf, rfl⟩⟩
  have hk : (bilateralAxes L R).card ≤ 1 := by simp [haxes]
  obtain ⟨n, m, g, b, u, _, hm, _, _, _, _, _, hres⟩ := law e hmono 1 hA hk
  have hn : n = 0 := by
    by_contra hne
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero hne⟩
    exact Fin.elim0 (b ⟨j,⟨0,hm j⟩⟩)
  subst n
  have hfeasible :
      (∀ j : Fin 0, u j.val-u (j.val+1) ≤ m j) ∧
      requiredCapacity m g (2*(1 : ℤ)-baseCapacity L R) ≤
        ∑ j, g j*(u j.val-u (j.val+1)) := by
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    norm_num [requiredCapacity, baseCapacity, haxes, L, R]
  obtain ⟨a, _, _, ht⟩ := hres hfeasible
  have hread : zeroDistance.readout () () 1 = 0 := rfl
  have htry : AttainableBy L R 1 1 0 := ((ht 0).2.2 0).mpr (by
    norm_num [hread, haxes])
  have hq := (exact_timing_inequality L R 1 0 0 hk hA).mp htry
  have hv := (ht 0).1
  norm_num at hv
  norm_num [hv,haxes] at hq


def profileFamily : Registration profileArena (type_of% @common_suffix_fill) where
  actual := OrderedFillProbe.probeFamily.actual
  bridge := Iff.rfl
  variation := ⟨@common_suffix_fill, zeroDistance, zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := OrderedFillProbe.probeFamily.dependence

end

end Reg.D5.S3.Combinatorics.Polycubes.CommonSuffixFill
