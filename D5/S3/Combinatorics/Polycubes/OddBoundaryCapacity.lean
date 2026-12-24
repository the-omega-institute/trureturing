/- GID: D5/S3/Combinatorics/Polycubes/OddBoundaryCapacity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OddBoundaryCapacity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact full-block timing by feasible sign probes, with sharp odd-width obstructions. -/
import D5.S3.Combinatorics.Polycubes.BoundaryCapacity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.BoundaryCapacity
open scoped BigOperators

variable {d : ℕ}

def orientedCapacity (left right : Fin d → ℕ) (σ : Fin d → Bool) (i : Fin d) : ℕ :=
  if i ∈ bilateralAxes left right then (if σ i then right i else left i)
  else max (left i) (right i)

def feasible (left right : Fin d → ℕ) (D : ℕ) (σ : Fin d → Bool) : Prop :=
  D ≤ ∑ i, orientedCapacity left right σ i

def probeValue {w : ℕ} (σ : Fin d → Bool) (t : Point d w) (i : Fin d) : ℕ :=
  if σ i then (t i).val else w-1-(t i).val

def coversProbe {h : ℕ} (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (t : Point d (2*h+1)) : Prop :=
  (bilateralAxes left right).card * h ≤
    ∑ i ∈ bilateralAxes left right, probeValue σ t i

def Attains (left right : Fin d → ℕ) (w D : ℕ) : Prop :=
  ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
    ∀ n, FullAfter left right w S n ↔ threshold (bilateralAxes left right).card w D ≤ n

private def outwardProbe {w : ℕ} (left right : Fin d → ℕ) (t : Point d w) :
    Point d w := fun i =>
      ⟨if left i = 0 then 0 else if right i = 0 then w-1 else (t i).val, by
        have ht := (t i).isLt
        split <;> (try split) <;> omega⟩

private def sourceSigns (s : Offset d) : Fin d → Bool :=
  fun i => decide (0 ≤ s i)

private theorem source_capacity (left right : Fin d → ℕ) (s : Offset d)
    (hs : coarseBox left right s) (i : Fin d) :
    (s i).natAbs ≤ orientedCapacity left right (sourceSigns s) i := by
  classical
  have hbox := hs i
  unfold orientedCapacity sourceSigns
  by_cases hb : i ∈ bilateralAxes left right
  · rw [ite_eq_left hb]
    by_cases hsgn : 0 ≤ s i
    · simp [hsgn]
      omega
    · simp [hsgn]
      omega
  · rw [ite_eq_right hb]
    have hl := le_max_left (left i) (right i)
    have hr := le_max_right (left i) (right i)
    omega

private theorem outward_save_le {w : ℕ} (left right : Fin d → ℕ)
    (s : Offset d) (hs : coarseBox left right s) (t : Point d w) (i : Fin d) :
    saving (s i) (outwardProbe left right t i) ≤
      if i ∈ bilateralAxes left right then probeValue (sourceSigns s) t i else 0 := by
  classical
  have hbox := hs i
  by_cases hl : left i = 0
  · have hn : ¬ s i < 0 := by
      rw [hl] at hbox
      omega
    simp [outwardProbe, saving, bilateralAxes, hl, hn]
  · by_cases hr : right i = 0
    · have hp : ¬ 0 < s i := by
        rw [hr] at hbox
        omega
      simp [outwardProbe, saving, bilateralAxes, hl, hr, hp]
    · have hbil : i ∈ bilateralAxes left right := by
        simp [bilateralAxes, Nat.pos_of_ne_zero hl, Nat.pos_of_ne_zero hr]
      rw [ite_eq_left hbil]
      unfold outwardProbe saving probeValue sourceSigns
      simp only [hl, hr, ite_false]
      by_cases hz : s i = 0
      · simp [hz]
      · by_cases hp : 0 < s i
        · simp [hp, hp.le]
        · have hn : s i < 0 := by omega
          have hnn := not_le_of_gt hn
          simp [hp, hn, hnn]

private theorem necessary {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (D n : ℕ)
    (hA : ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      FullAfter left right w S n)
    (t : Point d w) : ∃ σ, feasible left right D σ ∧
      w*D ≤ n + ∑ i ∈ bilateralAxes left right, probeValue σ t i := by
  classical
  obtain ⟨S, hS, hclosest, hfull⟩ := hA
  let B := bilateralAxes left right
  obtain ⟨s, hs, hdist⟩ :=
    (fullAfter_iff_fillBy hw left right S hS n).mp hfull (outwardProbe left right t)
  let σ := sourceSigns s
  refine ⟨σ, ?_, ?_⟩
  · unfold feasible
    exact (hclosest.1 s hs).trans <|
      Finset.sum_le_sum (fun i _ => source_capacity left right s (hS s hs) i)
  · have hsum := source_sum s (outwardProbe left right t)
    have hsav : ∑ i : Fin d, saving (s i) (outwardProbe left right t i) ≤
        ∑ i ∈ B, probeValue σ t i := by
      calc
        _ ≤ ∑ i : Fin d, if i ∈ B then probeValue σ t i else 0 :=
          Finset.sum_le_sum (fun i _ => outward_save_le left right s (hS s hs) t i)
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
    have hprod := Nat.mul_le_mul_left w (hclosest.1 s hs)
    change w*D ≤ n + ∑ i ∈ B, probeValue σ t i
    omega


private def orientedOffset (left right : Fin d → ℕ) (σ : Fin d → Bool) (a : Fin d → ℕ) :
    Offset d := fun i =>
  if i ∈ bilateralAxes left right then (if σ i then (a i : ℤ) else -(a i : ℤ))
  else if left i = 0 then (a i : ℤ) else -(a i : ℤ)

private theorem oriented_box (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (a : Fin d → ℕ) (ha : ∀ i, a i ≤ orientedCapacity left right σ i) :
    coarseBox left right (orientedOffset left right σ a) := by
  classical
  intro i
  have hai := ha i
  unfold orientedCapacity at hai
  unfold orientedOffset
  by_cases hi : i ∈ bilateralAxes left right
  · simp only [hi, ite_true] at hai ⊢
    cases hσ : σ i <;> simp [hσ] at hai ⊢ <;> omega
  · simp only [hi, ite_false] at hai ⊢
    have hnot : ¬ (0 < left i ∧ 0 < right i) := by simpa [bilateralAxes] using hi
    by_cases hl : left i = 0
    · simp [hl] at hai ⊢
      omega
    · have hr : right i = 0 := by omega
      simp [hl,hr] at hai ⊢
      omega

private theorem oriented_abs (left right : Fin d → ℕ) (σ : Fin d → Bool) (a : Fin d → ℕ) (i : Fin d) :
    (orientedOffset left right σ a i).natAbs = a i := by
  classical
  unfold orientedOffset
  split <;> (try split) <;> simp

private theorem oriented_saving {w : ℕ} (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (a : Fin d → ℕ) (t : Point d w) (i : Fin d)
    (hi : i ∈ bilateralAxes left right) (ha : a i ≠ 0) :
    saving (orientedOffset left right σ a i) (t i) = probeValue σ t i := by
  have hpos := Nat.pos_of_ne_zero ha
  unfold orientedOffset probeValue
  simp only [hi, ite_true]
  cases hσ : σ i
  · simp only [Bool.false_eq_true, ite_false]
    unfold saving
    rw [ite_eq_right (by omega : ¬ 0 < -(a i : ℤ)), ite_eq_left (by omega : -(a i : ℤ) < 0)]
  · simp only [ite_true]
    unfold saving
    rw [ite_eq_left (by omega : 0 < (a i : ℤ))]

private theorem sufficient {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (D n : ℕ)
    (hD : (bilateralAxes left right).card ≤ D)
    (hcover : ∀ t : Point d w, ∃ σ, feasible left right D σ ∧
      w*D ≤ n + ∑ i ∈ bilateralAxes left right, probeValue σ t i) :
    ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      FullAfter left right w S n := by
  classical
  let B := bilateralAxes left right
  have allocateSigns (σ : Fin d → Bool) (hσ : feasible left right D σ) :
      ∃ a : Fin d → ℕ, (∀ i, a i ≤ orientedCapacity left right σ i) ∧
        (∑ i, a i) = D ∧ ∀ i ∈ B, a i ≠ 0 := by
    have hc : ∀ i ∈ B, 0 < orientedCapacity left right σ i := by
      intro i hi
      have hm : 0 < left i ∧ 0 < right i := by simpa [B,bilateralAxes] using hi
      unfold orientedCapacity
      rw [ite_eq_left hi]
      cases σ i <;> simp [hm]
    obtain ⟨a,ha,hsum,hcount⟩ := allocate_with_support B _ hc D hσ
    rw [min_eq_left hD] at hcount
    have heq : B.filter (fun i => a i ≠ 0) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcount.symm.le
    refine ⟨a,ha,hsum,?_⟩
    intro i hi
    have hmem : i ∈ B.filter (fun i => a i ≠ 0) := heq.symm ▸ hi
    exact (Finset.mem_filter.mp hmem).2
  let S : Set (Offset d) := {s | coarseBox left right s ∧ coarseDist s = D}
  have hS : ∀ s ∈ S, coarseBox left right s := fun s hs => hs.1
  have mkSource (σ : Fin d → Bool) (hσ : feasible left right D σ) :
      ∃ a : Fin d → ℕ, orientedOffset left right σ a ∈ S ∧ ∀ i ∈ B, a i ≠ 0 := by
    obtain ⟨a,ha,hsum,hactive⟩ := allocateSigns σ hσ
    refine ⟨a,⟨oriented_box left right σ a ha, ?_⟩,hactive⟩
    unfold coarseDist
    calc
      _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => oriented_abs left right σ a i
      _ = _ := hsum
  have hc : Closest S D := by
    refine ⟨fun s hs => hs.2.symm.le,?_⟩
    let t : Point d w := fun _ => ⟨0,hw⟩
    obtain ⟨σ,hσ,_⟩ := hcover t
    obtain ⟨a,ha,_⟩ := mkSource σ hσ
    exact ⟨orientedOffset left right σ a,ha,ha.2⟩
  refine ⟨S,hS,hc,?_⟩
  apply (fullAfter_iff_fillBy hw left right S hS n).mpr
  intro t
  obtain ⟨σ,hσ,hcσ⟩ := hcover t
  obtain ⟨a,ha,hactive⟩ := mkSource σ hσ
  let s := orientedOffset left right σ a
  refine ⟨s,ha,?_⟩
  have hsave : (∑ i ∈ B, probeValue σ t i) ≤ ∑ i, saving (s i) (t i) := by
    calc
      _ = ∑ i ∈ B, saving (s i) (t i) :=
        Finset.sum_congr rfl fun i hi => (oriented_saving left right σ a t i hi (hactive i hi)).symm
      _ ≤ ∑ i, saving (s i) (t i) := Finset.sum_le_sum_of_subset (Finset.subset_univ B)
  have hsum := source_sum s t
  rw [ha.2] at hsum
  change w*D ≤ n + ∑ i ∈ B, probeValue σ t i at hcσ
  change sourceDist s t + (∑ i, saving (s i) (t i)) = w*D at hsum
  omega

/-- An exact feasibility criterion for the full-target tick at any positive width. -/
theorem timing_criterion {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (D n : ℕ)
    (hD : (bilateralAxes left right).card ≤ D) :
    (∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      FullAfter left right w S n) ↔
      ∀ t : Point d w, ∃ σ, feasible left right D σ ∧
        w*D ≤ n + ∑ i ∈ bilateralAxes left right, probeValue σ t i := by
  exact ⟨fun hA t => necessary hw left right D n hA t, sufficient hw left right D n hD⟩

/-- Exact odd-width attainment at the refined lower threshold. -/
theorem probe_criterion (left right : Fin d → ℕ) (D h : ℕ)
    (hD : (bilateralAxes left right).card ≤ D) :
    Attains left right (2*h+1) D ↔
      ∀ t : Point d (2*h+1), ∃ σ, feasible left right D σ ∧ coversProbe left right σ t := by
  let w := 2*h+1
  let B := bilateralAxes left right
  let n := threshold B.card w D
  have hw : 0 < w := by omega
  have hroom : B.card*h ≤ w*D := by
    calc
      _ ≤ D*h := Nat.mul_le_mul_right _ hD
      _ ≤ _ := by rw [Nat.mul_comm D h]; exact Nat.mul_le_mul_right D (by omega)
  have hn : n = w*D-B.card*h := by
    unfold n threshold
    rw [min_eq_left hD, show w/2=h by omega]
  have hcriterion := timing_criterion hw left right D n hD
  constructor
  · rintro ⟨S,hS,hclosest,hfull⟩ t
    obtain ⟨σ,hσ,hs⟩ := hcriterion.mp ⟨S,hS,hclosest,(hfull n).mpr le_rfl⟩ t
    refine ⟨σ,hσ,?_⟩
    change B.card*h ≤ ∑ i ∈ B, probeValue σ t i
    rw [hn] at hs
    change w*D ≤ (w*D-B.card*h) + ∑ i ∈ B, probeValue σ t i at hs
    omega
  · intro hcover
    have htime : ∀ t : Point d w, ∃ σ, feasible left right D σ ∧
        w*D ≤ n + ∑ i ∈ B, probeValue σ t i := by
      intro t
      obtain ⟨σ,hσ,hs⟩ := hcover t
      refine ⟨σ,hσ,?_⟩
      change B.card*h ≤ ∑ i ∈ B, probeValue σ t i at hs
      rw [hn]
      omega
    obtain ⟨S,hS,hclosest,hfull⟩ := hcriterion.mpr htime
    refine ⟨S,hS,hclosest,fun m => ⟨(actual_bounds hw left right S hS D hclosest).1 m,?_⟩⟩
    intro hm
    have hfill := (fullAfter_iff_fillBy hw left right S hS n).mp hfull
    apply (fullAfter_iff_fillBy hw left right S hS m).mpr
    intro t
    obtain ⟨s,hs,hd⟩ := hfill t
    exact ⟨s,hs,hd.trans hm⟩

#print axioms timing_criterion
#print axioms probe_criterion


def opposite (σ : Fin d → Bool) : Fin d → Bool := fun i => !σ i

def Complementary (left right : Fin d → ℕ) (D : ℕ) : Prop :=
  ∃ σ, feasible left right D σ ∧ feasible left right D (opposite σ)

private theorem probe_sum {h : ℕ} (σ : Fin d → Bool) (t : Point d (2*h+1)) (i : Fin d) :
    probeValue σ t i + probeValue (opposite σ) t i = 2*h := by
  have ht := (t i).isLt
  unfold probeValue opposite
  cases σ i <;> simp <;> omega

private theorem pair_cover {h : ℕ} (left right : Fin d → ℕ)
    (σ : Fin d → Bool) (t : Point d (2*h+1)) :
    coversProbe left right σ t ∨ coversProbe left right (opposite σ) t := by
  let B := bilateralAxes left right
  have hs : (∑ i ∈ B, probeValue σ t i) + (∑ i ∈ B, probeValue (opposite σ) t i) =
      B.card*(2*h) := by
    rw [← Finset.sum_add_distrib]
    simp [probe_sum]
  have he : B.card*(2*h) = B.card*h+B.card*h := by
    rw [Nat.two_mul, Nat.mul_add]
  rw [he] at hs
  change _ ≤ (∑ i ∈ B, probeValue σ t i) ∨ _ ≤ (∑ i ∈ B, probeValue (opposite σ) t i)
  change B.card*h ≤ (∑ i ∈ B, probeValue σ t i) ∨
    B.card*h ≤ (∑ i ∈ B, probeValue (opposite σ) t i)
  omega

private def difference (left right : Fin d → ℕ) (i : Fin d) : ℤ :=
  (left i : ℤ) - (right i : ℤ)

private def capacityProbe {h : ℕ} (left right : Fin d → ℕ)
    (hroom : ∀ i ∈ bilateralAxes left right, (difference left right i).natAbs ≤ h) :
    Point d (2*h+1) := fun i =>
  ⟨if i ∈ bilateralAxes left right then ((h : ℤ) + difference left right i).toNat else h, by
    split
    · rename_i hi
      have hk := hroom i hi
      omega
    · omega⟩

private theorem diff_capacity {h : ℕ} (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (hroom : ∀ i ∈ bilateralAxes left right, (difference left right i).natAbs ≤ h)
    (i : Fin d) :
    ((probeValue σ (capacityProbe left right hroom) i : ℕ) : ℤ) - h =
      if i ∈ bilateralAxes left right then
        (orientedCapacity left right (opposite σ) i : ℤ) - orientedCapacity left right σ i else 0 := by
  classical
  unfold probeValue capacityProbe opposite orientedCapacity difference
  by_cases hi : i ∈ bilateralAxes left right
  · simp only [hi, ite_true]
    have hk := hroom i hi
    unfold difference at hk
    by_cases hsig : σ i = true
    · simp [hsig]
      omega
    · have hs : σ i = false := Bool.eq_false_iff.mpr hsig
      simp [hs]
      omega
  · simp only [hi, ite_false]
    by_cases hsig : σ i = true
    · simp [hsig]
    · have hs : σ i = false := Bool.eq_false_iff.mpr hsig
      simp [hs]
      omega

/-- A complementary pair suffices, and large centered probes detect its absence. -/
theorem complementary_criterion (left right : Fin d → ℕ) (D h : ℕ)
    (hD : (bilateralAxes left right).card ≤ D) :
    (Complementary left right D → Attains left right (2*h+1) D) ∧
    ((∀ i ∈ bilateralAxes left right, left i ≤ right i + h ∧ right i ≤ left i + h) →
      Attains left right (2*h+1) D → Complementary left right D) := by
  classical
  refine ⟨?_,?_⟩
  · rintro ⟨σ,hσ,hopp⟩
    apply (probe_criterion left right D h hD).mpr
    intro t
    rcases pair_cover left right σ t with ht | ht
    · exact ⟨σ,hσ,ht⟩
    · exact ⟨opposite σ,hopp,ht⟩
  · intro hmargin hA
    have hroom : ∀ i ∈ bilateralAxes left right, (difference left right i).natAbs ≤ h := by
      intro i hi
      obtain ⟨hl, hr⟩ := hmargin i hi
      unfold difference
      omega
    let t := capacityProbe left right hroom
    obtain ⟨σ,hσ,hprobe⟩ := (probe_criterion left right D h hD).mp hA t
    refine ⟨σ,hσ,?_⟩
    unfold feasible at hσ ⊢
    let B := bilateralAxes left right
    have hp : B.card*h ≤ ∑ i ∈ B, probeValue σ t i := hprobe
    have hcap : (∑ i, (orientedCapacity left right σ i : ℤ)) ≤
        ∑ i, (orientedCapacity left right (opposite σ) i : ℤ) := by
      have hunilat : ∀ i, i ∉ B →
          orientedCapacity left right σ i = orientedCapacity left right (opposite σ) i := by
        intro i hi
        simp [orientedCapacity, B] at hi ⊢
        by_cases hb : i ∈ bilateralAxes left right
        · exact (hi hb).elim
        · simp [hb]
      have heq : (∑ i ∈ B, (((probeValue σ t i : ℕ) : ℤ) - (h : ℤ))) =
          (∑ i, (orientedCapacity left right (opposite σ) i : ℤ)) -
            ∑ i, (orientedCapacity left right σ i : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ = ∑ i ∈ B, ((orientedCapacity left right (opposite σ) i : ℤ) -
                orientedCapacity left right σ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simpa only [t, B, hi, ite_true] using diff_capacity left right σ hroom i
          _ = _ := by
            apply Finset.sum_subset (Finset.subset_univ B)
            intro i _ hi
            rw [hunilat i hi, sub_self]
      rw [Finset.sum_sub_distrib] at heq
      have hcard : (∑ _i ∈ B, (h : ℤ)) = (B.card*h : ℕ) := by
        simp
      rw [hcard, ← Nat.cast_sum] at heq
      omega
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hcap
    exact hσ.trans (by exact_mod_cast hcap)

#print axioms complementary_criterion


private def familyLeft (m : ℕ) : Fin (m+1) → ℕ := fun _ => 1
private def familyRight (m : ℕ) : Fin (m+1) → ℕ := Fin.cons m (fun _ => 2)
private def starSign (m : ℕ) : Fin (m+1) → Bool := Fin.cons false (fun _ => true)
private def pickSign {m : ℕ} (j : Fin m) : Fin (m+1) → Bool := Fin.cons true (fun i => decide (i = j))

private theorem familyAxes {m : ℕ} (hm : 3 ≤ m) :
    bilateralAxes (familyLeft m) (familyRight m) = Finset.univ := by
  ext i
  simp only [bilateralAxes, Finset.mem_filter, Finset.mem_univ, true_and, familyLeft, Nat.zero_lt_one, familyRight]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (by omega : 0 < m)
  · simp

private theorem star_feasible {m : ℕ} (hm : 3 ≤ m) : feasible (familyLeft m) (familyRight m) (2*m+1) (starSign m) := by
  simp only [feasible, orientedCapacity, familyAxes hm, Finset.mem_univ, ite_true]
  simp only [familyLeft, familyRight, starSign]
  rw [Fin.sum_univ_succ]
  simp [mul_comm, Nat.add_comm]

private theorem pick_feasible {m : ℕ} (hm : 3 ≤ m) (j : Fin m) : feasible (familyLeft m) (familyRight m) (2*m+1) (pickSign j) := by
  simp only [feasible, orientedCapacity, familyAxes hm, Finset.mem_univ, ite_true]
  simp only [familyLeft, familyRight, pickSign]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ite_true, decide_eq_true_eq]
  have hsum : (∑ i : Fin m, (if i = j then (2 : ℕ) else 1)) = m+1 := by
    have heq : (fun i : Fin m => if i = j then (2 : ℕ) else 1) = fun i => 1 + (if i = j then 1 else 0) := by
      funext i
      split <;> simp_all
    rw [heq, Finset.sum_add_distrib]
    simp
  rw [hsum]
  omega

private def signedSum {m : ℕ} (b : Fin (m+1) → ℤ) (σ : Fin (m+1) → Bool) : ℤ :=
  ∑ i, if σ i then b i else -b i

private theorem noncover_imp {m h : ℕ} (hm : 3 ≤ m) (t : Point (m+1) (2*h+1))
    (σ : Fin (m+1) → Bool) (hn : ¬ coversProbe (familyLeft m) (familyRight m) σ t) :
    0 < signedSum (fun i => (h : ℤ) - (t i).val) σ := by
  simp only [coversProbe, familyAxes hm, Finset.card_univ, Fintype.card_fin, not_le] at hn
  have hsum : (∑ i : Fin (m+1), (probeValue σ t i : ℤ)) +
      signedSum (fun i => (h : ℤ) - (t i).val) σ = (m+1 : ℕ)*h := by
    unfold signedSum
    rw [← Finset.sum_add_distrib]
    have heq : (∑ i : Fin (m+1), ((probeValue σ t i : ℤ) + (if σ i then (h : ℤ) - (t i).val else -((h : ℤ) - (t i).val)))) = ∑ _i : Fin (m+1), (h : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      have ht := (t i).isLt
      unfold probeValue
      cases σ i
      · simp
        omega
      · simp
    rw [heq]
    simp
  rw [← Nat.cast_sum] at hsum
  exact by omega

private theorem star_sum {m : ℕ} (b : Fin (m+1) → ℤ) :
    signedSum b (starSign m) = -(b 0) + ∑ i : Fin m, b i.succ := by
  unfold signedSum starSign
  rw [Fin.sum_univ_succ]
  simp

private theorem pick_sum {m : ℕ} (b : Fin (m+1) → ℤ) (j : Fin m) :
    signedSum b (pickSign j) = b 0 + 2 * b j.succ - ∑ i : Fin m, b i.succ := by
  classical
  unfold signedSum pickSign
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ite_true, decide_eq_true_eq]
  have hsum : (∑ i : Fin m, if i = j then b i.succ else -b i.succ) = 2*b j.succ - ∑ i : Fin m, b i.succ := by
    have heq : (fun i : Fin m => if i = j then b i.succ else -b i.succ) =
        fun i => (if i = j then 2*b j.succ else 0) - b i.succ := by
      funext i
      by_cases hij : i = j
      · subst i; simp; omega
      · simp [hij]
    rw [heq, Finset.sum_sub_distrib]
    simp
  rw [hsum]
  omega

private theorem family_cover {m h : ℕ} (hm : 3 ≤ m) (hh : h < m-1) (t : Point (m+1) (2*h+1)) :
    ∃ σ, feasible (familyLeft m) (familyRight m) (2*m+1) σ ∧ coversProbe (familyLeft m) (familyRight m) σ t := by
  classical
  by_contra hc
  have hstar := noncover_imp hm t (starSign m) (fun ht => hc ⟨_,star_feasible hm,ht⟩)
  have hpick (j : Fin m) := noncover_imp hm t (pickSign j) (fun ht => hc ⟨_,pick_feasible hm j,ht⟩)
  let b : Fin (m+1) → ℤ := fun i => (h : ℤ) - (t i).val
  let H := ∑ i : Fin m, b i.succ
  have hs : 1 ≤ H - b 0 := by
    change 0 < signedSum b (starSign m) at hstar
    rw [star_sum] at hstar
    change 0 < -b 0 + H at hstar
    omega
  have hp (j : Fin m) : 1 ≤ b 0 + 2*b j.succ - H := by
    have hj := hpick j
    change 0 < signedSum b (pickSign j) at hj
    rw [pick_sum] at hj
    omega
  have htot : (m : ℤ) ≤ m * b 0 + 2*H - m*H := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    simpa [H] using hsum
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hprod := mul_nonneg (show 0 ≤ (m : ℤ)-2 by omega) (show 0 ≤ H-b 0-1 by omega)
  have hb : b 0 ≤ h := by dsimp [b]; omega
  have hh' : (h : ℤ) < (m : ℤ)-1 := by omega
  nlinarith


private theorem family_capacity_pair {m : ℕ} (hm : 3 ≤ m) (σ : Fin (m+1) → Bool) :
    (∑ i, orientedCapacity (familyLeft m) (familyRight m) σ i) +
    (∑ i, orientedCapacity (familyLeft m) (familyRight m) (opposite σ) i) = 4*m+1 := by
  rw [← Finset.sum_add_distrib]
  have heq : (∑ i, (orientedCapacity (familyLeft m) (familyRight m) σ i +
      orientedCapacity (familyLeft m) (familyRight m) (opposite σ) i)) =
      ∑ i, (familyLeft m i + familyRight m i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [orientedCapacity, familyAxes hm, Finset.mem_univ, ite_true, opposite]
    by_cases hσ : σ i = true
    · simp [hσ, Nat.add_comm]
    · have hf : σ i = false := Bool.eq_false_iff.mpr hσ
      simp [hf]
  rw [heq, Fin.sum_univ_succ]
  simp [familyLeft, familyRight]
  omega

private theorem family_no_pair {m : ℕ} (hm : 3 ≤ m) :
    ¬ Complementary (familyLeft m) (familyRight m) (2*m+1) := by
  rintro ⟨σ,hs,hop⟩
  have hsum := family_capacity_pair hm σ
  unfold feasible at hs hop
  omega

private theorem family_room {m : ℕ} (hm : 3 ≤ m) :
    ∀ i ∈ bilateralAxes (familyLeft m) (familyRight m), (difference (familyLeft m) (familyRight m) i).natAbs ≤ m-1 := by
  intro i hi
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [difference, familyLeft, familyRight]
    omega
  · simp [difference, familyLeft, familyRight]
    omega

/-- The family with m light axes has a sharp odd half-width transition at m-1, without any complementary feasible pair. -/
theorem family_attainment {m : ℕ} (hm : 3 ≤ m) (h : ℕ) :
    (Attains (fun _ : Fin (m+1) => 1) (Fin.cons m (fun _ : Fin m => 2))
      (2*h+1) (2*m+1) ↔ h < m-1) ∧
    ¬ Complementary (fun _ : Fin (m+1) => 1) (Fin.cons m (fun _ : Fin m => 2)) (2*m+1) := by
  change (Attains (familyLeft m) (familyRight m) (2*h+1) (2*m+1) ↔ h < m-1) ∧
    ¬ Complementary (familyLeft m) (familyRight m) (2*m+1)
  have hD : (bilateralAxes (familyLeft m) (familyRight m)).card ≤ 2*m+1 := by
    rw [familyAxes hm]; simp; omega
  refine ⟨⟨?_, ?_⟩, family_no_pair hm⟩
  · intro hA
    by_contra hlarge
    have hroom : ∀ i ∈ bilateralAxes (familyLeft m) (familyRight m),
      familyLeft m i ≤ familyRight m i + h ∧ familyRight m i ≤ familyLeft m i + h := by
      intro i hi
      have hdiff := (family_room hm i hi).trans (show m-1 ≤ h by omega)
      unfold difference at hdiff
      omega
    exact family_no_pair hm ((complementary_criterion _ _ _ _ hD).2 hroom hA)
  · intro hh
    exact (probe_criterion _ _ _ _ hD).mpr (family_cover hm hh)

#print axioms family_attainment
end D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
