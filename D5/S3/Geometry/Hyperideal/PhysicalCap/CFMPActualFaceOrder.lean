/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPActualFaceOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The corrected face-cofactor ordering gives a true strict full-turn bound for each shared owner of the 160-tet carrier. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalWinding
import Mathlib.Tactic.Linarith

open Real CFMPAngleWind CFMPMixedSplice CFMPPhysicalCorner CFMPPhysicalWind CFMPPhysicalLinked
namespace CFMPActualFaceOrder

-- Consume the already verified rational corner arithmetic; the table is the
-- exact untransposed source from CFMPAngleWind, not the transposed old lookup.
open private CFMPPhysicalLinked.intCorner_pass CFMPPhysicalLinked.pick
  CFMPPhysicalLinked.pick_mem CFMPPhysicalLinked.raw_pick
  from D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalWinding

/-- The public 26-by-16 exact table is consumed by the continuous physical box bound. -/
private theorem true_sector_angle_lower (x A B D E : ℕ) (p : ℤ)
    (hmem : ([x,A,B,D,E], p) ∈ rationalDirections)
    (o a b d e : ℝ) (hx : 1 ≤ raw x) (ho : 1 ≤ o)
    (ha : 1 ≤ a ∧ a ≤ raw A) (hb : 1 ≤ b ∧ b ≤ raw B)
    (hd : 1 ≤ d ∧ d ≤ raw D) (he : 1 ≤ e ∧ e ≤ raw E) :
    angle 10000 p ≤ arccos (linP (raw x) o a b d e /
       sqrt (linkQ (raw x) a b * linkQ (raw x) d e)) := by
  have hh := List.all_eq_true.mp rational_pattern_checks.2 _ hmem
  change ((choices A).all fun i => (choices B).all fun j =>
    (choices D).all fun k => (choices E).all fun l => lowerCorner x i j k l p) = true at hh
  have H (i j k l : Bool) :=
    intCorner_pass x (pick A i) (pick B j) (pick D k) (pick E l) p
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hh _ (pick_mem A i)) _ (pick_mem B j)) _
        (pick_mem D k)) _ (pick_mem E l))
  have base := H false false false false
  have H' (i j k l : Bool) : pass (cos (angle 10000 p)) (raw x) 1
      (edgeEnd (raw A) i) (edgeEnd (raw B) j) (edgeEnd (raw D) k) (edgeEnd (raw E) l) := by
    simpa only [raw_pick] using (H i j k l).2.2.2
  have hcos := physical_corner_box_bound (cos (angle 10000 p)) (raw x) o a b d e
    (raw A) (raw B) (raw D) (raw E) base.2.1 base.2.2.1 hx ho ha hb hd he H'
  have hAngle := angle_range (D := 10000) (by decide) base.1
  simpa only [arccos_cos hAngle.1.le hAngle.2.le] using Real.arccos_le_arccos hcos

theorem directionLookup_mem (w : List Nat) (hp : 0 < directionLookup w) :
    (w, directionLookup w) ∈ rationalDirections := by
  unfold directionLookup at hp ⊢
  cases h : rationalDirections.find? (fun a => a.1 == w) with
  | none => simp [h] at hp
  | some z =>
    have hm := List.mem_of_find?_eq_some h
    have ht : (z.1 == w) = true := List.find?_some (p := fun a : List Nat × ℤ => a.1 == w) h
    have hz : z.1 = w := beq_iff_eq.mp ht
    rcases z with ⟨w',p⟩
    simp only [Option.map_some,Option.getD_some]
    exact hz ▸ hm

def truePrefixTimes (v : Nat) (row : List Nat) : List Nat :=
  (row.flatMap fun t => [t, faceMove v t]).take 12

theorem true_prefix_lookup_pos (u v : Nat) (row : List Nat) (hm : (u,v,row) ∈ orbitRows)
    (t : Nat) (ht : t ∈ truePrefixTimes v row) :
    0 < directionLookup (capWord 3 u v t) := by
  have hp := List.all_eq_true.mp literalMixedPasses.2 (u,v,row) hm
  change ownerPasses (ownerWord u v row) = true at hp
  unfold ownerPasses at hp
  have hal := (Bool.and_eq_true_iff.mp hp).1
  have hw : directionLookup (capWord 3 u v t) ∈ ownerWord u v row := by
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hal _ hw)

noncomputable def trueOwnerAngle (L : Nat × Nat × Nat → ℝ) (u v t : Nat) : ℝ :=
  let (c,d) := compPair u v
  let R (i j : Nat) := L (key i j t)
  let S (i j : Nat) := let (k,l) := compPair i j; R k l
  arccos (linP (R u v) (R c d) (S c u) (S c v) (S d u) (S d v) /
    sqrt (linkQ (R u v) (S c u) (S c v) * linkQ (R u v) (S d u) (S d v)))

private theorem true_owner_local (L : Nat × Nat × Nat → ℝ) (u v t : Nat)
    (hp : 0 < directionLookup (capWord 3 u v t))
    (hAtCap : L (key u v t) = raw (capAt 3 u v t))
    (hbox : ∀ i j : Nat, 1 ≤ L (key i j t) ∧ L (key i j t) ≤ raw (capAt 3 i j t)) :
    angle 10000 (directionLookup (capWord 3 u v t)) ≤
      trueOwnerAngle L u v t := by
  let R (i j : Nat) := L (key i j t)
  let S (i j : Nat) := let (k,l) := compPair i j; R k l
  cases hc : compPair u v with
  | mk c d =>
    have hs (i j : Nat) : 1 ≤ S i j ∧ S i j ≤ raw (otherCap 3 i j t) := by
      cases hj : compPair i j with
      | mk k l => simpa [S,otherCap,hj,R] using hbox k l
    have hword : capWord 3 u v t =
        [capAt 3 u v t, otherCap 3 c u t, otherCap 3 c v t, otherCap 3 d u t, otherCap 3 d v t] := by
      simp [capWord,hc]
    have hm := directionLookup_mem _ hp
    rw [hword] at hm
    have h := true_sector_angle_lower _ _ _ _ _ _ hm (R c d) (S c u) (S c v) (S d u) (S d v)
      (hAtCap ▸ (hbox u v).1) (hbox c d).1 (hs c u) (hs c v) (hs d u) (hs d v)
    unfold trueOwnerAngle
    rw [hc]
    simpa only [← hword, ← hAtCap] using h

private theorem map_sum_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simpa using add_le_add (h y (by simp)) (ih (fun x hm => h x (List.mem_cons_of_mem _ hm)))

/-- Actual, positive-side box lower bound for a protected owner prefix, with
one raw value per protected physical owner key. The omitted other sectors are
not needed for this strict full-turn bound. -/
theorem true_owner_prefix_full_turn (L : Nat × Nat × Nat → ℝ)
    (u v : Nat) (row : List Nat) (hm : (u,v,row) ∈ orbitRows)
    (hAtCap : ∀ t ∈ truePrefixTimes v row, L (key u v t) = raw (capAt 3 u v t))
    (hbox : ∀ t ∈ truePrefixTimes v row, ∀ i j : Nat,
      1 ≤ L (key i j t) ∧ L (key i j t) ≤ raw (capAt 3 i j t)) :
    2 * π < ((truePrefixTimes v row).map (trueOwnerAngle L u v)).sum := by
  apply (literal_mixed_surrogate_prefix_angles u v row hm).trans_le
  rw [ownerWord, List.map_map]
  apply map_sum_le
  intro t ht
  exact true_owner_local L u v t (true_prefix_lookup_pos u v row hm t ht) (hAtCap t ht) (hbox t ht)

#print axioms true_owner_prefix_full_turn
/-- The unchecked suffix only adds nonnegative real angle; the certified prefix
alone supplies the strict inequality. -/
theorem true_owner_full_turn (L : Nat × Nat × Nat → ℝ)
    (u v : Nat) (row : List Nat) (hm : (u,v,row) ∈ orbitRows)
    (hAtCap : ∀ t ∈ truePrefixTimes v row, L (key u v t) = raw (capAt 3 u v t))
    (hbox : ∀ t ∈ truePrefixTimes v row, ∀ i j : Nat,
      1 ≤ L (key i j t) ∧ L (key i j t) ≤ raw (capAt 3 i j t)) :
    2 * π < (((row.flatMap fun t => [t,faceMove v t]).map (trueOwnerAngle L u v)).sum) := by
  let xs := row.flatMap fun t => [t,faceMove v t]
  let f := trueOwnerAngle L u v
  have hp := true_owner_prefix_full_turn L u v row hm hAtCap hbox
  change 2 * π < ((xs.take 12).map f).sum at hp
  have hz : 0 ≤ ((xs.drop 12).map f).sum := by
    have H (ys : List Nat) : 0 ≤ (ys.map f).sum := by
      induction ys with
      | nil => simp
      | cons a as ih =>
        have h : 0 ≤ f a := by unfold f trueOwnerAngle; split; exact arccos_nonneg _
        simpa using add_nonneg h ih
    exact H _
  change 2 * π < (xs.map f).sum
  have he : (xs.map f).sum = ((xs.take 12).map f).sum + ((xs.drop 12).map f).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [he]
  linarith only [hp,hz]

#print axioms true_owner_full_turn
end CFMPActualFaceOrder
