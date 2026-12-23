/- GID: D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/WideOctantLocality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp voxel locality for nonlinear eight-octant descent at every positive width. -/
module

public import D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin

/-! The eight-octant cube is partitioned into width-w blocks. A middle voxel
covers the closed face-neighbor input region at the sharp Manhattan radius,
and two prescribed holes supply the matching locality obstruction. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality


abbrev Voxel (w : ℕ) := Fin 3 → Fin (2 * w)
abbrev Oct := D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps.Octant
abbrev State (w : ℕ) := Voxel w → Bool
open scoped BigOperators

def blockOf {w : ℕ} (p : Voxel w) : Oct := fun k => decide (w ≤ (p k).val)

def dist {w : ℕ} (p q : Voxel w) : ℕ :=
  ∑ k : Fin 3, Nat.dist (p k).val (q k).val

def sensing {w : ℕ} (r : ℕ) (p : Voxel w) : Set (Voxel w) := {q | dist p q ≤ r}

def full {w : ℕ} (x : State w) (j : Oct) : Prop := ∀ q, blockOf q = j → x q = true

def coarse {w : ℕ} (x : State w) (j : Oct) : Prop :=
  ∃ i, hammingDist j i ≤ 1 ∧ full x i

def Commutes {w : ℕ} (T : State w → State w) : Prop :=
  ∀ x j, full (T x) j ↔ coarse x j

def radius (w : ℕ) : ℕ := 2 * w - 1 + w / 2

private theorem radius_arith (w : ℕ) (hw : 0 < w) (r : ℕ) :
    radius w ≤ r ↔ 5 * w - 3 ≤ 2 * r := by
  unfold radius
  omega

private def center {w : ℕ} (hw : 0 < w) (j : Oct) : Voxel w :=
  fun k => ⟨if j k then 2 * w - 1 - w / 2 else w / 2, by split <;> omega⟩

private theorem center_block {w : ℕ} (hw : 0 < w) (j : Oct) :
    blockOf (center hw j) = j := by
  funext k
  cases h : j k <;> simp [blockOf,center,h] <;> omega

private theorem axis_bound {w : ℕ} (hw : 0 < w) (a b : Bool) (q : Fin (2 * w))
    (h : decide (w ≤ q.val) = b) :
    Nat.dist (if a then 2 * w - 1 - w / 2 else w / 2) q.val ≤
      w / 2 + (if a ≠ b then 2 * w - 1 - 2 * (w / 2) else 0) := by
  have hq := q.isLt
  cases a <;> cases b <;> simp [Nat.dist] at h ⊢ <;> omega

private theorem dist_center {w : ℕ} (hw : 0 < w) (j : Oct) (q : Voxel w)
    (h : hammingDist j (blockOf q) ≤ 1) : dist (center hw j) q ≤ radius w := by
  unfold dist
  calc
    _ ≤ ∑ k : Fin 3, (w / 2 + if j k ≠ blockOf q k then 2 * w - 1 - 2 * (w / 2) else 0) :=
      Finset.sum_le_sum (fun k _ => axis_bound hw (j k) (blockOf q k) (q k) rfl)
    _ = 3 * (w / 2) + (2 * w - 1 - 2 * (w / 2))*hammingDist j (blockOf q) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [← show (∑ k : Fin 3, if j k ≠ blockOf q k then (1 : ℕ) else 0) =
            hammingDist j (blockOf q) by simp only [hammingDist, Finset.sum_boole, Nat.cast_id],
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          by_cases h : j k = blockOf q k <;> simp [h]
    _ ≤ radius w := by
      have hmul : (2 * w - 1 - 2 * (w / 2))*hammingDist j (blockOf q) ≤
          (2 * w - 1 - 2 * (w / 2))*1 := Nat.mul_le_mul_left _ h
      rw [Nat.mul_one] at hmul
      unfold radius
      omega



open D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (HoleCondition Local realizes_iff)

abbrev Output (w : ℕ) (j : Oct) := {p : Voxel w // blockOf p = j}
abbrev Neighbor (j : Oct) := {i : Oct // hammingDist j i ≤ 1}

def block {w : ℕ} {j : Oct} (i : Neighbor j) : Set (Voxel w) := {q | blockOf q = i.1}

private theorem local_global {w : ℕ} (r : ℕ) (j : Oct) (T : State w → State w)
    (hl : Local (sensing r) T) (hT : Commutes T) :
    HoleCondition (block (w := w) (j := j)) (fun p : Output w j => sensing r p.1) := by
  apply (realizes_iff _ _).mp
  refine ⟨fun x p => T x p.1, fun p x y h => hl p.1 x y h, fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨i, hi, hf⟩ := (hT x j).mp (fun p hp => h ⟨p, hp⟩)
    exact ⟨⟨i, hi⟩,hf⟩
  · rintro ⟨i, hi⟩ p
    exact (hT x j).mpr ⟨i.1, i.2, hi⟩ p.1 p.2

private theorem triangle {w : ℕ} (p q z : Voxel w) :
    dist p z ≤ dist p q + dist q z := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => Nat.dist.triangle_inequality _ _ _

private theorem dist_comm {w : ℕ} (p q : Voxel w) :
    dist p q = dist q p := by
  simp only [dist, Nat.dist_comm]

private def base : Oct := fun _ => false
private def xdir : Oct := fun k => decide (k = 0)
private def ydir : Oct := fun k => decide (k = 1)

private theorem xdir_neighbor : hammingDist base xdir ≤ 1 := by decide
private theorem ydir_neighbor : hammingDist base ydir ≤ 1 := by decide

private def hole {w : ℕ} (hw : 0 < w) (j : Oct) : Voxel w :=
  fun k => ⟨if j k then 2 * w - 1 else if j = ydir ∧ k = 2 then w - 1 else 0, by
    split <;> (try split) <;> omega⟩

private theorem hole_block {w : ℕ} (hw : 0 < w) (j : Oct) : blockOf (hole hw j) = j := by
  funext k
  change decide (w ≤ (hole hw j k).val) = j k
  have eq : (hole hw j k).val =
      if j k then 2 * w - 1 else if j = ydir ∧ k = 2 then w - 1 else 0 := rfl
  rw [eq]
  cases j k <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · split <;> apply decide_eq_false <;> omega
  · apply decide_eq_true
    omega

private theorem dir_ne : xdir ≠ ydir := by decide

private theorem hole_dist {w : ℕ} (hw : 0 < w) :
    dist (hole hw xdir) (hole hw ydir) = 5 * w - 3 := by
  unfold dist
  rw [Fin.sum_univ_three]
  simp [hole, xdir, ydir, Nat.dist, dir_ne]
  omega

private theorem lower {w : ℕ} (hw : 0 < w) (r : ℕ) (T : State w → State w)
    (hl : Local (sensing r) T) (hT : Commutes T) : radius w ≤ r := by
  classical
  let H : Set (Voxel w) := {q | q = hole hw (blockOf q)}
  have h := local_global r base T hl hT
  have hH (i : Neighbor base) : ∃ q ∈ block i, q ∈ H := by
    refine ⟨hole hw i.1, hole_block hw i.1, ?_⟩
    change hole hw i.1 = hole hw (blockOf (hole hw i.1))
    rw [hole_block]
  obtain ⟨p, hp⟩ := h H hH
  obtain ⟨x, hxb, hx, hxs⟩ := hp ⟨xdir,xdir_neighbor⟩
  obtain ⟨y, hyb, hy, hys⟩ := hp ⟨ydir,ydir_neighbor⟩
  change blockOf x = xdir at hxb
  change blockOf y = ydir at hyb
  change x = hole hw (blockOf x) at hx
  change y = hole hw (blockOf y) at hy
  change dist p.1 x ≤ r at hxs
  change dist p.1 y ≤ r at hys
  rw [hxb] at hx
  rw [hyb] at hy
  have htriangle := triangle x p.1 y
  rw [dist_comm x p.1, hx, hy, hole_dist hw] at htriangle
  rw [hx] at hxs
  rw [hy] at hys
  apply (radius_arith w hw r).2
  omega

noncomputable def rule {w : ℕ} (r : ℕ) (x : State w) (p : Voxel w) : Bool :=
  D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.update
    (block (j := blockOf p)) (sensing r) x p

private theorem rule_true {w : ℕ} (r : ℕ) (x : State w) (p : Voxel w) :
    rule r x p = true ↔ ∃ i, hammingDist (blockOf p) i ≤ 1 ∧
      ∀ q, blockOf q = i → dist p q ≤ r → x q = true := by
  classical
  unfold rule D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality.update
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨⟨i, h⟩, hi⟩

private theorem rule_local {w : ℕ} (r : ℕ) : Local (sensing r) (rule (w := w) r) := by
  classical
  intro p x y hh
  apply Bool.eq_iff_iff.mpr
  rw [rule_true, rule_true]
  constructor <;> rintro ⟨i, hi, h⟩
  · exact ⟨i, hi, fun q hb hd => (hh q hd).symm ▸ h q hb hd⟩
  · exact ⟨i, hi, fun q hb hd => hh q hd ▸ h q hb hd⟩

private theorem rule_commutes {w : ℕ} (hw : 0 < w) {r : ℕ} (hr : radius w ≤ r) :
    Commutes (rule (w := w) r) := by
  classical
  intro x j
  constructor
  · intro hf
    have hc := hf (center hw j) (center_block hw j)
    obtain ⟨i, hi, h⟩ := (rule_true r x (center hw j)).mp hc
    rw [center_block] at hi
    refine ⟨i, hi, fun q hq => h q hq (le_trans (dist_center hw j q ?_) hr)⟩
    rwa [hq]
  · rintro ⟨i, hi, h⟩ p hp
    exact (rule_true r x p).mpr ⟨i, by rwa [hp], fun q hq _ => h q hq⟩

/-- The least integer voxel radius that admits exact all-state full-occupancy
descent into the closed face-neighbor OR on eight blocks. -/
theorem radius_iff {w : ℕ} (hw : 0 < w) (r : ℕ) :
    (∃ T : State w → State w, Local (sensing r) T ∧ Commutes T) ↔ radius w ≤ r := by
  constructor
  · rintro ⟨T, hl, hT⟩
    exact lower hw r T hl hT
  · intro hr
    exact ⟨rule r,rule_local r,rule_commutes hw hr⟩

#print axioms radius_iff


private theorem rule_monotone {w : ℕ} (r : ℕ) (x y : State w)
    (h : ∀ q, x q = true → y q = true) (p : Voxel w) (hx : rule r x p = true) :
    rule r y p = true := by
  classical
  obtain ⟨i, hi, hg⟩ := (rule_true r x p).mp hx
  exact (rule_true r y p).mpr ⟨i, hi, fun q hb hd => h q (hg q hb hd)⟩

private theorem clamp_axis {w : ℕ} (hw : 0 < w) (p : Fin (2 * w)) (b : Bool) :
    ∃ q : Fin (2 * w), decide (w ≤ q.val) = b ∧
      Nat.dist p.val q.val ≤ w * (if decide (w ≤ p.val) ≠ b then 1 else 0) := by
  have hp := p.isLt
  cases b
  · by_cases h : w ≤ p.val
    · refine ⟨⟨w - 1, by omega⟩, ?_, ?_⟩
      · change decide (w ≤ w - 1) = false
        exact decide_eq_false (by omega)
      · simp [h, Nat.dist]
        omega
    · refine ⟨p, decide_eq_false h, ?_⟩
      simp [h, Nat.dist]
  · by_cases h : w ≤ p.val
    · refine ⟨p, decide_eq_true h, ?_⟩
      simp [h, Nat.dist]
    · refine ⟨⟨w, by omega⟩, ?_, ?_⟩
      · exact decide_eq_true (by simp)
      · simp [h, Nat.dist]
        omega

private theorem meets_neighbour {w : ℕ} (hw : 0 < w) (p : Voxel w) (i : Oct)
    (hi : hammingDist (blockOf p) i ≤ 1) : ∃ q : Voxel w, blockOf q = i ∧ dist p q ≤ w := by
  classical
  choose q hq hdist using fun k : Fin 3 => clamp_axis hw (p k) (i k)
  refine ⟨q, funext hq, ?_⟩
  unfold dist
  calc
    _ ≤ ∑ k : Fin 3, w * (if blockOf p k ≠ i k then (1 : ℕ) else 0) :=
      Finset.sum_le_sum fun k _ => hdist k
    _ = w * hammingDist (blockOf p) i := by
      rw [← Finset.mul_sum]
      simp only [hammingDist, Finset.sum_boole, Nat.cast_id]
    _ ≤ w := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w hi

private theorem rule_uniform {w : ℕ} (hw : 0 < w) (r : ℕ) (hr : radius w ≤ r) (p : Voxel w) :
    rule r (fun _ => false) p = false ∧ rule r (fun _ => true) p = true := by
  classical
  constructor
  · cases hf : rule r (fun _ => false) p
    · rfl
    · exfalso
      obtain ⟨i, hi, hg⟩ := (rule_true r (fun _ => false) p).mp hf
      obtain ⟨q, hqb, hqd⟩ := meets_neighbour hw p i hi
      have hwr : w ≤ r := by unfold radius at hr; omega
      exact Bool.false_ne_true (hg q hqb (le_trans hqd hwr))
  · exact (rule_true r (fun _ => true) p).mpr ⟨blockOf p, by simp, fun q _ _ => rfl⟩

/-- Axis permutation with optional coordinate reflections in the physical cube. -/
def signedVoxel {w : ℕ} (axes : Equiv.Perm (Fin 3)) (s : Oct) (p : Voxel w) : Voxel w :=
  fun k => ⟨if s k then 2 * w - 1 - (p (axes k)).val else (p (axes k)).val, by
    have hp := (p (axes k)).isLt
    split <;> omega⟩

open D5.S3.ConceptDynamics.Sufficiency.CubicOctantCoarseMaps (signedOctant)

private theorem signed_block {w : ℕ} (axes : Equiv.Perm (Fin 3)) (s : Oct) (p : Voxel w) :
    blockOf (signedVoxel axes s p) = signedOctant axes s (blockOf p) := by
  funext k
  have hp := (p (axes k)).isLt
  change decide (w ≤ (if s k then 2 * w - 1 - (p (axes k)).val else (p (axes k)).val)) =
      (s k).xor (decide (w ≤ (p (axes k)).val))
  cases s k
  · simp
  · by_cases h : w ≤ (p (axes k)).val <;> simp [h] <;> omega

private theorem hamming_signed (axes : Equiv.Perm (Fin 3)) (s j i : Oct) :
    hammingDist (signedOctant axes s j) (signedOctant axes s i) = hammingDist j i := by
  have xor_eq (a b c : Bool) : (a.xor b = a.xor c) ↔ b = c := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [hammingDist,signedOctant,ne_eq,xor_eq]
  simpa only [Finset.sum_boole,Nat.cast_id] using
    (Equiv.sum_comp axes (fun k => if j k ≠ i k then (1 : ℕ) else 0))

private theorem oct_bijective (axes : Equiv.Perm (Fin 3)) (s : Oct) :
    Function.Bijective (signedOctant axes s) := by
  constructor
  · intro x y h
    funext k
    have he := congrFun h (axes.symm k)
    simp only [signedOctant,Equiv.apply_symm_apply] at he
    cases s (axes.symm k) <;> simpa using he
  · intro y
    refine ⟨fun k => (s (axes.symm k)).xor (y (axes.symm k)), ?_⟩
    funext k
    simp only [signedOctant,Equiv.symm_apply_apply]
    cases s k <;> cases y k <;> rfl

private theorem voxel_surjective {w : ℕ} (axes : Equiv.Perm (Fin 3)) (s : Oct) :
    Function.Surjective (signedVoxel (w := w) axes s) := by
  intro y
  refine ⟨signedVoxel axes.symm (fun k => s (axes.symm k)) y,?_⟩
  funext k
  apply Fin.ext
  have hy := (y k).isLt
  simp only [signedVoxel,Equiv.symm_apply_apply]
  split <;> simp_all
  omega

private theorem signed_dist {w : ℕ} (axes : Equiv.Perm (Fin 3)) (s : Oct) (p q : Voxel w) :
    dist (signedVoxel axes s p) (signedVoxel axes s q) = dist p q := by
  unfold dist
  calc
    _ = ∑ k : Fin 3, Nat.dist (p (axes k)).val (q (axes k)).val := by
      apply Finset.sum_congr rfl
      intro k _
      have hp := (p (axes k)).isLt
      have hq := (q (axes k)).isLt
      change Nat.dist (if s k then 2 * w - 1 - (p (axes k)).val else (p (axes k)).val)
        (if s k then 2 * w - 1 - (q (axes k)).val else (q (axes k)).val) = _
      cases s k <;> simp [Nat.dist]
      omega
    _ = _ := Equiv.sum_comp axes (fun k => Nat.dist (p k).val (q k).val)

private theorem rule_equivariant {w : ℕ} (r : ℕ) (axes : Equiv.Perm (Fin 3)) (s : Oct)
    (x : State w) (p : Voxel w) :
    rule r (x ∘ signedVoxel axes s) p = rule r x (signedVoxel axes s p) := by
  classical
  let R := signedVoxel (w := w) axes s
  let A := signedOctant axes s
  have ⟨hinj, hsurj⟩ := oct_bijective axes s
  apply Bool.eq_iff_iff.mpr
  rw [rule_true, rule_true]
  constructor
  · rintro ⟨i, hi, hg⟩
    have hn : hammingDist (blockOf (R p)) (A i) ≤ 1 := by
      change hammingDist (blockOf (signedVoxel axes s p)) (A i) ≤ 1
      rw [signed_block]
      exact (hamming_signed axes s (blockOf p) i).trans_le hi
    refine ⟨A i, hn, fun q hq hd => ?_⟩
    obtain ⟨z, hz⟩ := voxel_surjective (w := w) axes s q
    change R z = q at hz
    have hb : blockOf z = i := by
      apply hinj
      change signedOctant axes s (blockOf z) = A i
      rw [← signed_block]
      change blockOf (R z) = A i
      rwa [hz]
    have hdz : dist p z ≤ r := by
      rw [← signed_dist axes s p z]
      change dist (R p) (R z) ≤ r
      rwa [hz]
    have he : x (R z) = true := hg z hb hdz
    rwa [hz] at he
  · rintro ⟨i, hi, hg⟩
    obtain ⟨j, hj⟩ := hsurj i
    have hn : hammingDist (blockOf p) j ≤ 1 := by
      rw [← hamming_signed axes s (blockOf p) j, hj, ← signed_block]
      exact hi
    refine ⟨j, hn, fun q hb hd => ?_⟩
    apply hg (R q)
    · change blockOf (signedVoxel axes s q) = i
      rw [signed_block, hb, hj]
    · change dist (signedVoxel axes s p) (signedVoxel axes s q) ≤ r
      rwa [signed_dist]

/-- The least locally compatible full-group rule attains the optimum. It is
monotone, fixes the uniform states, and commutes with signed coordinate permutations. -/
theorem canonical_rule {w : ℕ} (hw : 0 < w) {r : ℕ} (hr : radius w ≤ r) :
    Local (sensing r) (rule (w := w) r) ∧ Commutes (rule (w := w) r) ∧
      (∀ x y : State w, (∀ q, x q = true → y q = true) →
        ∀ p, rule r x p = true → rule r y p = true) ∧
      (∀ p : Voxel w, rule r (fun _ => false) p = false ∧ rule r (fun _ => true) p = true) ∧
      (∀ axes s x p, rule r (x ∘ signedVoxel (w := w) axes s) p =
        rule r x (signedVoxel axes s p)) :=
  ⟨rule_local r, rule_commutes hw hr, rule_monotone r, rule_uniform hw r hr, rule_equivariant r⟩

#print axioms canonical_rule
end D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
