/- GID: D5/S3/Combinatorics/Polycubes/OctantDilation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OctantDilation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full octant occupancy under bounded six-neighbor dilation has an exact block-distance threshold. -/

import Mathlib.Data.Nat.Dist

/-! Universal coarsening of homogeneous octants in an open cubic grid. -/

set_option autoImplicit false

namespace OctantDilation

abbrev Point := Nat × Nat × Nat
abbrev Octant := Bool × Bool × Bool

def inHalf (width : Nat) (upper : Bool) (x : Nat) : Prop :=
  if upper then width ≤ x ∧ x < 2 * width else x < width

def inBlock (width : Nat) (block : Octant) (p : Point) : Prop :=
  inHalf width block.1 p.1 ∧ inHalf width block.2.1 p.2.1 ∧
    inHalf width block.2.2 p.2.2

def distance (p q : Point) : Nat :=
  Nat.dist p.1 q.1 + Nat.dist p.2.1 q.2.1 + Nat.dist p.2.2 q.2.2

def axisCost (width : Nat) (u v : Bool) : Nat := if u = v then 0 else width

def blockCost (width : Nat) (u v : Octant) : Nat :=
  axisCost width u.1 v.1 + axisCost width u.2.1 v.2.1 + axisCost width u.2.2 v.2.2

private def nearest (width : Nat) (upper : Bool) (x : Nat) : Nat :=
  if upper then max x width else min x (width - 1)

private def corner (width : Nat) (upper : Bool) : Nat :=
  if upper then 2 * width - 1 else 0

private theorem nearest_bounds (width : Nat) (hw : 0 < width) (u v : Bool) (x : Nat)
    (hx : inHalf width u x) :
    inHalf width v (nearest width v x) ∧
      Nat.dist x (nearest width v x) ≤ axisCost width u v := by
  cases u <;> cases v <;> simp [inHalf, nearest, Nat.dist, axisCost] at hx ⊢ <;> omega

private theorem corner_mem (width : Nat) (hw : 0 < width) (u : Bool) :
    inHalf width u (corner width u) := by
  cases u <;> simp [inHalf, corner] <;> omega

private theorem corner_lower (width : Nat) (hw : 0 < width) (u v : Bool) (y : Nat)
    (hy : inHalf width v y) :
    axisCost width u v ≤ Nat.dist (corner width u) y := by
  cases u <;> cases v <;> simp [inHalf, corner, Nat.dist, axisCost] at hy ⊢ <;> omega

/-- For a union of full source blocks under Manhattan dilation, a target block is
entirely lit iff some source block has width times Hamming distance at most the radius. -/
private theorem all_reached_iff (width : Nat) (hw : 0 < width) (radius : Nat)
    (source : Octant → Prop) (u : Octant) :
    (∀ p, inBlock width u p →
      ∃ v, source v ∧ ∃ q, inBlock width v q ∧ distance p q ≤ radius) ↔
    ∃ v, source v ∧ blockCost width u v ≤ radius := by
  constructor
  · intro h
    let p : Point := (corner width u.1, corner width u.2.1, corner width u.2.2)
    obtain ⟨v, hv, q, hq, hdist⟩ := h p
      ⟨corner_mem width hw _, corner_mem width hw _, corner_mem width hw _⟩
    have h₁ := corner_lower width hw u.1 v.1 q.1 hq.1
    have h₂ := corner_lower width hw u.2.1 v.2.1 q.2.1 hq.2.1
    have h₃ := corner_lower width hw u.2.2 v.2.2 q.2.2 hq.2.2
    refine ⟨v, ?_, ?_⟩
    · exact hv
    · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) hdist
  · rintro ⟨v, hv, hcost⟩ p hp
    obtain ⟨hx, h₁⟩ := nearest_bounds width hw u.1 v.1 p.1 hp.1
    obtain ⟨hy, h₂⟩ := nearest_bounds width hw u.2.1 v.2.1 p.2.1 hp.2.1
    obtain ⟨hz, h₃⟩ := nearest_bounds width hw u.2.2 v.2.2 p.2.2 hp.2.2
    refine ⟨v, hv, (nearest width v.1 p.1, nearest width v.2.1 p.2.1,
      nearest width v.2.2 p.2.2), ⟨hx, hy, hz⟩, ?_⟩
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) hcost

def inside (width : Nat) (p : Point) : Prop :=
  p.1 < 2 * width ∧ p.2.1 < 2 * width ∧ p.2.2 < 2 * width

private theorem half_inside (width : Nat) (upper : Bool) (x : Nat) :
    inHalf width upper x → x < 2 * width := by
  cases upper <;> simp [inHalf] <;> omega

private theorem block_inside {width : Nat} {u : Octant} {p : Point}
    (hp : inBlock width u p) : inside width p :=
  ⟨half_inside width _ _ hp.1, half_inside width _ _ hp.2.1, half_inside width _ _ hp.2.2⟩

def inflate (width : Nat) (source : Octant → Prop) (p : Point) : Prop :=
  ∃ v, source v ∧ inBlock width v p

/-- Repeated closed-neighborhood dilation, retaining each lit voxel. -/
def reached (width : Nat) (source : Octant → Prop) : Nat → Point → Prop
  | 0, p => inflate width source p
  | n + 1, p => inside width p ∧ ∃ r, reached width source n r ∧ distance p r ≤ 1

private theorem distance_triangle (p q r : Point) :
    distance p r ≤ distance p q + distance q r := by
  have hx := Nat.dist.triangle_inequality p.1 q.1 r.1
  have hy := Nat.dist.triangle_inequality p.2.1 q.2.1 r.2.1
  have hz := Nat.dist.triangle_inequality p.2.2 q.2.2 r.2.2
  unfold distance
  omega

private def toward (x y : Nat) : Nat := if x < y then x + 1 else x - 1

private theorem toward_bounds (x y bound : Nat) (hx : x < bound) (hy : y < bound)
    (hne : x ≠ y) :
    toward x y < bound ∧ Nat.dist x (toward x y) = 1 ∧
      Nat.dist (toward x y) y + 1 = Nat.dist x y := by
  unfold toward Nat.dist
  split <;> omega

private theorem split_step (width n : Nat) (p q : Point)
    (hp : inside width p) (hq : inside width q) (h : distance p q ≤ n + 1) :
    ∃ r, inside width r ∧ distance p r ≤ 1 ∧ distance r q ≤ n := by
  by_cases hx : p.1 = q.1
  · by_cases hy : p.2.1 = q.2.1
    · by_cases hz : p.2.2 = q.2.2
      · refine ⟨p, hp, ?_, ?_⟩
        · simp [distance, Nat.dist]
        · simp [distance, Nat.dist, hx, hy, hz]
      · obtain ⟨hb, hs, hr⟩ := toward_bounds _ _ _ hp.2.2 hq.2.2 hz
        refine ⟨(p.1, p.2.1, toward p.2.2 q.2.2), ⟨hp.1, hp.2.1, hb⟩, ?_, ?_⟩
        · simp [distance, hs]
        · simp only [distance] at h ⊢
          omega
    · obtain ⟨hb, hs, hr⟩ := toward_bounds _ _ _ hp.2.1 hq.2.1 hy
      refine ⟨(p.1, toward p.2.1 q.2.1, p.2.2), ⟨hp.1, hb, hp.2.2⟩, ?_, ?_⟩
      · simp [distance, hs]
      · simp only [distance] at h ⊢
        omega
  · obtain ⟨hb, hs, hr⟩ := toward_bounds _ _ _ hp.1 hq.1 hx
    refine ⟨(toward p.1 q.1, p.2.1, p.2.2), ⟨hb, hp.2.1, hp.2.2⟩, ?_, ?_⟩
    · simp [distance, hs]
    · simp only [distance] at h ⊢
      omega

/-- A voxel in the bounded cube lights after `n` steps exactly when it is within
Manhattan distance `n` of an inflated source voxel. -/
private theorem reached_iff (width : Nat) (source : Octant → Prop) (n : Nat) (p : Point)
    (hp : inside width p) :
    reached width source n p ↔ ∃ q, inflate width source q ∧ distance p q ≤ n := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro h
      exact ⟨p, h, by simp [distance, Nat.dist]⟩
    · rintro ⟨q, hq, hd⟩
      simp only [distance, Nat.dist] at hd
      have hpq : p = q := by
        exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      subst q
      exact hq
  | succ n ih =>
    constructor
    · rintro ⟨_, r, hr, hpr⟩
      have hri : inside width r := by
        cases n with
        | zero =>
          obtain ⟨v, _, hv⟩ := hr
          exact block_inside hv
        | succ n => exact hr.1
      obtain ⟨q, hq, hrq⟩ := (ih r hri).mp hr
      exact ⟨q, hq, Nat.le_trans (distance_triangle p r q) (by omega)⟩
    · rintro ⟨q, ⟨v, hv, hq⟩, hd⟩
      obtain ⟨r, hr, hpstep, hrq⟩ := split_step width n p q hp (block_inside hq) hd
      exact ⟨hp, r, (ih r hr).mpr ⟨q, ⟨v, hv, hq⟩, hrq⟩, hpstep⟩

/-- Universal coarsening of the bounded dilation agrees with a block-cost threshold. -/
theorem coarsen_reached_iff (width : Nat) (hw : 0 < width) (source : Octant → Prop)
    (n : Nat) (u : Octant) :
    (∀ p, inBlock width u p → reached width source n p) ↔
      ∃ v, source v ∧ blockCost width u v ≤ n := by
  refine Iff.trans ?_ (all_reached_iff width hw n source u)
  constructor
  · intro h p hp
    obtain ⟨q, ⟨v, hv, hq⟩, hd⟩ := (reached_iff width source n p (block_inside hp)).mp (h p hp)
    exact ⟨v, hv, q, hq, hd⟩
  · intro h p hp
    obtain ⟨v, hv, q, hq, hd⟩ := h p hp
    exact (reached_iff width source n p (block_inside hp)).mpr ⟨q, ⟨v, hv, hq⟩, hd⟩

end OctantDilation
