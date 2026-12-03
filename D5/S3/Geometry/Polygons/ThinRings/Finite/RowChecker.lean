/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RowChecker
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RowChecker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Exact clipping and sound neighborhood counts for halfplane rows. -/

module

import Lean.Elab.Tactic.Omega
import Init.Data.List.Perm
import Init.Data.List.Nat.Range

/-! Exact clipping and sound neighborhood counts for halfplane rows. -/

namespace MehrdadSixBases

public abbrev Point := Int × Int

public structure Halfplane where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq

def Interval.Holds (i : Interval) (x : Int) : Prop := i.lo ≤ x ∧ x ≤ i.hi

instance (i : Interval) (x : Int) : Decidable (i.Holds x) :=
  inferInstanceAs (Decidable (i.lo ≤ x ∧ x ≤ i.hi))

def Interval.empty : Interval := ⟨1, 0⟩

def Interval.length (i : Interval) : Nat := (i.hi - i.lo + 1).toNat

def Interval.points (i : Interval) : List Int :=
  (List.range i.length).map fun (j : Nat) => i.lo + (j : Int)

theorem Interval.mem_points (i : Interval) (x : Int) : x ∈ i.points ↔ i.Holds x := by
  simp only [points, List.mem_map, List.mem_range, length, Holds]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(x - i.lo).toNat, by omega, by omega⟩

theorem Interval.length_points (i : Interval) : i.points.length = i.length := by
  simp [points]

private theorem points_sorted (i : Interval) : i.points.Pairwise (· < ·) := by
  rw [Interval.points, List.pairwise_map]
  apply List.Pairwise.imp (R := (· < ·)) _ List.pairwise_lt_range
  intro a b h
  omega

private theorem sorted_ext {as bs : List Int} (ha : as.Pairwise (· < ·))
    (hb : bs.Pairwise (· < ·)) (h : ∀ z, z ∈ as ↔ z ∈ bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => exact False.elim ((h b).mpr (by simp) |> List.not_mem_nil)
  | cons a as ih =>
    cases bs with
    | nil => exact False.elim ((h a).mp (by simp) |> List.not_mem_nil)
    | cons b bs =>
      have hab : a = b := by
        have h₁ := (h a).mp (by simp)
        have h₂ := (h b).mpr (by simp)
        rcases List.mem_cons.mp h₁ with he | ht
        · exact he
        · rcases List.mem_cons.mp h₂ with he | ht'
          · exact he.symm
          · have hlt := (List.pairwise_cons.mp hb).1 a ht
            have hgt := (List.pairwise_cons.mp ha).1 b ht'
            omega
      subst b
      have hmem {l : List Int} (hl : (a :: l).Pairwise (· < ·)) {z : Int}
          (hz : z ∈ l) : z ≠ a := by
        have ht := (List.pairwise_cons.mp hl).1 z hz
        omega
      apply congrArg (List.cons a)
      apply ih (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      intro z
      constructor
      · intro hz
        have ht := (h z).mp (List.mem_cons_of_mem a hz)
        exact (List.mem_cons.mp ht).resolve_left (hmem ha hz)
      · intro hz
        have ht := (h z).mpr (List.mem_cons_of_mem a hz)
        exact (List.mem_cons.mp ht).resolve_left (hmem hb hz)

def Interval.inter (i j : Interval) : Interval := ⟨max i.lo j.lo, min i.hi j.hi⟩

theorem Interval.inter_iff (i j : Interval) (x : Int) :
    (i.inter j).Holds x ↔ i.Holds x ∧ j.Holds x := by
  unfold Interval.inter Interval.Holds
  dsimp
  omega

theorem Interval.filter_points (i j : Interval) :
    i.points.filter (fun x => decide (j.Holds x)) = (i.inter j).points := by
  apply sorted_ext ((points_sorted i).filter _) (points_sorted _)
  intro x
  simp [Interval.mem_points, Interval.inter_iff]

def Halfplane.Holds (h : Halfplane) (p : Point) : Prop :=
  h.a * p.1 + h.b * p.2 ≤ h.c

instance (h : Halfplane) (p : Point) : Decidable (h.Holds p) :=
  inferInstanceAs (Decidable (h.a * p.1 + h.b * p.2 ≤ h.c))

def boxSupport (a k : Int) : Int := if 0 ≤ a then a * k else -(a * k)

def Halfplane.erode (h : Halfplane) (k : Int) : Halfplane :=
  ⟨h.a, h.b, h.c - boxSupport h.a k - boxSupport h.b k⟩

def window (n : Nat) (x : Int) : Interval := ⟨x - n, x + n⟩

public def InBox (n : Nat) (p q : Point) : Prop :=
  (window n p.1).Holds q.1 ∧ (window n p.2).Holds q.2

public def Poly (hs : List Halfplane) (p : Point) : Prop :=
  ∀ h ∈ hs, h.Holds p

def Inner (hs : List Halfplane) (k : Nat) (p : Point) : Prop :=
  ∀ h ∈ hs, (h.erode k).Holds p

def Shell (hs : List Halfplane) (n : Nat) (p : Point) : Prop :=
  Poly hs p ∧ ¬ Inner hs (n + 1) p

/-- The extreme corner argument of MehrdadCheck.erosion_iff. -/
theorem erode_iff (h : Halfplane) (k : Nat) (p : Point) :
    (h.erode k).Holds p ↔ ∀ q, InBox k p q → h.Holds q := by
  let e (a : Int) : Int := if 0 ≤ a then k else -(k : Int)
  have ebox (a : Int) : -(k : Int) ≤ e a ∧ e a ≤ k := by
    unfold e
    split <;> omega
  have attain (a : Int) : a * e a = boxSupport a k := by
    unfold e boxSupport
    split <;> simp_all [Int.mul_neg]
  have bound (a z : Int) (hl : -(k : Int) ≤ z) (hr : z ≤ k) :
      a * z ≤ boxSupport a k := by
    unfold boxSupport
    split
    next ha => exact Int.mul_le_mul_of_nonneg_left hr ha
    next ha =>
      simpa [Int.mul_neg] using
        Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) hl
  constructor
  · intro hp q hq
    simp only [InBox, window, Interval.Holds] at hq
    have hx := bound h.a (q.1 - p.1) (by omega) (by omega)
    have hy := bound h.b (q.2 - p.2) (by omega) (by omega)
    simp only [Int.mul_sub] at hx hy
    simp only [Halfplane.Holds, Halfplane.erode] at hp ⊢
    omega
  · intro hp
    have hx := ebox h.a
    have hy := ebox h.b
    have hm : InBox k p (p.1 + e h.a, p.2 + e h.b) := by
      simp only [InBox, window, Interval.Holds]
      omega
    have hh := hp _ hm
    simp only [Halfplane.Holds, Halfplane.erode, Int.mul_add, attain] at hh ⊢
    omega

theorem inner_iff (hs : List Halfplane) (k : Nat) (p : Point) :
    Inner hs k p ↔ ∀ q, InBox k p q → Poly hs q := by
  refine ⟨fun hp q hq h hh => (erode_iff h k p).mp (hp h hh) q hq, ?_⟩
  exact fun hp h hh => (erode_iff h k p).mpr fun q hq => hp q hq h hh

theorem inner_subset (hs : List Halfplane) (k : Nat) (p : Point) :
    Inner hs k p → Poly hs p := by
  intro hp
  apply (inner_iff hs k p).mp hp p
  simp only [InBox, window, Interval.Holds]
  omega

/-- Intersect a horizontal interval with one of the halfplanes. -/
def clip (i : Interval) (y : Int) (h : Halfplane) : Interval :=
  let r := h.c - h.b * y
  if 0 < h.a then ⟨i.lo, min i.hi (r / h.a)⟩
  else if h.a < 0 then ⟨max i.lo (-(r / -h.a)), i.hi⟩
  else if r < 0 then Interval.empty else i

/-- Both endpoint divisions are the signed formulas from MehrdadCheck. -/
theorem clip_iff (i : Interval) (y x : Int) (h : Halfplane) :
    (clip i y h).Holds x ↔ i.Holds x ∧ h.Holds (x, y) := by
  unfold clip
  change (if 0 < h.a then _ else _ : Interval).Holds x ↔
    i.Holds x ∧ h.a * x + h.b * y ≤ h.c
  have rearrange : h.a * x + h.b * y ≤ h.c ↔ h.a * x ≤ h.c - h.b * y := by
    omega
  rw [rearrange]
  split
  next ha =>
    have hu : h.a * x ≤ h.c - h.b * y ↔ x ≤ (h.c - h.b * y) / h.a := by
      simpa [Int.mul_comm] using (Int.le_ediv_iff_mul_le (a := x) (b := h.c - h.b * y) ha).symm
    simp only [Interval.Holds, hu]
    omega
  next ha =>
    split
    next hb =>
      have hl : h.a * x ≤ h.c - h.b * y ↔ -((h.c - h.b * y) / -h.a) ≤ x := by
        calc
          h.a * x ≤ h.c - h.b * y ↔ (-x) * (-h.a) ≤ h.c - h.b * y := by
            simp [Int.mul_neg, Int.mul_comm]
          _ ↔ -x ≤ (h.c - h.b * y) / -h.a :=
            (Int.le_ediv_iff_mul_le (by omega : 0 < -h.a)).symm
          _ ↔ _ := by omega
      simp only [Interval.Holds, hl]
      omega
    next hb =>
      have hz : h.a = 0 := by omega
      simp only [hz, Int.zero_mul]
      split <;> simp only [Interval.empty, Interval.Holds] <;> omega

def clipped (hs : List Halfplane) (k : Nat) (y : Int) (i : Interval) : Interval :=
  hs.foldl (fun acc h => clip acc y (h.erode k)) i

theorem clipped_iff (hs : List Halfplane) (k : Nat) (y x : Int) (i : Interval) :
    (clipped hs k y i).Holds x ↔ i.Holds x ∧ Inner hs k (x, y) := by
  induction hs generalizing i with
  | nil => simp [clipped, Inner]
  | cons h hs ih =>
    change (clipped hs k y (clip i y (h.erode k))).Holds x ↔ _
    rw [ih, clip_iff]
    simp only [Inner, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem inner_zero (hs : List Halfplane) (p : Point) :
    Inner hs 0 p ↔ Poly hs p := by
  simp [Inner, Poly, Halfplane.erode, Halfplane.Holds, boxSupport]

abbrev Row := Interval × Interval

def calcRow (hs : List Halfplane) (n w : Nat) (y : Int) : Row :=
  (clipped hs 0 y ⟨0, w⟩, clipped hs (n + 1) y ⟨0, w⟩)

def RowsCorrect (hs : List Halfplane) (n : Nat) (rows : Int → Row) : Prop :=
  ∀ x y : Int,
    ((rows y).1.Holds x ↔ Poly hs (x, y)) ∧
    ((rows y).2.Holds x ↔ Inner hs (n + 1) (x, y))

def rowCount (n : Nat) (x : Int) (row : Row) : Nat :=
  ((window n x).inter row.1).length - ((window n x).inter row.2).length

def neighborhoodCount (n : Nat) (rows : Int → Row) (p : Point) : Nat :=
  ((window n p.2).points.map fun y => rowCount n p.1 (rows y)).sum

def inErosion (hs : List Halfplane) (k : Nat) (p : Point) : Bool :=
  hs.all fun h => decide ((h.erode k).Holds p)

theorem inErosion_iff (hs : List Halfplane) (k : Nat) (p : Point) :
    inErosion hs k p = true ↔ Inner hs k p := by
  simp [inErosion, List.all_eq_true, Inner]

def inShell (hs : List Halfplane) (n : Nat) (p : Point) : Bool :=
  inErosion hs 0 p && !(inErosion hs (n + 1) p)

theorem inShell_iff (hs : List Halfplane) (n : Nat) (p : Point) :
    inShell hs n p = true ↔ Shell hs n p := by
  simp [inShell, Shell, Bool.eq_false_iff, inErosion_iff, inner_zero]

def shellNeighbors (hs : List Halfplane) (n : Nat) (p : Point) : List Point :=
  (window n p.2).points.flatMap fun y =>
    ((window n p.1).points.filter (fun x => inShell hs n (x, y))).map fun x => (x, y)

theorem mem_shellNeighbors {hs : List Halfplane} {n : Nat} {p q : Point} :
    q ∈ shellNeighbors hs n p ↔ InBox n p q ∧ Shell hs n q := by
  obtain ⟨x, y⟩ := q
  simp only [shellNeighbors, List.mem_flatMap, List.mem_map, List.mem_filter,
    Interval.mem_points, inShell_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, u, ⟨hu, hp⟩, rfl, rfl⟩
    exact ⟨⟨hu, hv⟩, hp⟩
  · rintro ⟨⟨hx, hy⟩, hp⟩
    exact ⟨y, hy, x, ⟨hx, hp⟩, rfl, rfl⟩

theorem shellNeighbors_nodup (hs : List Halfplane) (n : Nat) (p : Point) :
    (shellNeighbors hs n p).Nodup := by
  unfold shellNeighbors List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro y _
    rw [List.pairwise_map]
    exact ((points_sorted _).filter _).imp fun h hEq =>
      (Int.ne_of_lt h) (congrArg Prod.fst hEq)
  · apply (points_sorted _).imp
    intro a b hab q hq r hr hEq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
    exact (Int.ne_of_lt hab) (congrArg Prod.snd hEq)

/-- The shell for any hull specified by its lattice membership predicate. -/
public def LatticeShell (K : Point → Prop) (n : Nat) (p : Point) : Prop :=
  K p ∧ ¬ (∀ q, InBox (n + 1) p q → K q)

theorem shell_iff_latticeShell {hs : List Halfplane} {K : Point → Prop}
    (hK : ∀ p, K p ↔ Poly hs p) (n : Nat) (p : Point) :
    LatticeShell K n p ↔ Shell hs n p := by
  simp only [LatticeShell, Shell, hK, inner_iff]

private theorem interval_shell_count (w outer inner : Interval)
    (hsub : ∀ x, inner.Holds x → outer.Holds x) :
    (w.points.filter (fun x => decide (outer.Holds x) && !decide (inner.Holds x))).length =
      (w.inter outer).length - (w.inter inner).length := by
  have hf : (w.points.filter (fun x => decide (outer.Holds x))).filter
      (fun x => decide (inner.Holds x)) = w.points.filter (fun x => decide (inner.Holds x)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : inner.Holds x
    · simp [hx, hsub x hx]
    · simp [hx]
  have hh : (w.points.filter (fun x => decide (outer.Holds x))).countP
      (fun x => decide (inner.Holds x)) +
      (w.points.filter (fun x => decide (outer.Holds x))).countP
      (fun x => !decide (inner.Holds x)) =
        (w.points.filter (fun x => decide (outer.Holds x))).length :=
    (List.length_eq_countP_add_countP _).symm
  simp only [List.countP_eq_length_filter] at hh
  rw [hf, List.filter_filter] at hh
  rw [w.filter_points inner, w.filter_points outer, Interval.length_points,
    Interval.length_points] at hh
  simp only [Bool.and_comm] at hh ⊢
  omega

theorem neighborhoodCount_eq {hs : List Halfplane} {n : Nat} {rows : Int → Row}
    (hr : RowsCorrect hs n rows) (p : Point) :
    neighborhoodCount n rows p = (shellNeighbors hs n p).length := by
  simp only [neighborhoodCount, shellNeighbors, List.length_flatMap, List.length_map]
  congr 1
  apply List.map_congr_left
  intro y _
  unfold rowCount
  rw [← interval_shell_count _ _ _
    (fun x hx => (hr x y).1.mpr (inner_subset _ _ _ ((hr x y).2.mp hx)))]
  congr 1
  apply List.filter_congr
  intro x _
  have hh : inShell hs n (x,y) = true ↔
      (rows y).1.Holds x ∧ ¬ (rows y).2.Holds x := by
    rw [inShell_iff, Shell, (hr x y).1, (hr x y).2]
  cases he : inShell hs n (x,y) <;> simp_all

public def threshold (n : Nat) : Nat := 2 * n * n + 2 * n + 1

def checkRow (n : Nat) (rows : Int → Row) (y : Int) : Bool :=
  (rows y).1.points.all fun x =>
    decide ((rows y).2.Holds x) || decide (threshold n ≤ neighborhoodCount n rows (x, y))

theorem checkRow_sound {hs : List Halfplane} {n : Nat} {rows : Int → Row}
    (hr : RowsCorrect hs n rows) {x y : Int} (hc : checkRow n rows y = true)
    (hp : Shell hs n (x,y)) :
    threshold n ≤ (shellNeighbors hs n (x,y)).length := by
  rw [← neighborhoodCount_eq hr]
  have ho := (hr x y).1.mpr hp.1
  have hi : ¬ (rows y).2.Holds x := fun h => hp.2 ((hr x y).2.mp h)
  have h := List.all_eq_true.mp hc x ((Interval.mem_points _ _).mpr ho)
  simpa [hi] using h

/-- Primitive directions in the positive-first-coordinate convention. -/
def directions (n : Nat) : List Point :=
  (List.range (n + 1)).flatMap fun a =>
    (List.range (2 * n + 1)).filterMap fun (j : Nat) =>
      let b := (j : Int) - (n : Int)
      if (a > 0 || b > 0) && Nat.gcd a b.natAbs == 1 then some ((a : Int), b) else none

theorem mem_directions (n : Nat) (a b : Int) :
    (a, b) ∈ directions n ↔
      (0 ≤ a ∧ a ≤ n) ∧ (-(n : Int) ≤ b ∧ b ≤ n) ∧
      (0 < a ∨ 0 < b) ∧ a.natAbs.gcd b.natAbs = 1 := by
  simp only [directions, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    split at he
    next h =>
      have he' := Option.some.inj he
      cases he'
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨by omega, by omega, by omega, h.2⟩
    next _ => contradiction
  · rintro ⟨⟨ha, han⟩, ⟨hb, hbn⟩, hp, hg⟩
    refine ⟨a.toNat, by omega, (b + n).toNat, by omega, ?_⟩
    have hx : (a.toNat : Int) = a := by omega
    have hy : ((b + n).toNat : Int) - n = b := by omega
    have hab : a.natAbs = a.toNat := by omega
    simp only [hab] at hg
    have hh : (0 < a.toNat ∨ 0 < b) ∧ a.toNat.gcd b.natAbs = 1 := ⟨by omega, hg⟩
    have hc : ((decide (a.toNat > 0) || decide (b > 0)) && (a.toNat.gcd b.natAbs == 1)) = true := by
      simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using hh
    rw [hy, ite_eq_left hc, hx]

def generator (n : Nat) (p : Point) : Point :=
  let copies := Int.ofNat (n / max p.1.natAbs p.2.natAbs)
  (copies * p.1, copies * p.2)

def generators (n : Nat) : List Point := (directions n).map (generator n)

def dot (u v : Point) : Int := u.1 * v.1 + u.2 * v.2

def translation (gs : List Point) : Point :=
  (- (gs.map fun v => min 0 v.1).sum, - (gs.map fun v => min 0 v.2).sum)

def support (gs : List Point) (u : Point) : Int :=
  dot u (translation gs) + (gs.map fun v => max 0 (dot u v)).sum

def boundingFacets (w : Nat) : List Halfplane :=
  [⟨-1, 0, 0⟩, ⟨1, 0, w⟩, ⟨0, -1, 0⟩, ⟨0, 1, w⟩]

def facetPair (gs : List Point) : Point → List Halfplane
  | (a, b) => [⟨-b, a, support gs (-b, a)⟩, ⟨b, -a, support gs (b, -a)⟩]

public def facets (n w : Nat) : List Halfplane :=
  (directions n).flatMap (facetPair (generators n)) ++ boundingFacets w

theorem facet_bounds {n w : Nat} {x y : Int} (h : Poly (facets n w) (x, y)) :
    (Interval.mk 0 w).Holds x ∧ (Interval.mk 0 w).Holds y := by
  have h₁ := h ⟨-1, 0, 0⟩ (List.mem_append_right _ (by simp [boundingFacets]))
  have h₂ := h ⟨1, 0, w⟩ (List.mem_append_right _ (by simp [boundingFacets]))
  have h₃ := h ⟨0, -1, 0⟩ (List.mem_append_right _ (by simp [boundingFacets]))
  have h₄ := h ⟨0, 1, w⟩ (List.mem_append_right _ (by simp [boundingFacets]))
  simp only [Halfplane.Holds, Int.zero_mul, Int.one_mul,
    Int.neg_mul, Int.add_zero, Int.zero_add] at h₁ h₂ h₃ h₄
  change (0 ≤ x ∧ x ≤ w) ∧ (0 ≤ y ∧ y ≤ w)
  exact ⟨⟨by omega, h₂⟩, ⟨by omega, h₄⟩⟩

def emptyRow : Row := (Interval.empty, Interval.empty)

/-- Four columns of inclusive interval endpoints, stored as base-1024 digits.
Each digit stores its signed endpoint plus 512. Every decoded row is replayed. -/
structure PackedRows where
  outerLo : Nat
  outerHi : Nat
  innerLo : Nat
  innerHi : Nat

def decodeEndpoint (column row : Nat) : Int :=
  ((column / 1024 ^ row % 1024 : Nat) : Int) - 512

def tableRow (w : Nat) (table : PackedRows) (y : Int) : Row :=
  if 0 ≤ y ∧ y ≤ w then
    let j := y.toNat
    (⟨decodeEndpoint table.outerLo j, decodeEndpoint table.outerHi j⟩,
      ⟨decodeEndpoint table.innerLo j, decodeEndpoint table.innerHi j⟩)
  else emptyRow

def checkRowsWith (hs : List Halfplane) (n w : Nat) (table : PackedRows)
    (start size : Nat) : Bool :=
  (List.range' start size).all fun y => decide (tableRow w table y = calcRow hs n w y)

def checkRows (n w : Nat) (table : PackedRows) (start size : Nat) : Bool :=
  checkRowsWith (facets n w) n w table start size

def checkCounts (n w : Nat) (table : PackedRows) (start size : Nat) : Bool :=
  (List.range' start size).all fun y => checkRow n (tableRow w table) y

theorem rowsCorrect_of_table {n w : Nat} {table : PackedRows}
    (hm : ∀ j : Nat, j ≤ w → tableRow w table j = calcRow (facets n w) n w j) :
    RowsCorrect (facets n w) n (tableRow w table) := by
  intro x y
  by_cases hy : (Interval.mk 0 w).Holds y
  · change 0 ≤ y ∧ y ≤ w at hy
    obtain ⟨hl, hu⟩ := hy
    have hc := hm y.toNat (by omega)
    have hcast : (y.toNat : Int) = y := by omega
    rw [hcast] at hc
    rw [hc]
    unfold calcRow
    change ((clipped _ _ _ _).Holds x ↔ _) ∧ ((clipped _ _ _ _).Holds x ↔ _)
    rw [clipped_iff, clipped_iff, inner_zero]
    exact ⟨⟨And.right, fun h => ⟨(facet_bounds h).1, h⟩⟩,
      ⟨And.right, fun h => ⟨(facet_bounds (inner_subset _ _ _ h)).1, h⟩⟩⟩
  · have ht : tableRow w table y = emptyRow := by
      unfold tableRow
      change ¬ (0 ≤ y ∧ y ≤ w) at hy
      simp [hy]
    rw [ht]
    simp only [emptyRow, Interval.empty, Interval.Holds]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · intro hp
      exact False.elim (hy (facet_bounds hp).2)
    · intro hp
      exact False.elim (hy (facet_bounds (inner_subset _ _ _ hp)).2)

def BaseBound (n w : Nat) : Prop :=
  ∀ p : Point, Shell (facets n w) n p →
    threshold n ≤ (shellNeighbors (facets n w) n p).length

theorem baseBound_of_table {n w : Nat} {table : PackedRows}
    (hm : ∀ j : Nat, j ≤ w → tableRow w table j = calcRow (facets n w) n w j)
    (hc : ∀ j : Nat, j ≤ w → checkRow n (tableRow w table) j = true) : BaseBound n w := by
  rintro ⟨x, y⟩ hp
  have hb := (facet_bounds hp.1).2
  change 0 ≤ y ∧ y ≤ w at hb
  obtain ⟨hl, hu⟩ := hb
  have hh := hc y.toNat (by omega)
  have hcast : (y.toNat : Int) = y := by omega
  rw [hcast] at hh
  exact checkRow_sound (rowsCorrect_of_table hm) hh hp

theorem checkRows_at {n w : Nat} {table : PackedRows} {start size j : Nat}
    (h : checkRows n w table start size = true) (hl : start ≤ j) (hr : j < start + size) :
    tableRow w table j = calcRow (facets n w) n w j :=
  of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range'.mpr ⟨j - start, by omega, by omega⟩))

theorem checkCounts_at {n w : Nat} {table : PackedRows} {start size j : Nat}
    (h : checkCounts n w table start size = true) (hl : start ≤ j) (hr : j < start + size) :
    checkRow n (tableRow w table) j = true :=
  List.all_eq_true.mp h j (List.mem_range'.mpr ⟨j - start, by omega, by omega⟩)

private def OnRows (P : Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ j : Nat, lo ≤ j → j < hi → P j

private theorem cover {P : Nat → Prop} {lo mid hi : Nat}
    (left : OnRows P lo mid) (right : OnRows P mid hi) : OnRows P lo hi := by
  intro j hlo hhi
  if h : j < mid then exact left j hlo h else exact right j (by omega) hhi

end MehrdadSixBases
