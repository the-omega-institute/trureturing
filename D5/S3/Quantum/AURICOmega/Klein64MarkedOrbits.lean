/- GID: D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64MarkedOrbits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits.signed_marked_orbit_count; instance=D5/S3/Quantum/AURICOmega/Klein64MarkedOrbits.certificate
   digest: Simultaneous conjugacy of native signed and projective marked Klein pairs. -/

import D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-! The ordered vertical and horizontal gates act on real unit quaternions.
Normalization reduces their simultaneous conjugacy classes to verified finite
certificates on rational Hurwitz units. -/

namespace D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits

open Klein64KleinLoopLifts
open Klein64SignedNormalFrames (normal_even_iff normal_odd_iff)
open private realify_injective realify_mul realify_neg product_closed class_symm class_trans
  from D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
open private b_eq a_eq conjugate_A conjugate_B
  from D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames


/-- Equality up to the central quaternion sign. -/
def sameSign (x y : Quaternion ℚ) : Prop := x = y ∨ x = -y

instance (x y : Quaternion ℚ) : Decidable (sameSign x y) :=
  inferInstanceAs (Decidable (_ ∨ _))


/-- Finite orbit certificates record a class key, one representative per key,
and a move to that representative from each point. -/
structure OrbitCertificate (Point Key Move : Type) (act : Move → Point → Point) where
  key : Point → Key
  representative : Key → Point
  witness : Point → Move
  invariant : ∀ m p, key (act m p) = key p
  reaches : ∀ p, act (witness p) p = representative (key p)
  covers : ∀ k, key (representative k) = k

def OrbitCertificate.classes {P K M : Type} {act : M → P → P}
    (c : OrbitCertificate P K M act) (r : P → P → Prop)
    (moves : ∀ p q, r p q ↔ ∃ m, act m p = q) : Quot r ≃ K where
  toFun := Quot.lift c.key (by
    intro p q h
    obtain ⟨m, rfl⟩ := (moves p q).mp h
    exact (c.invariant m p).symm)
  invFun k := Quot.mk r (c.representative k)
  left_inv := fun q => Quot.inductionOn q fun p =>
    (Quot.sound ((moves p _).mpr ⟨c.witness p, c.reaches p⟩)).symm
  right_inv := c.covers

/-! Signs are retained in the throat, and in the marked horizontal operator.
The arrays record candidate frame changes and representatives. Each row is
checked against the Hamilton products before passing to the quotient. -/

namespace SignedCertificate
set_option maxRecDepth 8192
abbrev H := Fin 24
def signed (h : H) : Quaternion ℚ :=
  if h.val < 12 then native (Fin.ofNat 12 h.val) else -native (Fin.ofNat 12 h.val)
private def table : Array (Array H) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #[0, 1, 14, 15, 7, 6, 5, 4, 11, 10, 9, 8, 12, 13, 2, 3, 19, 18, 17, 16, 23, 22, 21, 20],
  #[0, 13, 2, 15, 9, 8, 11, 10, 5, 4, 7, 6, 12, 1, 14, 3, 21, 20, 23, 22, 17, 16, 19, 18],
  #[0, 13, 14, 3, 10, 11, 8, 9, 6, 7, 4, 5, 12, 1, 2, 15, 22, 23, 20, 21, 18, 19, 16, 17],
  #[0, 2, 3, 1, 4, 8, 5, 9, 6, 10, 7, 11, 12, 14, 15, 13, 16, 20, 17, 21, 18, 22, 19, 23],
  #[0, 15, 1, 14, 7, 5, 11, 9, 6, 4, 10, 8, 12, 3, 13, 2, 19, 17, 23, 21, 18, 16, 22, 20],
  #[0, 3, 13, 14, 10, 8, 6, 4, 11, 9, 7, 5, 12, 15, 1, 2, 22, 20, 18, 16, 23, 21, 19, 17],
  #[0, 14, 3, 13, 10, 6, 11, 7, 8, 4, 9, 5, 12, 2, 15, 1, 22, 18, 23, 19, 20, 16, 21, 17],
  #[0, 15, 13, 2, 9, 11, 5, 7, 8, 10, 4, 6, 12, 3, 1, 14, 21, 23, 17, 19, 20, 22, 16, 18],
  #[0, 14, 15, 1, 7, 11, 6, 10, 5, 9, 4, 8, 12, 2, 3, 13, 19, 23, 18, 22, 17, 21, 16, 20],
  #[0, 2, 15, 13, 9, 5, 8, 4, 11, 7, 10, 6, 12, 14, 3, 1, 21, 17, 20, 16, 23, 19, 22, 18],
  #[0, 3, 1, 2, 4, 6, 8, 10, 5, 7, 9, 11, 12, 15, 13, 14, 16, 18, 20, 22, 17, 19, 21, 23]
]
def conjLabel (a : Label) (h : H) : H := (table[a.val]!)[h.val]!
def project (h : H) : Label := Fin.ofNat 12 h.val
def positive (u : Label) : H := Fin.ofNat 24 u.val
private def stars : Array H := #[
  0, 13, 14, 15, 11, 10, 9, 8, 7, 6, 5, 4, 12, 1, 2, 3, 23, 22, 21, 20,
  19, 18, 17, 16
]
def invLabel (h : H) : H := stars[h.val]!

/- The entries compute exact signed conjugation by the public rational Hurwitz representatives. -/
set_option maxHeartbeats 6000000 in
private theorem conjLabel_spec (a : Label) (h : H) :
    signed (conjLabel a h) = native a * signed h * star (native a) := by
  fin_cases a <;> decide +revert +kernel

private theorem invLabel_spec : ∀ h : H, signed (invLabel h) = star (signed h) := by decide +kernel


private theorem positive_spec : ∀ u : Label, signed (positive u) = native u := by decide +kernel

private theorem signed_injective : Function.Injective signed := by
  change ∀ {i j : H}, signed i = signed j → i = j
  decide +kernel

set_option maxHeartbeats 4000000
private abbrev Point := Fin 84
private def throats : Array H := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4,
  4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11,
  11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 14, 14, 15, 15,
  16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22,
  22, 23, 23, 23
]
private def horizontals : Array Label := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 0, 2, 0, 3, 0, 4,
  11, 0, 5, 10, 0, 6, 9, 0, 7, 8, 0, 7, 8, 0, 6, 9, 0, 5, 10, 0,
  4, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 0, 2, 0, 3,
  0, 4, 11, 0, 5, 10, 0, 6, 9, 0, 7, 8, 0, 7, 8, 0, 6, 9, 0, 5,
  10, 0, 4, 11
]
private def coordinates : Array Point := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 17,
  0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 20,
  21, 0, 0, 0, 0, 22, 0, 0, 0, 0, 23, 0, 24, 0, 0, 0, 0, 0, 25, 0,
  0, 26, 0, 0, 27, 0, 0, 0, 0, 0, 0, 28, 29, 0, 0, 0, 30, 0, 0, 0,
  0, 0, 0, 31, 32, 0, 0, 0, 33, 0, 0, 0, 0, 0, 34, 0, 0, 35, 0, 0,
  36, 0, 0, 0, 0, 37, 0, 0, 0, 0, 38, 0, 39, 0, 0, 0, 40, 0, 0, 0,
  0, 0, 0, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 56, 0, 57, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  58, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 61, 0, 0, 0,
  0, 0, 0, 62, 63, 0, 0, 0, 0, 64, 0, 0, 0, 0, 65, 0, 66, 0, 0, 0,
  0, 0, 67, 0, 0, 68, 0, 0, 69, 0, 0, 0, 0, 0, 0, 70, 71, 0, 0, 0,
  72, 0, 0, 0, 0, 0, 0, 73, 74, 0, 0, 0, 75, 0, 0, 0, 0, 0, 76, 0,
  0, 77, 0, 0, 78, 0, 0, 0, 0, 79, 0, 0, 0, 0, 80, 0, 81, 0, 0, 0,
  82, 0, 0, 0, 0, 0, 0, 83
]

private def throat (p : Point) : H := throats[p.val]!
private def horiz (p : Point) : Label := horizontals[p.val]!
private def coordinate (h : H) (u : Label) : Point := coordinates[12 * h.val + u.val]!
private def move (full flip : Bool) (a : Label) (p : Point) : Point :=
  coordinate (conjLabel a (throat p)) (project (conjLabel a
    (if full && flip then invLabel (positive (horiz p)) else positive (horiz p))))

private theorem point_valid : ∀ p : Point, native (horiz p) * signed (throat p) =
    signed (throat p) * native (horiz p)  := by decide +kernel

private theorem point_complete : ∀ (h : H) (u : Label), native u * signed h = signed h * native u →
    throat (coordinate h u) = h ∧ horiz (coordinate h u) = u  := by
  intro h; fin_cases h <;> decide +kernel

private theorem point_unique : ∀ p : Point, coordinate (throat p) (horiz p) = p  :=
  by decide +kernel

private def classCount (full : Bool) : ℕ := if full then 16 else 22
private def keysEven : Array Nat := #[
  0, 1, 1, 1, 2, 3, 3, 2, 3, 2, 2, 3, 4, 5, 4, 5, 4, 5, 6, 7,
  8, 9, 10, 11, 9, 10, 11, 6, 7, 8, 9, 11, 10, 6, 8, 7, 6, 8, 7, 9,
  11, 10, 12, 13, 13, 13, 14, 15, 15, 14, 15, 14, 14, 15, 4, 5, 4, 5, 4, 5,
  16, 17, 18, 19, 20, 21, 19, 20, 21, 16, 17, 18, 19, 21, 20, 16, 18, 17, 16, 18,
  17, 19, 21, 20
]
private def representativesEven : Array Point := #[
  0, 1, 4, 5, 12, 13, 18, 19, 20, 21, 22, 23, 42, 43, 46, 47, 60, 61, 62, 63,
  64, 65
]
private def framesEven : Array Label := #[
  0, 0, 5, 4, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 5, 5, 4, 4, 0, 0,
  0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3,
  3, 3, 0, 0, 5, 4, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 6, 6, 7, 7,
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3,
  3, 3, 3, 3
]
private def flipsEven : Array Bool := #[
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false
]
private def keysFull : Array Nat := #[
  0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 3, 4, 3, 4, 5, 6,
  6, 7, 8, 8, 7, 8, 8, 5, 6, 6, 7, 8, 8, 5, 6, 6, 5, 6, 6, 7,
  8, 8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 3, 4, 3, 4, 3, 4,
  12, 13, 13, 14, 15, 15, 14, 15, 15, 12, 13, 13, 14, 15, 15, 12, 13, 13, 12, 13,
  13, 14, 15, 15
]
private def representativesFull : Array Point :=
  #[0, 1, 4, 12, 13, 18, 19, 21, 22, 42, 43, 46, 60, 61, 63, 64]
private def framesFull : Array Label := #[
  0, 0, 5, 4, 0, 3, 2, 1, 1, 2, 3, 0, 0, 0, 5, 5, 4, 4, 0, 0,
  0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3,
  3, 3, 0, 0, 5, 4, 0, 3, 2, 1, 1, 2, 3, 0, 2, 2, 6, 6, 7, 7,
  0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3,
  3, 3, 3, 3
]
private def flipsFull : Array Bool := #[
  false, false, false, false, false, true, true, false, true, false, false, true, false, false,
  false, false, false, false, false, false,
  true, false, false, true, false, false, true, false, false, true, false, true, false, false,
  true, false, false, true, false, false,
  true, false, false, false, false, false, false, true, true, false, true, false, false, true,
  false, false, false, false, false, false,
  false, false, true, false, false, true, false, false, true, false, false, true, false, true,
  false, false, true, false, false, true,
  false, false, true, false
]

instance (full : Bool) : NeZero (classCount full) := ⟨by cases full <;> decide⟩
private def key (full : Bool) (p : Point) : Fin (classCount full) :=
  Fin.ofNat _ ((if full then keysFull else keysEven)[p.val]!)
private def representative (full : Bool) (k : Fin (classCount full)) : Point :=
  (if full then representativesFull else representativesEven)[k.val]!
private def witnessFrame (full : Bool) (p : Point) : Label :=
  (if full then framesFull else framesEven)[p.val]!
private def witnessFlip (full : Bool) (p : Point) : Bool :=
  (if full then flipsFull else flipsEven)[p.val]!
/-- A frame transports both quaternion coordinates and preserves the class index. -/
private abbrev RowValid (a : Label) := ∀ (full flip : Bool) (p : Point),
    throat (move full flip a p) = conjLabel a (throat p) ∧
    horiz (move full flip a p) = project (conjLabel a
      (if full && flip then invLabel (positive (horiz p)) else positive (horiz p))) ∧
    key full (move full flip a p) = key full p

private theorem row0 : RowValid 0 := by decide +kernel
private theorem row1 : RowValid 1 := by decide +kernel
private theorem row2 : RowValid 2 := by decide +kernel
private theorem row3 : RowValid 3 := by decide +kernel
private theorem row4 : RowValid 4 := by decide +kernel
private theorem row5 : RowValid 5 := by decide +kernel
private theorem row6 : RowValid 6 := by decide +kernel
private theorem row7 : RowValid 7 := by decide +kernel
private theorem row8 : RowValid 8 := by decide +kernel
private theorem row9 : RowValid 9 := by decide +kernel
private theorem row10 : RowValid 10 := by decide +kernel
private theorem row11 : RowValid 11 := by decide +kernel

private theorem rows (a : Label) : RowValid a := by
  fin_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11

private theorem move_coordinates (full flip : Bool) (a : Label) (p : Point) :
    throat (move full flip a p) = conjLabel a (throat p) ∧
    horiz (move full flip a p) = project (conjLabel a
      (if full && flip then invLabel (positive (horiz p)) else positive (horiz p))) :=
  ⟨(rows a full flip p).1, (rows a full flip p).2.1⟩

private theorem key_invariant (full flip : Bool) (a : Label) (p : Point) :
    key full (move full flip a p) = key full p := (rows a full flip p).2.2
private theorem key_rep : ∀ (full : Bool) (k : Fin (classCount full)), key full (representative full k) = k := by
  decide +kernel

private theorem to_rep : ∀ (full : Bool) (p : Point),
    move full (witnessFlip full p) (witnessFrame full p) p = representative full (key full p) := by
  decide +kernel

/-- The horizontal sign is part of the marked operator. Frame conjugation preserves it. -/
private def NativeMove (full : Bool) (p q : Point × Bool) : Prop :=
  ∃ (flip : Bool) (a : Label), move full flip a p.1 = q.1 ∧ p.2 = q.2

private theorem project_eq_iff : ∀ (h : H) (u : Label), u = project h ↔
    native u = signed h ∨ native u = -(signed h) := by decide +kernel

/-- Simultaneous conjugation of a signed normalized throat and a projective commuting
horizontal rotor. Odd frames allow inversion, and every frame preserves the horizontal sign. -/
private def QuaternionMove (full : Bool) (p q : Point × Bool) : Prop :=
  ∃ (flip : Bool) (a : Label),
    let v := if full && flip then star (native (horiz p.1)) else native (horiz p.1)
    let w := native a * v * star (native a)
    signed (throat q.1) = native a * signed (throat p.1) * star (native a) ∧
    (native (horiz q.1) = w ∨ native (horiz q.1) = -w) ∧ p.2 = q.2

private theorem move_iff_quaternion (full : Bool) (p q : Point × Bool) :
    NativeMove full p q ↔ QuaternionMove full p q := by
  unfold NativeMove QuaternionMove
  apply exists_congr
  intro flip
  apply exists_congr
  intro a
  dsimp only
  let u := if full && flip then invLabel (positive (horiz p.1)) else positive (horiz p.1)
  have hv : signed u = (if full && flip then star (native (horiz p.1)) else native (horiz p.1)) := by
    dsimp [u]; split <;> simp [positive_spec, invLabel_spec]
  rw [← hv, ← conjLabel_spec, ← conjLabel_spec, ← project_eq_iff]
  have row := move_coordinates full flip a p.1
  change throat (move full flip a p.1) = conjLabel a (throat p.1) ∧
      horiz (move full flip a p.1) = project (conjLabel a u) at row
  rw [←row.1, ←row.2, signed_injective.eq_iff]
  constructor
  · rintro ⟨h, s⟩
    exact ⟨congrArg throat h.symm, congrArg horiz h.symm, s⟩
  · rintro ⟨h, v, s⟩
    refine ⟨?_, s⟩
    calc
      move full flip a p.1 = coordinate (throat (move full flip a p.1)) (horiz (move full flip a p.1)) :=
        (point_unique _).symm
      _ = coordinate (throat q.1) (horiz q.1) := by rw [h, v]
      _ = q.1 := point_unique _

private def act (full : Bool) (frame : Bool × Label) (p : Point × Bool) : Point × Bool :=
  (move full frame.1 frame.2 p.1, p.2)

/-- Verified witnesses for every signed normal form and its class key. -/
def certificate (full : Bool) :
    OrbitCertificate (Point × Bool) (Fin (classCount full) × Bool) (Bool × Label) (act full) where
  key p := (key full p.1, p.2)
  representative k := (representative full k.1, k.2)
  witness p := (witnessFlip full p.1, witnessFrame full p.1)
  invariant m p := Prod.ext (key_invariant full m.1 m.2 p.1) rfl
  reaches p := Prod.ext (to_rep full p.1) rfl
  covers k := Prod.ext (key_rep full k.1) rfl

private def classes (full : Bool)
    (c : OrbitCertificate (Point × Bool) (Fin (classCount full) × Bool) (Bool × Label) (act full)) : Quot (QuaternionMove full) ≃ Fin (classCount full) × Bool :=
  (c).classes _ fun p q => by
    rw [← move_iff_quaternion]
    constructor
    · rintro ⟨flip, frame, hp, hs⟩
      exact ⟨(flip, frame), Prod.ext hp hs⟩
    · rintro ⟨⟨flip, frame⟩, h⟩
      exact ⟨flip, frame, congrArg Prod.fst h, (show (act full (flip, frame) p).2 = q.2 from congrArg Prod.snd h)⟩

end SignedCertificate

namespace SignedNormalForm
open SignedCertificate (Point throat horiz signed)
private abbrev Marking := Point × Bool

private noncomputable def throatUnit (p : Point) : U :=
  if (throat p).val < 12 then unit (SignedCertificate.project (throat p))
  else -unit (SignedCertificate.project (throat p))

private lemma throat_val (p : Point) : (throatUnit p).val = realify (signed (throat p)) := by
  unfold throatUnit signed
  split
  · rfl
  · rw [realify_neg]; rfl

private lemma commutes (p : Point) : Commute (throatUnit p) (unit (horiz p)) := by
  apply Subtype.ext
  change (throatUnit p).val * realify _ = realify _ * (throatUnit p).val
  rw [throat_val, ← realify_mul, ← realify_mul, SignedCertificate.point_valid]

private lemma realify_star (q : Quaternion ℚ) : realify (star q) = star (realify q) := by
  ext <;> simp [realify]

private lemma inverse_val (a : Label) : (unit a)⁻¹.val = realify (star (native a)) := by
  rw [realify_star]
  rfl

/-- Both coordinates of a native even or odd frame are signed Hurwitz representatives. -/
def IsNative (a : U) : Prop := ∃ l : Label, SameClass a (unit l)

private lemma product_native (a : Label) (p : Point) : IsNative (unit a * throatUnit p) := by
  obtain ⟨k, hk⟩ := product_closed a (SignedCertificate.project (throat p))
  refine ⟨k, ?_⟩
  unfold throatUnit
  split
  · exact hk
  · rcases hk with h|h
    · exact Or.inr (by rw [mul_neg, h])
    · exact Or.inl (by rw [mul_neg, h, neg_neg])

private def Changes (F G : U → U) (p q : Marking) : Prop :=
  (F ∘ A 1 (throatUnit p.1) ∘ G = A 1 (throatUnit q.1)) ∧
  (F ∘ B (unit (horiz p.1)) (liftSign p.2 (unit (horiz p.1))⁻¹) ∘ G =
    B (unit (horiz q.1)) (liftSign q.2 (unit (horiz q.1))⁻¹))

/-- Simultaneous conjugacy of the two real operators defining a normalized marked pair. -/
private def OperatorFrame (full : Bool) (p q : Marking) : Prop :=
  ∃ a b : U, IsNative a ∧ IsNative b ∧
    (Changes (B a b) (Binv a b) p q ∨
      full = true ∧ Changes (A a b) (Ainv a b) p q)

private def coordinateCondition (flip : Bool) (a : U) (p q : Marking) : Prop :=
  throatUnit q.1 = a * throatUnit p.1 * a⁻¹ ∧
  SameClass (unit (horiz q.1))
    (a * (if flip then (unit (horiz p.1))⁻¹ else unit (horiz p.1)) * a⁻¹) ∧ q.2 = p.2

private lemma even_iff (a b : U) (p q : Marking) :
    Changes (B a b) (Binv a b) p q ↔ (b = a ∨ b= -a) ∧ coordinateCondition false a p q :=
  normal_even_iff ..

private lemma odd_iff (a b : U) (p q : Marking) :
    Changes (A a b) (Ainv a b) p q ↔
      (b * (throatUnit p.1)⁻¹ = a ∨ b * (throatUnit p.1)⁻¹ = -a) ∧
        coordinateCondition true a p q :=
  normal_odd_iff _ _ _ _ _ _ _ _ (commutes _)

private lemma neg_frame (flip : Bool) (a : U) (p q : Marking) :
    coordinateCondition flip (-a) p q ↔ coordinateCondition flip a p q := by
  simp only [coordinateCondition, inv_neg, neg_mul, mul_neg, neg_neg]

private lemma native_iff (full : Bool) (p q : Marking) :
    OperatorFrame full p q ↔ ∃ (f : Bool) (a : Label), coordinateCondition (full && f) (unit a) p q := by
  constructor
  · rintro ⟨a, b, ⟨l, hl⟩,_, he|⟨rfl, ho⟩⟩
    · refine ⟨false, l, ?_⟩
      rw [Bool.and_false]
      have c := ((even_iff a b p q).mp he).2
      rcases hl with rfl|rfl
      · exact c
      · exact (neg_frame ..).mp c
    · refine ⟨true, l, ?_⟩
      have c := ((odd_iff a b p q).mp ho).2
      rcases hl with rfl|rfl
      · exact c
      · exact (neg_frame ..).mp c
  · rintro ⟨f, l, c⟩
    by_cases hf : (full && f) = true
    · have hfull : full = true := (Bool.and_eq_true_iff.mp hf).1
      rw [hf] at c
      refine ⟨unit l, unit l * throatUnit p.1, ⟨l, Or.inl rfl⟩,product_native l p.1,
        Or.inr ⟨hfull, (odd_iff ..).mpr ⟨Or.inl ?_, c⟩⟩⟩
      group
    · have hfalse : (full && f) = false := Bool.eq_false_iff.mpr hf
      rw [hfalse] at c
      exact ⟨unit l, unit l, ⟨l, Or.inl rfl⟩,⟨l, Or.inl rfl⟩,Or.inl ((even_iff ..).mpr ⟨Or.inl rfl, c⟩)⟩

private lemma quaternion_iff (a : Label) (f : Bool) (p q : Marking) :
    coordinateCondition f (unit a) p q ↔
    (signed (throat q.1) = native a * signed (throat p.1) * star (native a) ∧
      sameSign (native (horiz q.1))
        (native a * (if f then star (native (horiz p.1)) else native (horiz p.1)) * star (native a)) ∧
      p.2 = q.2) := by
  unfold coordinateCondition SameClass sameSign
  cases f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Subtype.ext_iff, Submonoid.coe_mul, throat_val,
      inverse_val, show ∀ l, (unit l).val = realify (native l) from fun _ => rfl,
      show ∀ x : U, (-x).val = -x.val from fun _ => rfl, ← realify_mul, ← realify_neg, realify_injective.eq_iff]
  all_goals tauto

private theorem operatorFrame_iff (full : Bool) (p q : Marking) :
    OperatorFrame full p q ↔ SignedCertificate.QuaternionMove full p q := by
  rw [native_iff]
  unfold SignedCertificate.QuaternionMove
  exact exists_congr fun f => exists_congr fun a => quaternion_iff a _ p q

end SignedNormalForm

open SignedNormalForm (IsNative)

namespace NativeFrame
private lemma negative_native {x : U} (hx : IsNative x) : IsNative (-x) := by
  obtain ⟨k, h|h⟩ := hx
  · exact ⟨k, Or.inr (by rw [h])⟩
  · exact ⟨k, Or.inl (by rw [h, neg_neg])⟩

private theorem native_one : IsNative 1 := by
  refine ⟨0, Or.inl ?_⟩
  apply Subtype.ext
  change 1 = realify (native 0)
  have h : native 0 = 1 := by decide +kernel
  rw [h]
  ext <;> simp [realify]

private theorem native_mul {x y : U} (hx : IsNative x) (hy : IsNative y) : IsNative (x * y) := by
  obtain ⟨i, rfl|rfl⟩ := hx <;> obtain ⟨j, rfl|rfl⟩ := hy
  · exact product_closed _ _
  · simpa only [mul_neg] using negative_native (product_closed i j)
  · simpa only [neg_mul] using negative_native (product_closed i j)
  · simp only [neg_mul, mul_neg, neg_neg]; exact product_closed i j

private theorem native_inv {x : U} (hx : IsNative x) : IsNative x⁻¹ := by
  have base (l : Label) : IsNative (unit l)⁻¹ := by
    have tab : ∀ k : Label, ∃ j : Label, star (native k) = native j ∨ star (native k) = -native j := by decide +kernel
    obtain ⟨j, h|h⟩ := tab l
    · exact ⟨j, Or.inl (Subtype.ext (by rw [SignedNormalForm.inverse_val, h]; rfl))⟩
    · exact ⟨j, Or.inr (Subtype.ext (by rw [SignedNormalForm.inverse_val, h, realify_neg]; rfl))⟩
  obtain ⟨i, rfl|rfl⟩ := hx
  · exact base _
  · simpa only [inv_neg] using negative_native (base i)

def even (a b : U) : Equiv.Perm U where
  toFun := B a b
  invFun := Binv a b
  left_inv x := by simp only [B, Binv]; group
  right_inv x := by simp only [B, Binv]; group

def odd (a b : U) : Equiv.Perm U where
  toFun := A a b
  invFun := Ainv a b
  left_inv x := by simp only [A, Ainv]; group
  right_inv x := by simp only [A, Ainv]; group

def Allowed (full : Bool) (e : Equiv.Perm U) : Prop :=
  ∃ a b, IsNative a ∧ IsNative b ∧ (e = even a b ∨ full = true ∧ e = odd a b)

private theorem compose {f : Bool} {g k : Equiv.Perm U} (hg : Allowed f g) (hk : Allowed f k) : Allowed f (g * k) := by
  obtain ⟨a, b, ha, hb, rfl|⟨hf, rfl⟩⟩ := hg <;> obtain ⟨c, d, hc, hd, rfl|⟨hf',rfl⟩⟩ := hk
  · exact ⟨a * c, b * d, native_mul ha hc, native_mul hb hd, Or.inl (by
    apply Equiv.ext
    intro x
    change a * (c * x * d⁻¹) * b⁻¹ = (a * c) * x * (b * d)⁻¹
    group)⟩
  · exact ⟨a * c, b * d, native_mul ha hc, native_mul hb hd, Or.inr ⟨hf',by apply Equiv.ext; intro x; change a * (c * x⁻¹ * d⁻¹) * b⁻¹ = (a * c) * x⁻¹ * (b * d)⁻¹; group⟩⟩
  · exact ⟨a * d, b * c, native_mul ha hd, native_mul hb hc, Or.inr ⟨hf, by apply Equiv.ext; intro x; change a * (c * x * d⁻¹)⁻¹ * b⁻¹ = (a * d) * x⁻¹ * (b * c)⁻¹; group⟩⟩
  · exact ⟨a * d, b * c, native_mul ha hd, native_mul hb hc, Or.inl (by
    apply Equiv.ext
    intro x
    change a * (c * x⁻¹ * d⁻¹)⁻¹ * b⁻¹ = (a * d) * x * (b * c)⁻¹
    group)⟩

private theorem inverse {f : Bool} {g : Equiv.Perm U} (hg : Allowed f g) : Allowed f g⁻¹ := by
  obtain ⟨a, b, ha, hb, rfl|⟨hf, rfl⟩⟩ := hg
  · exact ⟨a⁻¹, b⁻¹, native_inv ha, native_inv hb, Or.inl (by
    apply Equiv.ext
    intro x
    change a⁻¹ * x * b = a⁻¹ * x * (b⁻¹)⁻¹
    group)⟩
  · exact ⟨b⁻¹, a⁻¹, native_inv hb, native_inv ha, Or.inr ⟨hf, by apply Equiv.ext; intro x; change b⁻¹ * x⁻¹ * a = b⁻¹ * x⁻¹ * (a⁻¹)⁻¹; group⟩⟩

abbrev Pair := Equiv.Perm U × Equiv.Perm U

private def Conjugate (f : Bool) (p q : Pair) : Prop :=
  ∃ g : Equiv.Perm U, Allowed f g ∧ g * p.1 * g⁻¹ = q.1 ∧ g * p.2 * g⁻¹ = q.2

private theorem symm {f : Bool} {p q : Pair} : Conjugate f p q → Conjugate f q p := by
  rintro ⟨g, hg, h, k⟩
  exact ⟨g⁻¹, inverse hg, by rw [← h]; group, by rw [← k]; group⟩

private theorem trans {f : Bool} {p q v : Pair} : Conjugate f p q → Conjugate f q v → Conjugate f p v := by
  rintro ⟨g, hg, h, k⟩ ⟨t, ht, l, m⟩
  exact ⟨t * g, compose ht hg, by rw [← l, ← h]; group, by rw [← m, ← k]; group⟩

end NativeFrame

/-- A relation-reflecting family meeting every orbit induces an equivalence
between the normal-form classes and the classes of all solutions. -/
noncomputable def normalFormClasses {P N : Type} {r : P → P → Prop} {s : N → N → Prop}
    (symm : ∀ {a b}, r a b → r b a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (embed : N → P) (reflect : ∀ m n, r (embed m) (embed n) ↔ s m n)
    (normalizes : ∀ p, ∃ m, r p (embed m)) : Quot r ≃ Quot s := by
  let pick (p : P) := Classical.choose (normalizes p)
  have reaches (p : P) : r p (embed (pick p)) := Classical.choose_spec (normalizes p)
  exact {
    toFun := Quot.lift (fun p => Quot.mk s (pick p)) fun p q h =>
      Quot.sound ((reflect _ _).mp (trans (symm (reaches p)) (trans h (reaches q))))
    invFun := Quot.lift (fun m => Quot.mk r (embed m)) fun m n h =>
      Quot.sound ((reflect m n).mpr h)
    left_inv := fun q => Quot.inductionOn q fun p => (Quot.sound (reaches p)).symm
    right_inv := fun q => Quot.inductionOn q fun m =>
      (Quot.sound ((reflect _ _).mp (reaches (embed m)))).symm }


open NativeFrame (Pair Allowed even odd Conjugate)
open SignedNormalForm (Marking throatUnit IsNative)

namespace Signed
/-- All signed native operator pairs satisfying the Klein loop relation before
any frame has been chosen. The existential factors are independent of the
identity of a marking, which is an ordered pair of actual permutations. -/
private def NativePair (p : Pair) := ∃ x y u v : U, IsNative x ∧ IsNative y ∧
  IsNative u ∧ IsNative v ∧ p = (odd x y, even u v) ∧ ∀ t, loopWord x y u v t = t

/-- Signed native solutions as ordered pairs of real gate permutations. -/
private abbrev Solution := {q : Pair // NativePair q}

private noncomputable def normal (m : Marking) : Pair :=
  (odd 1 (throatUnit m.1),even (unit (SignedCertificate.horiz m.1)) (liftSign m.2 (unit (SignedCertificate.horiz m.1))⁻¹))

private theorem perm_eq {e f : Equiv.Perm U} : e = f ↔ (e : U → U) = (f : U → U) :=
  ⟨congrArg DFunLike.coe, fun h => Equiv.ext (congrFun h)⟩

private theorem normalized_relation (f : Bool) (m n : Marking) :
    Conjugate f (normal m) (normal n) ↔ SignedNormalForm.OperatorFrame f m n := by
  constructor
  · rintro ⟨g, ⟨a, b, ha, hb, rfl|⟨hf, rfl⟩⟩,h, k⟩
    · exact ⟨a, b, ha, hb, Or.inl ⟨perm_eq.mp h, perm_eq.mp k⟩⟩
    · exact ⟨a, b, ha, hb, Or.inr ⟨hf, perm_eq.mp h, perm_eq.mp k⟩⟩
  · rintro ⟨a, b, ha, hb, ⟨h, k⟩|⟨hf, h, k⟩⟩
    · exact ⟨even a b, ⟨a, b, ha, hb, Or.inl rfl⟩,perm_eq.mpr h, perm_eq.mpr k⟩
    · exact ⟨odd a b, ⟨a, b, ha, hb, Or.inr ⟨hf, rfl⟩⟩,perm_eq.mpr h, perm_eq.mpr k⟩

private theorem native_sign {q : U} (hq : IsNative q) (s : Bool) : IsNative (liftSign s q) := by
  rcases hq with ⟨k, h|h⟩ <;> cases s
  · exact ⟨k, Or.inl h⟩
  · exact ⟨k, Or.inr (by simp [liftSign, h])⟩
  · exact ⟨k, Or.inr h⟩
  · exact ⟨k, Or.inl (by simp [liftSign, h])⟩

private theorem normal_member (m : Marking) : NativePair (normal m) := by
  let h := throatUnit m.1
  let u := unit (SignedCertificate.horiz m.1)
  have hh : IsNative h := by
    refine ⟨SignedCertificate.project (SignedCertificate.throat m.1),?_⟩
    unfold h throatUnit
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hu : IsNative u := ⟨_, Or.inl rfl⟩
  refine ⟨1, h, u, liftSign m.2 u⁻¹, NativeFrame.native_one, hh, hu,
    native_sign (NativeFrame.native_inv hu) _, rfl, ?_⟩
  have kl := loop_iff false 1 h u (liftSign m.2 u⁻¹)
  simp only [one_mul, inv_one, mul_one] at kl
  apply kl.mpr
  refine ⟨?_, ?_⟩
  · cases m.2 <;> first | exact Or.inl rfl | exact Or.inr rfl
  · change h * u * h⁻¹ * u⁻¹ = 1
    have e : h * u = u * h := (SignedNormalForm.commutes m.1).eq
    rw [e]
    group

private noncomputable def embed (m : Marking) : Solution := ⟨normal m, normal_member m⟩

private theorem encodeUnit (h : U) (hn : IsNative h) :
    ∃ i : SignedCertificate.H, h.val = realify (SignedCertificate.signed i) := by
  obtain ⟨k, hk|hk⟩ := hn
  · exact ⟨SignedCertificate.positive k, by rw [SignedCertificate.positive_spec, hk]; rfl⟩
  · have tab : ∀ l : Label, ∃ i : SignedCertificate.H, SignedCertificate.signed i = -native l :=
    by decide +kernel
    obtain ⟨i, hi⟩ := tab k
    exact ⟨i, by rw [hi, realify_neg, hk]; rfl⟩

private theorem encode (h u : U) (hn : IsNative h) (un : IsNative u) (hc : Commute h u) :
    ∃ p : SignedCertificate.Point, throatUnit p = h ∧ SameClass u (unit (SignedCertificate.horiz p)) := by
  obtain ⟨i, hi⟩ := encodeUnit h hn
  obtain ⟨j, hj⟩ := un
  have hh : Commute h (unit j) := by
    rcases hj with rfl|rfl
    · exact hc
    · simpa only [Commute, SemiconjBy, mul_neg, neg_mul, neg_inj] using hc
  have e := congrArg Subtype.val hh.eq.symm
  change realify (native j) * h.val = h.val * realify (native j) at e
  rw [hi, ← realify_mul, ← realify_mul, realify_injective.eq_iff] at e
  obtain ⟨h1, h2⟩ := SignedCertificate.point_complete i j e
  exact ⟨SignedCertificate.coordinate i j, Subtype.ext (by rw [SignedNormalForm.throat_val, h1, hi]),by rwa [h2]⟩

/-- An actual allowed frame takes every arbitrary marked solution to an
enumerated commuting normal representative. -/
private theorem normalizes (f : Bool) (p : Solution) : ∃ m : Marking, Conjugate f p.val (normal m) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨x, y, u, v, hx, hy, hu, hv, rfl, word⟩ := hp
  obtain ⟨horizontal, throat⟩ := (loop_iff false x y u v).mp word
  have comm : Commute (x * y) u := by
    change (x * y) * u = u * (x * y)
    change (x * y) * u * (x * y)⁻¹ * u⁻¹ = 1 at throat
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at throat
  obtain ⟨s, rightFactor⟩ : ∃ s : Bool, x * v * x⁻¹ = liftSign s u⁻¹ := by
    rcases horizontal with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨t, ht, ut⟩ := encode (x * y) u (NativeFrame.native_mul hx hy) hu comm
  refine ⟨(t, s),even 1 x, ⟨1, x, NativeFrame.native_one, hx, Or.inl rfl⟩,perm_eq.mpr ?_, perm_eq.mpr ?_⟩
  · change B 1 x ∘ A x y ∘ Binv 1 x = A 1 (throatUnit t)
    simp [conjugate_A, ht]
  · change B 1 x ∘ B u v ∘ Binv 1 x = B (unit (SignedCertificate.horiz t)) (liftSign s (unit (SignedCertificate.horiz t))⁻¹)
    rw [conjugate_B, one_mul, inv_one, mul_one, rightFactor]
    rcases ut with h | h
    · rw [h]
    · funext z
      cases s <;> simp [h, B, liftSign]

private def Rel (f : Bool) (p q : Solution) := Conjugate f p.val q.val

private noncomputable def orbitEquiv (full : Bool) :
    Quot (Rel full) ≃ Fin (SignedCertificate.classCount full) × Bool :=
  (normalFormClasses (r := Rel full) NativeFrame.symm NativeFrame.trans embed
    (fun m n => (normalized_relation full m n).trans
      (SignedNormalForm.operatorFrame_iff full m n)) (normalizes full)).trans
    (SignedCertificate.classes full (SignedCertificate.certificate full))

end Signed

/-- Classes of signed native Klein solutions under simultaneous conjugation.
With `full = false` the frame is orientation-preserving. With `full = true`
either orientation is allowed. -/
def SignedOrbits (full : Bool) := Quot (Signed.Rel full)

/-- Cardinality of the signed orbit quotient for the chosen frame group. -/
noncomputable def signedOrbitCount (full : Bool) : ℕ := Nat.card (SignedOrbits full)

/-- The native signed group has 44 marked orbits under even frames and 32
under all frames. -/
theorem signed_marked_orbit_count (full : Bool) :
    signedOrbitCount full = if full then 32 else 44 := by
  unfold signedOrbitCount SignedOrbits
  rw [Nat.card_congr (Signed.orbitEquiv full)]
  cases full <;> simp [Nat.card_eq_fintype_card, SignedCertificate.classCount]


end D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
