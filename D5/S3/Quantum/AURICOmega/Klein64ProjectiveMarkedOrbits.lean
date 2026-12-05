/- GID: D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.projective_marked_orbit_count; instance=D5/S3/Quantum/AURICOmega/Klein64ProjectiveMarkedOrbits.certificate
   digest: Simultaneous conjugacy of native signed and projective marked Klein pairs. -/

import D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits

/-! The ordered vertical and horizontal gates act on real unit quaternions.
Normalization reduces their simultaneous conjugacy classes to verified finite
certificates on rational Hurwitz units. -/

namespace D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

open Klein64KleinLoopLifts
open private realify_injective realify_mul realify_neg product_closed class_symm class_trans
  from D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
open private b_eq a_eq conjugate_A conjugate_B
  from D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames

open Klein64MarkedOrbits (OrbitCertificate sameSign normalFormClasses)
open Klein64MarkedOrbits.SignedNormalForm (IsNative)
open Klein64MarkedOrbits.NativeFrame (Pair Allowed even odd)

open private SignedCertificate.conjLabel_spec SignedCertificate.invLabel_spec
  SignedCertificate.positive_spec SignedCertificate.project_eq_iff
  SignedNormalForm.inverse_val NativeFrame.native_one NativeFrame.native_inv
  NativeFrame.native_mul NativeFrame.inverse NativeFrame.compose
  from D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits


namespace ProjectiveCertificate
open Klein64MarkedOrbits.SignedCertificate (positive project invLabel conjLabel)
set_option maxRecDepth 8192
private abbrev Point := Fin 48
private def throats : Array Label := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9,
  9, 9, 10, 10, 10, 11, 11, 11
]
private def horizontals : Array Label := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 0, 1, 2, 3,
  0, 1, 2, 3, 0, 4, 11, 0, 5, 10, 0, 6, 9, 0, 7, 8, 0, 7, 8, 0,
  6, 9, 0, 5, 10, 0, 4, 11
]
private def coordinates : Array Point := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 0, 0, 0,
  0, 0, 0, 0, 16, 17, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 22, 23,
  0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 25, 0, 0, 0, 0, 0, 0, 26,
  27, 0, 0, 0, 0, 28, 0, 0, 0, 0, 29, 0, 30, 0, 0, 0, 0, 0, 31, 0,
  0, 32, 0, 0, 33, 0, 0, 0, 0, 0, 0, 34, 35, 0, 0, 0, 36, 0, 0, 0,
  0, 0, 0, 37, 38, 0, 0, 0, 39, 0, 0, 0, 0, 0, 40, 0, 0, 41, 0, 0,
  42, 0, 0, 0, 0, 43, 0, 0, 0, 0, 44, 0, 45, 0, 0, 0, 46, 0, 0, 0,
  0, 0, 0, 47
]

private def throat (p : Point) : Label := throats[p.val]!
private def horiz (p : Point) : Label := horizontals[p.val]!
private def coordinate (h u : Label) : Point := coordinates[12 * h.val + u.val]!
private def move (full flip : Bool) (a : Label) (p : Point) : Point :=
  coordinate (project (conjLabel a (positive (throat p)))) (project (conjLabel a
    (if full && flip then invLabel (positive (horiz p)) else positive (horiz p))))
private theorem valid : ∀ p : Point, sameSign (native (horiz p) * native (throat p))
    (native (throat p) * native (horiz p)) := by decide +kernel
private theorem complete : ∀ h u : Label, sameSign (native u * native h) (native h * native u) →
    throat (coordinate h u) = h ∧ horiz (coordinate h u) = u := by
  intro h; fin_cases h <;> decide +kernel
private theorem unique : ∀ p : Point, coordinate (throat p) (horiz p) = p := by decide +kernel
private def classCount (full : Bool) : ℕ := if full then 11 else 14
instance (full : Bool) : NeZero (classCount full) := ⟨by cases full <;> decide⟩
private def keysEven : Array Nat := #[
  0, 1, 1, 1, 2, 3, 3, 2, 3, 2, 2, 3, 4, 5, 6, 7, 4, 7, 5, 6,
  4, 6, 7, 5, 8, 9, 10, 11, 12, 13, 11, 12, 13, 8, 9, 10, 11, 13, 12, 8,
  10, 9, 8, 10, 9, 11, 13, 12
]
private def repsEven : Array Point := #[0, 1, 4, 5, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29]
private def framesEven : Array Label := #[
  0, 0, 5, 4, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 0, 0, 5, 5, 5, 5,
  4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2, 3, 3, 3, 3, 3, 3
]
private def flipsEven : Array Bool := #[
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false
]
private def keysFull : Array Nat := #[
  0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5, 6, 3, 6, 4, 5,
  3, 5, 6, 4, 7, 8, 8, 9, 10, 10, 9, 10, 10, 7, 8, 8, 9, 10, 10, 7,
  8, 8, 7, 8, 8, 9, 10, 10
]
private def repsFull : Array Point := #[0, 1, 4, 12, 13, 14, 15, 24, 25, 27, 28]
private def framesFull : Array Label := #[
  0, 0, 5, 4, 0, 3, 2, 1, 1, 2, 3, 0, 0, 0, 0, 0, 5, 5, 5, 5,
  4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
  2, 2, 3, 3, 3, 3, 3, 3
]
private def flipsFull : Array Bool := #[
  false, false, false, false, false, true, true, false, true, false, false, true, false, false,
  false, false, false, false, false, false,
  false, false, false, false, false, false, true, false, false, true, false, false, true, false,
  false, true, false, true, false, false,
  true, false, false, true, false, false, true, false
]

private def key (full : Bool) (p : Point) : Fin (classCount full) :=
  Fin.ofNat _ ((if full then keysFull else keysEven)[p.val]!)
private def rep (full : Bool) (k : Fin (classCount full)) : Point :=
  (if full then repsFull else repsEven)[k.val]!
private def frame (full : Bool) (p : Point) : Label :=
  (if full then framesFull else framesEven)[p.val]!
private def flip (full : Bool) (p : Point) : Bool := (if full then flipsFull else flipsEven)[p.val]!

private theorem key_rep : ∀ (full : Bool) (k : Fin (classCount full)), key full (rep full k) = k :=
  by decide +kernel
private theorem to_rep : ∀ (full : Bool) (p : Point),
    move full (flip full p) (frame full p) p = rep full (key full p) := by decide +kernel


private def targetLabel (full flip : Bool) (p : Point) : Klein64MarkedOrbits.SignedCertificate.H :=
  if full && flip then invLabel (positive (horiz p)) else positive (horiz p)

private abbrev RowValid (a : Label) := ∀ (full flip : Bool) (p : Point),
    throat (move full flip a p) = project (conjLabel a (positive (throat p))) ∧
    horiz (move full flip a p) = project (conjLabel a (targetLabel full flip p)) ∧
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

private theorem image_and_key (full flip : Bool) (a : Label) (p : Point) :
    throat (move full flip a p) = project (conjLabel a (positive (throat p))) ∧
    horiz (move full flip a p) = project (conjLabel a (targetLabel full flip p)) ∧
    key full (move full flip a p) = key full p := rows a full flip p

private def Frame (full : Bool) (p q : Point) : Prop :=
  ∃ (flip : Bool) (a : Label),
    let v := if full && flip then star (native (horiz p)) else native (horiz p)
    sameSign (native (throat q)) (native a * native (throat p) * star (native a)) ∧
      sameSign (native (horiz q)) (native a * v * star (native a))

private theorem frame_iff (full : Bool) (p q : Point) :
    Frame full p q ↔ ∃ f a, move full f a p = q := by
  unfold Frame
  apply exists_congr
  intro f
  apply exists_congr
  intro a
  dsimp only
  have hv : Klein64MarkedOrbits.SignedCertificate.signed (targetLabel full f p) =
      (if full && f then star (native (horiz p)) else native (horiz p)) := by
    unfold targetLabel
    split <;> simp [SignedCertificate.invLabel_spec, SignedCertificate.positive_spec]
  have ht := SignedCertificate.positive_spec (throat p)
  unfold sameSign
  rw [← hv, ← ht, ← SignedCertificate.conjLabel_spec, ← SignedCertificate.conjLabel_spec,
    ← SignedCertificate.project_eq_iff, ← SignedCertificate.project_eq_iff]
  have row := image_and_key full f a p
  rw [← row.1, ← row.2.1]
  constructor
  · rintro ⟨h, v⟩
    calc
      move full f a p = coordinate (throat (move full f a p)) (horiz (move full f a p)) :=
        (unique _).symm
      _ = coordinate (throat q) (horiz q) := by rw [h, v]
      _ = q := unique _
  · rintro rfl
    exact ⟨rfl, rfl⟩

private def act (full : Bool) (frame : Bool × Label) (p : Point) : Point :=
  move full frame.1 frame.2 p

/-- Verified witnesses for every projective normal form and its class key. -/
def certificate (full : Bool) :
    OrbitCertificate Point (Fin (classCount full)) (Bool × Label) (act full) where
  key := key full
  representative := rep full
  witness p := (flip full p, frame full p)
  invariant m p := (image_and_key full m.1 m.2 p).2.2
  reaches := to_rep full
  covers := key_rep full

private def classes (full : Bool)
    (c : OrbitCertificate Point (Fin (classCount full)) (Bool × Label) (act full)) : Quot (Frame full) ≃ Fin (classCount full) :=
  (c).classes _ fun p q => by
    rw [frame_iff]
    exact ⟨fun ⟨flip, frame, h⟩ => ⟨(flip, frame), h⟩,
      fun ⟨⟨flip, frame⟩, h⟩ => ⟨flip, frame, h⟩⟩

end ProjectiveCertificate

open ProjectiveCertificate (Point throat horiz)

namespace ProjectiveNormalForm
open ProjectiveCertificate (Point throat horiz)

/-- Equality up to the overall sign of an operator is independent projective
equality of its two quaternion factors. -/
private theorem sign_factors (a b c d : U) :
    (∃ s : Bool, (c = a ∧ liftSign s d = b) ∨ (c = -a ∧ liftSign s d = -b)) ↔
    SameClass c a ∧ SameClass d b := by
  constructor
  · rintro ⟨s, ⟨h, h'⟩|⟨h, h'⟩⟩ <;> cases s <;> simp_all [liftSign, SameClass]
    exact Or.inr (by rw [← h',neg_neg])
  · rintro ⟨h|h, h'|h'⟩
    · exact ⟨false, Or.inl ⟨h, h'⟩⟩
    · exact ⟨true, Or.inl ⟨h, by simp [liftSign, h']⟩⟩
    · exact ⟨true, Or.inr ⟨h, by simp [liftSign, h']⟩⟩
    · exact ⟨false, Or.inr ⟨h, h'⟩⟩

private lemma projA (a b c d : U) :
    (∃ s : Bool, A a b = A c (liftSign s d)) ↔ SameClass c a ∧ SameClass d b := by
  simp_rw [a_eq]
  exact sign_factors ..

private lemma projB (a b c d : U) :
    (∃ s : Bool, B a b = B c (liftSign s d)) ↔ SameClass c a ∧ SameClass d b := by
  simp_rw [b_eq]
  exact sign_factors ..

private lemma neg_right (a b : U) : SameClass a (-b) ↔ SameClass a b := by
  simp only [SameClass, neg_neg, or_comm]

private lemma inv_class (a b : U) : SameClass a⁻¹ b⁻¹ ↔ SameClass a b := by
  simp only [SameClass, ← inv_neg, inv_inj]

private lemma one_class (a b : U) : SameClass 1 (a * b⁻¹) ↔ SameClass b a := by
  have neg (x : U) : (1 : U) = -x ↔ x = -1 := by
    constructor <;> intro h
    · exact neg_injective (by rw [← h, neg_neg])
    · simp [h]
  simp only [SameClass, neg, eq_comm (a := (1 : U)), mul_inv_eq_iff_eq_mul, neg_one_mul, one_mul]
  constructor <;> rintro (h|h)
  · exact Or.inl h.symm
  · exact Or.inr (by simp [h])
  · exact Or.inl h.symm
  · exact Or.inr (by simp [h])

private noncomputable def vertical (p : Point) := unit (throat p)
private noncomputable def horizontal (p : Point) := unit (horiz p)

private def Changes (F G : U → U) (p q : Point) : Prop :=
  (∃ s : Bool, F ∘ A 1 (vertical p) ∘ G = A 1 (liftSign s (vertical q))) ∧
    (∃ s : Bool, F ∘ B (horizontal p) (horizontal p)⁻¹ ∘ G =
      B (horizontal q) (liftSign s (horizontal q)⁻¹))

private def Criterion (a h u h' u' : U) :=
  SameClass h' (a * h * a⁻¹) ∧ SameClass u' (a * u * a⁻¹)

private theorem even (a b h u h' u' : U) :
    ((∃ s : Bool, B a b ∘ A 1 h ∘ Binv a b = A 1 (liftSign s h')) ∧
      (∃ s : Bool, B a b ∘ B u u⁻¹ ∘ Binv a b = B u' (liftSign s u'⁻¹))) ↔
      SameClass b a ∧ Criterion a h u h' u' := by
  rw [conjugate_A, conjugate_B, projA, projB, mul_one, one_class]
  have rel : ∀ b, SameClass b a → (SameClass u'⁻¹ (b * u⁻¹ * b⁻¹) ↔ SameClass u' (a * u * a⁻¹)) := by
    intro b hb
    have e : b * u⁻¹ * b⁻¹ = (a * u * a⁻¹)⁻¹ := by
      rcases hb with rfl|rfl <;> simp [mul_assoc]
    rw [e, inv_class]
  by_cases hb : SameClass b a
  · rw [rel b hb]
    have th : SameClass h' (b * h * a⁻¹) ↔ SameClass h' (a * h * a⁻¹) := by
      rcases hb with rfl|rfl
      · rfl
      · simp only [neg_mul, neg_right]
    rw [th]
    unfold Criterion
    tauto
  · tauto

private theorem conjugate_odd_A (a b h : U) :
    A a b ∘ A 1 h ∘ Ainv a b = A (a * h * b⁻¹) (b * a⁻¹) := by
  funext q
  simp only [Function.comp_apply, A, Ainv]
  group

private theorem conjugate_odd_B (a b u : U) :
    A a b ∘ B u u⁻¹ ∘ Ainv a b = B (a * u⁻¹ * a⁻¹) (b * u * b⁻¹) := by
  funext q
  simp only [Function.comp_apply, A, Ainv, B]
  group

private theorem conj_class (a x y : U) (hc : SameClass x y) :
    SameClass (a * x * a⁻¹) (a * y * a⁻¹) := by
  rcases hc with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp)

private theorem odd (a b h u h' u' : U) (hc : SameClass (h * u) (u * h)) :
    ((∃ s : Bool, A a b ∘ A 1 h ∘ Ainv a b = A 1 (liftSign s h')) ∧
      (∃ s : Bool, A a b ∘ B u u⁻¹ ∘ Ainv a b = B u' (liftSign s u'⁻¹))) ↔
      SameClass b (a * h) ∧ Criterion a h u⁻¹ h' u' := by
  rw [conjugate_odd_A, conjugate_odd_B, projA, projB, one_class]
  constructor
  · rintro ⟨⟨hb, hh⟩,hu, _⟩
    refine ⟨hb, ?_, hu⟩
    rcases hb with rfl | rfl
    · exact hh
    · simpa only [neg_mul, neg_right] using hh
  · rintro ⟨hb, hh, hu⟩
    have hu' : SameClass u'⁻¹ (a * u * a⁻¹) := by
      have e := (inv_class _ _).mpr hu
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using e
    have c : SameClass (h * u * h⁻¹) u := by
      rcases hc with e|e
      · exact Or.inl (by rw [e]; group)
      · exact Or.inr (by rw [e, neg_mul]; congr 1; group)
    have cb := class_symm (conj_class a _ _ c)
    have eqn : (a * h) * u * (a * h)⁻¹ = a * (h * u * h⁻¹) * a⁻¹ := by group
    have v : SameClass u'⁻¹ ((a * h) * u * (a * h)⁻¹) := by
      rw [eqn]
      exact class_trans hu' cb
    refine ⟨⟨hb, ?_⟩,hu, ?_⟩
    · rcases hb with rfl | rfl
      · exact hh
      · simpa only [neg_mul, neg_right] using hh
    · rcases hb with rfl | rfl
      · exact v
      · simpa only [inv_neg, neg_mul, mul_neg, neg_neg] using v

private lemma compatible (p : Point) :
    SameClass (vertical p * horizontal p) (horizontal p * vertical p) := by
  apply class_symm
  rcases ProjectiveCertificate.valid p with hp|hn
  · exact Or.inl (Subtype.ext (by
      change realify _ * realify _ = realify _ * realify _
      rw [← realify_mul, ← realify_mul, hp]))
  · exact Or.inr (Subtype.ext (by
      change realify _ * realify _ = -(realify _ * realify _)
      rw [← realify_mul, ← realify_mul, ← realify_neg, hn]))

private theorem projective_even (a b : U) (p q : Point) :
    Changes (B a b) (Binv a b) p q ↔ SameClass b a ∧
      Criterion a (vertical p) (horizontal p) (vertical q) (horizontal q) := even ..

private theorem projective_odd (a b : U) (p q : Point) :
    Changes (A a b) (Ainv a b) p q ↔ SameClass b (a * vertical p) ∧
      Criterion a (vertical p) (horizontal p)⁻¹ (vertical q) (horizontal q) :=
  odd _ _ _ _ _ _ (compatible p)


/-- The same native frame conjugates both generators. Each output operator
has its own overall sign in the projective representation. -/
private def OperatorFrame (full : Bool) (p q : Point) : Prop :=
  ∃ a b : U, IsNative a ∧ IsNative b ∧ (Changes (B a b) (Binv a b) p q ∨
    full = true ∧ Changes (A a b) (Ainv a b) p q)

private theorem neg_criterion (a h u h' u' : U) :
    Criterion (-a) h u h' u' ↔ Criterion a h u h' u' := by
  simp only [Criterion, inv_neg, neg_mul, mul_neg, neg_neg]

private lemma rows (full : Bool) (p q : Point) : OperatorFrame full p q ↔
    ∃ (f : Bool) (k : Label), Criterion (unit k) (vertical p)
      (if full && f then (horizontal p)⁻¹ else horizontal p) (vertical q) (horizontal q) := by
  constructor
  · rintro ⟨a, b, ⟨k, hk⟩, _, h | ⟨rfl, h⟩⟩
    · refine ⟨false, k, ?_⟩
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have c := ((projective_even a b p q).mp h).2
      rcases hk with rfl | rfl
      · exact c
      · exact (neg_criterion ..).mp c
    · refine ⟨true, k, ?_⟩
      have c := ((projective_odd a b p q).mp h).2
      rcases hk with rfl | rfl
      · exact c
      · exact (neg_criterion ..).mp c
  · rintro ⟨f, k, c⟩
    by_cases hf : (full && f) = true
    · have hfull := (Bool.and_eq_true_iff.mp hf).1
      rw [ite_eq_left hf] at c
      exact ⟨unit k, unit k * vertical p, ⟨k, Or.inl rfl⟩,product_closed k (throat p),
        Or.inr ⟨hfull, (projective_odd ..).mpr ⟨Or.inl rfl, c⟩⟩⟩
    · rw [ite_eq_right hf] at c
      exact ⟨unit k, unit k, ⟨k, Or.inl rfl⟩,⟨k, Or.inl rfl⟩,
        Or.inl ((projective_even ..).mpr ⟨Or.inl rfl, c⟩)⟩

/-- Pass from projectively equal native real operators to the exact rational
Hamilton product criterion used by the finite quotient. -/
private theorem operatorFrame_iff (full : Bool) (p q : Point) :
    OperatorFrame full p q ↔ ProjectiveCertificate.Frame full p q := by
  rw [rows]
  unfold ProjectiveCertificate.Frame
  apply exists_congr
  intro f
  apply exists_congr
  intro k
  unfold Criterion horizontal vertical SameClass sameSign
  cases full <;> cases f <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      Subtype.ext_iff, Submonoid.coe_mul, SignedNormalForm.inverse_val,
      show ∀ l, (unit l).val = realify (native l) from fun _ => rfl,
      show ∀ x : U, (-x).val = -x.val from fun _ => rfl,
      ← realify_mul, ← realify_neg, realify_injective.eq_iff]

end ProjectiveNormalForm

namespace ProjectiveConjugacy

private def central : Equiv.Perm U where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg

private theorem central_sq : central * central = 1 :=
  Equiv.ext fun _ => neg_neg _

private def SameMap (x y : Equiv.Perm U) : Prop := x = y ∨ x = central * y

private theorem same_symm {x y : Equiv.Perm U} : SameMap x y → SameMap y x := by
  rintro (rfl|rfl)
  · exact Or.inl rfl
  · exact Or.inr (by rw [← mul_assoc, central_sq, one_mul])

private theorem same_trans {x y z : Equiv.Perm U} : SameMap x y → SameMap y z → SameMap x z := by
  rintro (rfl|rfl) (rfl|rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (by rw [← mul_assoc, central_sq, one_mul])

private lemma commutes {f : Bool} {g : Equiv.Perm U} (hg : Allowed f g) : g * central = central * g := by
  obtain ⟨a, b, _, _, rfl|⟨_, rfl⟩⟩ := hg
  · apply Equiv.ext; intro z
    change a * (-z) * b⁻¹ = -(a * z * b⁻¹)
    simp
  · apply Equiv.ext; intro z
    change a * (-z)⁻¹ * b⁻¹ = -(a * z⁻¹ * b⁻¹)
    simp

private theorem same_conj {f : Bool} {g p q : Equiv.Perm U} (hg : Allowed f g) :
    SameMap p q → SameMap (g * p * g⁻¹) (g * q * g⁻¹) := by
  rintro (rfl|rfl)
  · exact Or.inl rfl
  · exact Or.inr (by rw [← mul_assoc g central, commutes hg]; group)

private def Related (f : Bool) (p q : Pair) := ∃ g : Equiv.Perm U, Allowed f g ∧
  SameMap (g * p.1 * g⁻¹) q.1 ∧ SameMap (g * p.2 * g⁻¹) q.2

private theorem symm {f : Bool} {p q : Pair} : Related f p q → Related f q p := by
  rintro ⟨g, hg, h, k⟩
  have i := NativeFrame.inverse hg
  refine ⟨g⁻¹, i, ?_, ?_⟩
  · simpa [mul_assoc] using same_conj i (same_symm h)
  · simpa [mul_assoc] using same_conj i (same_symm k)

private theorem trans {f : Bool} {p q v : Pair} : Related f p q → Related f q v → Related f p v := by
  rintro ⟨g, hg, h, k⟩ ⟨t, ht, l, m⟩
  refine ⟨t * g, NativeFrame.compose ht hg, ?_, ?_⟩
  · simpa [mul_assoc] using same_trans (same_conj ht h) l
  · simpa [mul_assoc] using same_trans (same_conj ht k) m

private lemma neg_even (a b : U) : even a (-b) = central * even a b := by
  apply Equiv.ext; intro q; change a * q * (-b)⁻¹= -(a * q * b⁻¹); simp

private lemma neg_odd (a b : U) : odd a (-b) = central * odd a b := by
  apply Equiv.ext; intro q; change a * q⁻¹ * (-b)⁻¹= -(a * q⁻¹ * b⁻¹); simp

private theorem even_iff (g : Equiv.Perm U) (a b : U) :
    SameMap g (even a b) ↔ ∃ e : Bool, (g : U → U) = B a (liftSign e b) := by
  constructor
  · rintro (rfl|h)
    · exact ⟨false, rfl⟩
    · exact ⟨true, congrArg DFunLike.coe (h.trans (neg_even a b).symm)⟩
  · rintro ⟨e, h⟩
    cases e
    · exact Or.inl (Equiv.ext (congrFun h))
    · exact Or.inr ((Equiv.ext (f := g) (g := even a (-b)) (congrFun h)).trans (neg_even a b))

private theorem odd_iff (g : Equiv.Perm U) (a b : U) :
    SameMap g (odd a b) ↔ ∃ e : Bool, (g : U → U) = A a (liftSign e b) := by
  constructor
  · rintro (rfl|h)
    · exact ⟨false, rfl⟩
    · exact ⟨true, congrArg DFunLike.coe (h.trans (neg_odd a b).symm)⟩
  · rintro ⟨e, h⟩
    cases e
    · exact Or.inl (Equiv.ext (congrFun h))
    · exact Or.inr ((Equiv.ext (f := g) (g := odd a (-b)) (congrFun h)).trans (neg_odd a b))
end ProjectiveConjugacy

open ProjectiveConjugacy (SameMap Related)

namespace Projective
/-- A projective marking may have either *global* central sign on its Klein word.
Independent signs of the two generators are identified by the orbit relation. -/
private def NativePair (p : Pair) := ∃ x y u v : U, IsNative x ∧ IsNative y ∧ IsNative u ∧
  IsNative v ∧ p = (odd x y, even u v) ∧ ∃ s : Bool, ∀ t, loopWord x y u v t = liftSign s t
/-- Projective native solutions represented by ordered pairs of real gates. -/
private abbrev Solution := {p : Pair // NativePair p}
private noncomputable def normal (m : Point) : Pair :=
  (odd 1 (unit (throat m)),even (unit (horiz m)) (unit (horiz m))⁻¹)

private theorem normalized_relation (f : Bool) (m n : Point) :
    Related f (normal m) (normal n) ↔ ProjectiveNormalForm.OperatorFrame f m n := by
  constructor
  · rintro ⟨g, ⟨a, b, ha, hb, rfl|⟨hf, rfl⟩⟩,h, k⟩
    · exact ⟨a, b, ha, hb, Or.inl ⟨(ProjectiveConjugacy.odd_iff ..).mp h, (ProjectiveConjugacy.even_iff ..).mp k⟩⟩
    · exact ⟨a, b, ha, hb, Or.inr ⟨hf, (ProjectiveConjugacy.odd_iff ..).mp h, (ProjectiveConjugacy.even_iff ..).mp k⟩⟩
  · rintro ⟨a, b, ha, hb, ⟨h, k⟩|⟨hf, h, k⟩⟩
    · exact ⟨even a b, ⟨a, b, ha, hb, Or.inl rfl⟩,(ProjectiveConjugacy.odd_iff ..).mpr h, (ProjectiveConjugacy.even_iff ..).mpr k⟩
    · exact ⟨odd a b, ⟨a, b, ha, hb, Or.inr ⟨hf, rfl⟩⟩,(ProjectiveConjugacy.odd_iff ..).mpr h, (ProjectiveConjugacy.even_iff ..).mpr k⟩

private lemma compat (h u : Label) : SameClass (unit h * unit u) (unit u * unit h) ↔
    sameSign (native h * native u) (native u * native h) := by
  simp only [SameClass, sameSign, Subtype.ext_iff, Submonoid.coe_mul,
    show ∀ l, (unit l).val = realify (native l) from fun _ => rfl,
    show ∀ x : U, (-x).val = -x.val from fun _ => rfl, ← realify_mul, ← realify_neg, realify_injective.eq_iff]

private lemma commutator (h u : U) (e : Bool) :
    h * u * h⁻¹ * u⁻¹ = liftSign e 1 ↔ h * u = liftSign e (u * h) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  cases e <;> simp [liftSign]

private theorem normal_member (m : Point) : NativePair (normal m) := by
  let u := unit (horiz m)
  have hu : IsNative u := ⟨_, Or.inl rfl⟩
  refine ⟨1, unit (throat m),u, u⁻¹, NativeFrame.native_one, ⟨_, Or.inl rfl⟩,hu, NativeFrame.native_inv hu, rfl, ?_⟩
  have hh := class_symm ((compat ..).mpr (ProjectiveCertificate.valid m))
  obtain ⟨s, eqn⟩ : ∃ s : Bool, unit (throat m) * u = liftSign s (u * unit (throat m)) := by
    rcases hh with h|h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  refine ⟨s, (loop_iff ..).mpr ?_⟩
  simp only [one_mul, inv_one, mul_one]
  exact ⟨Or.inl trivial, (commutator ..).mpr eqn⟩

private noncomputable def embed (m : Point) : Solution := ⟨normal m, normal_member m⟩

private lemma same_mul {a b c d : U} (h : SameClass a b) (k : SameClass c d) : SameClass (a * c) (b * d) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [SameClass]
private lemma same_inv {a b : U} (h : SameClass a b) : SameClass a⁻¹ b⁻¹ := by
  rcases h with rfl|rfl <;> simp [SameClass]

private theorem encode (h u : U) (hn : IsNative h) (un : IsNative u) (hc : SameClass (h * u) (u * h)) :
    ∃ p : Point, SameClass (unit (throat p)) h ∧ SameClass (unit (horiz p)) u := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := un
  have tab := (compat j i).mp (class_trans (class_symm (same_mul hj hi)) (class_trans (class_symm hc) (same_mul hi hj)))
  obtain ⟨ht, hu⟩ := ProjectiveCertificate.complete i j tab
  exact ⟨ProjectiveCertificate.coordinate i j, by rw [ht]; exact class_symm hi, by rw [hu]; exact class_symm hj⟩

private theorem normalizes (f : Bool) (p : Solution) : ∃ m : Point, Related f p.val (normal m) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨x, y, u, v, hx, hy, hu, hv, rfl, s, word⟩ := hp
  obtain ⟨hw, he⟩ := (loop_iff s x y u v).mp word
  have hcom := (commutator ..).mp he
  obtain ⟨m, hm, um⟩ :=
    encode (x * y) u (NativeFrame.native_mul hx hy) hu (by cases s <;> first | exact Or.inl hcom | exact Or.inr hcom)
  refine ⟨m, even 1 x, ⟨1, x, NativeFrame.native_one, hx, Or.inl rfl⟩,(ProjectiveConjugacy.odd_iff ..).mpr ?_, (ProjectiveConjugacy.even_iff ..).mpr ?_⟩
  · change ∃ t : Bool, B 1 x ∘ A x y ∘ Binv 1 x = A 1 (liftSign t (unit (throat m)))
    rw [conjugate_A, ProjectiveNormalForm.projA]
    simpa only [one_mul, inv_one, mul_one, mul_inv_cancel] using (And.intro (show SameClass (1:U) 1 from Or.inl rfl) hm)
  · change ∃ t : Bool, B 1 x ∘ B u v ∘ Binv 1 x = B (unit (horiz m)) (liftSign t (unit (horiz m))⁻¹)
    rw [conjugate_B, ProjectiveNormalForm.projB]
    simp only [one_mul, inv_one, mul_one]
    exact ⟨um, class_trans (same_inv um) (class_symm hw)⟩

private def Rel (f : Bool) (p q : Solution) := Related f p.val q.val

private noncomputable def orbitEquiv (full : Bool) :
    Quot (Rel full) ≃ Fin (ProjectiveCertificate.classCount full) :=
  (normalFormClasses (r := Rel full) ProjectiveConjugacy.symm ProjectiveConjugacy.trans embed
    (fun m n => (normalized_relation full m n).trans
      (ProjectiveNormalForm.operatorFrame_iff full m n)) (normalizes full)).trans
    (ProjectiveCertificate.classes full (ProjectiveCertificate.certificate full))

end Projective

/-- Classes of projective native Klein solutions under simultaneous conjugation.
Each generator is identified with its own globally negated lift. -/
def ProjectiveOrbits (full : Bool) := Quot (Projective.Rel full)

/-- Cardinality of the projective orbit quotient for the chosen frame group. -/
noncomputable def projectiveOrbitCount (full : Bool) : ℕ := Nat.card (ProjectiveOrbits full)

/-- The native projective group has 14 marked orbits under even frames and 11
under all frames. -/
theorem projective_marked_orbit_count (full : Bool) :
    projectiveOrbitCount full = if full then 11 else 14 := by
  unfold projectiveOrbitCount ProjectiveOrbits
  rw [Nat.card_congr (Projective.orbitEquiv full)]
  cases full <;> simp [Nat.card_eq_fintype_card, ProjectiveCertificate.classCount]

end D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits
