/- GID: D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/PlaneSigns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The nullity integer counts sign agreements and nonassociating basis triples. -/

/-
admission_basis: escape-witness
Agree, partner: definitions.  Consumers: `card_sign_agreement`, `partner_involution` and the modules
  TwoTermRank, SingularValues and ZeroDivisors.
partner_involution: bind-only, cancellation of exclusive or.  Consumers: TwoTermRank,
  SingularValues, ZeroDivisors.
sign_cases: content, by induction on the level.  Consumers: TwoTermRank, SingularValues,
  ZeroDivisors.
card_sign_agreement: content.  escape_witness: for independent residues `i, j` the sign comparison
  of opposite halves is the negation of the lower one outside `{0, i, j, i xor j}` and fails on
  these four indices.  This gives the recursion `2^n - 4 - 2 nu` for the count.
nu_eq_ncard_associator: content.  escape_witness: the associator sign of `e i, e k, e j` is the
  negated sign comparison for the pair `i, 2^m + j` at the index `k`.
Direct frozen dependencies: `sign` of D5.S3.Algebra.CayleyDicksonLeftRank and `index_xor` of
  D5.S3.Algebra.CayleyDicksonCrossHalfRank.
-/

import D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
import D5.S3.Algebra.CayleyDicksonNullity.PairNullity
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Data.Set.Card

/-!
# Sign comparison on coordinate planes

Fix distinct indices `a, b < 2^n`.  Left multiplication by `e a` and by `e b` carries the coordinate
plane spanned by `e k` and `e (k xor a xor b)` to one common plane.  The sign products of the two
maps on this plane agree or disagree.  The number of indices `k` where they agree is `2 * nu n a b`.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns

open CayleyDicksonRank (sign)
open PairNullity DoublingAlgebra

/-! ### Coordinate planes and their signs -/

/-- The sign products of `e a` and of `e b` on the coordinate plane of `k` and `k xor a xor b`
agree. -/
def Agree (n a b k : ℕ) : Prop :=
  sign n a k * sign n a (k ^^^ (a ^^^ b)) = sign n b k * sign n b (k ^^^ (a ^^^ b))

instance (n a b k : ℕ) : Decidable (Agree n a b k) := by unfold Agree; infer_instance

/-- The other index `k xor a xor b` of the coordinate plane of `k`. -/
def partner {n : ℕ} (a b k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨k ^^^ (a ^^^ b), Nat.xor_lt_two_pow k.2 (Nat.xor_lt_two_pow a.2 b.2)⟩

/-- For distinct indices `a, b` the map `partner a b` is an involution without fixed points.  It
therefore splits the `2^n` indices into two-element sets. -/
theorem partner_involution {n : ℕ} {a b : Fin (2 ^ n)} (hab : a ≠ b) :
    (∀ k, partner a b (partner a b k) = k) ∧ ∀ k, partner a b k ≠ k := by
  refine ⟨fun k => Fin.ext (Nat.xor_xor_cancel_right ..), fun k h => ?_⟩
  have h' := congrArg (k.val ^^^ ·) (congrArg Fin.val h)
  simp only [partner, Nat.xor_xor_cancel_left, Nat.xor_self] at h'
  exact hab (Fin.ext (Nat.xor_eq_zero_iff.1 h'))

/-! ### Exclusive or -/

private theorem xor_eq_right_iff (a b : ℕ) : a ^^^ b = b ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl; simp

private theorem xor_eq_left_iff (a b : ℕ) : a ^^^ b = a ↔ b = 0 := by
  rw [Nat.xor_comm, xor_eq_right_iff]

private theorem xor_eq_zero_iff' (a b : ℕ) : a ^^^ b = 0 ↔ a = b := Nat.xor_eq_zero_iff

/-! ### The sign as a Boolean -/

/-- `sg n a b = true` iff the sign is negative. -/
private def sg : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    if a < 2 ^ n then (if b < 2 ^ n then sg n a b else sg n (b - 2 ^ n) a)
    else if b < 2 ^ n then (decide (b ≠ 0) ^^ sg n (a - 2 ^ n) b)
    else (decide (b - 2 ^ n = 0) ^^ sg n (b - 2 ^ n) (a - 2 ^ n))

variable {n : ℕ}

private theorem sg_ll {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) : sg (n + 1) i j = sg n i j := by
  simp [sg, hi, hj]
private theorem sg_lh {i j : ℕ} (hi : i < 2 ^ n) : sg (n + 1) i (2 ^ n + j) = sg n j i := by
  simp [sg, hi]
private theorem sg_hl {i j : ℕ} (hj : j < 2 ^ n) :
    sg (n + 1) (2 ^ n + i) j = (decide (j ≠ 0) ^^ sg n i j) := by
  simp [sg, hj]
private theorem sg_hh {i j : ℕ} :
    sg (n + 1) (2 ^ n + i) (2 ^ n + j) = (decide (j = 0) ^^ sg n j i) := by
  simp [sg]

private theorem sign_eq (n a b : ℕ) : sign n a b = if sg n a b then -1 else 1 := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [sign, sg]
    by_cases ha : a < 2 ^ n <;> by_cases hb : b < 2 ^ n
    · simp [ha, hb, ih]
    · simp [ha, hb, ih]
    · by_cases h0 : b = 0
      · subst h0; cases h : sg n (a - 2 ^ n) 0 <;> simp [ha, ih, h]
      · cases h : sg n (a - 2 ^ n) b <;> simp [ha, hb, ih, h0, h]
    · have h1 : b - 2 ^ n = 0 ↔ b = 2 ^ n := by omega
      by_cases h0 : b = 2 ^ n
      · subst h0; cases h : sg n 0 (a - 2 ^ n) <;> simp [ha, ih, h]
      · cases h : sg n (b - 2 ^ n) (a - 2 ^ n) <;> simp [ha, hb, ih, h0, h1, h]

/-- Every value of the sign function is `1` or `-1`. -/
theorem sign_cases (n a b : ℕ) : sign n a b = 1 ∨ sign n a b = -1 := by
  rw [sign_eq]; split_ifs <;> simp

private theorem sg_zero (n a : ℕ) (ha : a < 2 ^ n) : sg n 0 a = false ∧ sg n a 0 = false := by
  induction n generalizing a with
  | zero => simp [sg]
  | succ n ih =>
    have h0 : 0 < 2 ^ n := by positivity
    rcases (index_halves n).1 a ha with h | ⟨i, hi, rfl⟩
    · rw [sg_ll h0 h, sg_ll h h0]; exact ih a h
    · rw [sg_lh h0, sg_hl h0]; simp [ih i hi]

private theorem sg_main (n : ℕ) :
    (∀ a k, a < 2 ^ n → k < 2 ^ n → a ≠ 0 → sg n a (a ^^^ k) = !sg n a k) ∧
    (∀ a b, a < 2 ^ n → b < 2 ^ n → Indep a b → sg n a b = !sg n b a) ∧
    (∀ a k, a < 2 ^ n → k < 2 ^ n → a ≠ 0 → sg n (a ^^^ k) a = !sg n k a) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro a k ha; simp at ha; simp [ha]
    · intro a b ha _ h; exact absurd (Nat.lt_one_iff.mp ha) h.1
    · intro a k ha; simp at ha; simp [ha]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have h0 : 0 < 2 ^ n := by positivity
    have xl {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
        Nat.xor_lt_two_pow hx hy
    -- high left factor
    have key : ∀ i q, i < 2 ^ n → q < 2 ^ n →
        (decide (i ^^^ q = 0) ^^ sg n (i ^^^ q) i) = !(decide (q ≠ 0) ^^ sg n i q) := by
      intro i q hi hq
      by_cases h1 : i = 0
      · subst h1
        simp only [Nat.zero_xor, sg_zero n q hq]
        by_cases hq0 : q = 0 <;> simp [hq0]
      · rw [ih3 i q hi hq h1]
        by_cases h2 : q = 0
        · subst h2; simp [h1, sg_zero n i hi]
        · by_cases h3 : i = q
          · subst h3; simp [h1]
          · rw [ih2 i q hi hq ⟨h1, h2, h3⟩]
            simp [h2, h3]
    have A : ∀ a k, a < 2 ^ (n + 1) → k < 2 ^ (n + 1) → a ≠ 0 →
        sg (n + 1) a (a ^^^ k) = !sg (n + 1) a k := by
      intro a k ha hk ha0
      rcases (index_halves n).1 a ha with ha | ⟨i, hi, rfl⟩ <;>
      rcases (index_halves n).1 k hk with hk | ⟨q, hq, rfl⟩
      · rw [sg_ll ha hk, sg_ll ha (xl ha hk), ih1 a k ha hk ha0]
      · rw [((index_halves n).2 a ha q hq).1, sg_lh ha, sg_lh ha, ih3 a q ha hq ha0]
      · rw [((index_halves n).2 i hi k hk).2.1, sg_hl hk, sg_hh, key i k hi hk]
      · rw [((index_halves n).2 i hi q hq).2.2, sg_hh, sg_hl (xl hi hq)]
        have := key i (i ^^^ q) hi (xl hi hq)
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
        rw [this]; simp
    have B : ∀ a b, a < 2 ^ (n + 1) → b < 2 ^ (n + 1) → Indep a b →
        sg (n + 1) a b = !sg (n + 1) b a := by
      intro a b ha hb hab
      obtain ⟨ha0, hb0, hne⟩ := hab
      rcases (index_halves n).1 a ha with ha | ⟨i, hi, rfl⟩ <;>
      rcases (index_halves n).1 b hb with hb | ⟨j, hj, rfl⟩
      · rw [sg_ll ha hb, sg_ll hb ha, ih2 a b ha hb ⟨ha0, hb0, hne⟩]
      · rw [sg_lh ha, sg_hl ha]; simp [ha0]
      · rw [sg_lh hb, sg_hl hb]; simp [hb0]
      · have hij : i ≠ j := fun h => hne (by rw [h])
        rw [sg_hh, sg_hh]
        by_cases hj0 : j = 0
        · subst hj0; simp [hij, sg_zero n i hi]
        · by_cases hi0 : i = 0
          · subst hi0; simp [hj0, sg_zero n j hj]
          · rw [ih2 i j hi hj ⟨hi0, hj0, hij⟩]; simp [hi0, hj0]
    refine ⟨A, B, ?_⟩
    intro a k ha hk ha0
    have hak : a ^^^ k < 2 ^ (n + 1) := Nat.xor_lt_two_pow ha hk
    have hA := A a k ha hk ha0
    by_cases h1 : k = 0
    · subst h1
      rw [Nat.xor_zero, (sg_zero (n + 1) a ha).1]
      rw [Nat.xor_zero, (sg_zero (n + 1) a ha).2] at hA
      exact hA
    · by_cases h2 : a = k
      · subst h2
        rw [Nat.xor_self, (sg_zero (n + 1) a ha).1]
        rw [Nat.xor_self, (sg_zero (n + 1) a ha).2] at hA
        simpa using hA
      · rw [B (a ^^^ k) a hak ha ⟨by rwa [Ne, xor_eq_zero_iff'], ha0, by rwa [Ne, xor_eq_left_iff]⟩,
            hA,
          B a k ha hk ⟨ha0, h1, h2⟩, Bool.not_not]

/-- commutator sign -/
private theorem sg_comm {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    sg n i j = (decide (Indep i j) ^^ sg n j i) := by
  by_cases h : Indep i j
  · rw [(sg_main n).2.1 i j hi hj h]; simp [h]
  · simp only [h, decide_false, Bool.false_xor]
    unfold Indep at h
    by_cases h1 : i = 0
    · subst h1; simp [sg_zero n j hj]
    · by_cases h2 : j = 0
      · subst h2; simp [sg_zero n i hi]
      · have : i = j := by tauto
        rw [this]

/-! ### the plane sign -/
/-- `pl n a b k = false` iff the plane sign `P(k)` is `+1`. -/
private def pl (n a b k : ℕ) : Bool :=
  (sg n a k ^^ sg n a (k ^^^ (a ^^^ b))) ^^ (sg n b k ^^ sg n b (k ^^^ (a ^^^ b)))

/-- the right-handed version -/
private def pr (n a b k : ℕ) : Bool :=
  (sg n k a ^^ sg n (k ^^^ (a ^^^ b)) a) ^^ (sg n k b ^^ sg n (k ^^^ (a ^^^ b)) b)

private theorem xor_shift (a b k : ℕ) : k ^^^ (a ^^^ b) = a ↔ k = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ (a ^^^ b)) h
    simpa [Nat.xor_assoc, ← Nat.xor_assoc a a] using this
  · rintro rfl
    rw [Nat.xor_comm a, ← Nat.xor_assoc]; simp

private theorem xor_shift' (a b k : ℕ) : k ^^^ (a ^^^ b) = b ↔ k = a := by
  rw [Nat.xor_comm a, xor_shift]

private theorem pr_eq_pl {i j k : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hk : k < 2 ^ n)
    (hij : i ≠ j) :
    pr n i j k = pl n i j k := by
  have hd : k ^^^ (i ^^^ j) < 2 ^ n := Nat.xor_lt_two_pow hk (Nat.xor_lt_two_pow hi hj)
  unfold pr pl
  rw [sg_comm hk hi, sg_comm hd hi, sg_comm hk hj, sg_comm hd hj]
  have e0 : k ^^^ (i ^^^ j) = 0 ↔ k = i ^^^ j := xor_eq_zero_iff' _ _
  have e3 : i ^^^ j ≠ 0 := by rwa [Ne, xor_eq_zero_iff']
  have ei : i ^^^ j = i ↔ j = 0 := xor_eq_left_iff _ _
  have ej : i ^^^ j = j ↔ i = 0 := xor_eq_right_iff _ _
  have key : ((decide (Indep k i) ^^ decide (Indep (k ^^^ (i ^^^ j)) i)) ^^
      (decide (Indep k j) ^^ decide (Indep (k ^^^ (i ^^^ j)) j))) = false := by
    unfold Indep
    simp only [ne_eq, e0, xor_shift, xor_shift']
    by_cases h1 : k = 0
    · subst h1
      have e3' : ¬ (0 = i ^^^ j) := fun h => e3 h.symm
      by_cases h2 : i = 0 <;> by_cases h3 : j = 0 <;> simp_all [eq_comm]
    · by_cases h4 : k = i ^^^ j
      · by_cases h2 : i = 0 <;> by_cases h3 : j = 0 <;> simp_all [eq_comm]
      · by_cases h5 : k = i
        · subst h5
          have h6 : j ≠ 0 := fun h => h4 (by simp [h])
          simp [h1, h4, hij, h6]
        · by_cases h6 : k = j
          · subst h6
            have h6 : i ≠ 0 := fun h => h4 (by simp [h])
            simp [h1, h4, h5, h6]
          · simp [h1, h4, h5, h6]
  revert key
  generalize decide (Indep k i) = c1
  generalize decide (Indep (k ^^^ (i ^^^ j)) i) = c2
  generalize decide (Indep k j) = c3
  generalize decide (Indep (k ^^^ (i ^^^ j)) j) = c4
  generalize sg n i k = s1
  generalize sg n i (k ^^^ (i ^^^ j)) = s2
  generalize sg n j k = s3
  generalize sg n j (k ^^^ (i ^^^ j)) = s4
  revert c1 c2 c3 c4 s1 s2 s3 s4
  decide

/-- opposite halves: plane sign in terms of the lower level -/
private theorem pl_opp_dep {i j k : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hk : k < 2 ^ n)
    (hij : ¬ Indep i j) :
    ((sg n i k ^^ sg n (k ^^^ (i ^^^ j)) i) ^^
      ((decide (k ≠ 0) ^^ sg n j k) ^^ (decide (k ^^^ (i ^^^ j) = 0) ^^ sg n (k ^^^ (i ^^^ j)) j)))
      = true := by
  obtain ⟨m1, m2, m3⟩ := sg_main n
  by_cases h1 : i = 0
  · subst h1
    have hd : k ^^^ (0 ^^^ j) < 2 ^ n := Nat.xor_lt_two_pow hk (by simpa using hj)
    rw [(sg_zero n k hk).1, (sg_zero n _ hd).2]
    simp only [Nat.zero_xor]
    by_cases h2 : j = 0
    · subst h2
      simp only [Nat.xor_zero, (sg_zero n k hk).1, (sg_zero n k hk).2]
      by_cases h : k = 0 <;> simp [h]
    · rw [Nat.xor_comm k j, m3 j k hj hk h2, sg_comm hk hj]
      by_cases h : k = 0
      · subst h; simp [Indep, h2]
      · by_cases h' : k = j
        · subst h'; simp [Indep, h]
        · have : ¬ j ^^^ k = 0 := by rw [xor_eq_zero_iff']; exact fun h => h' h.symm
          simp [Indep, h, h', h2, this]
  · by_cases h2 : j = 0
    · subst h2
      simp only [Nat.xor_zero, (sg_zero n k hk).1, (sg_zero n _ (Nat.xor_lt_two_pow hk hi)).2]
      rw [Nat.xor_comm k i, m3 i k hi hk h1, sg_comm hk hi]
      by_cases h : k = 0
      · subst h; simp [Indep, h1]
      · by_cases h' : k = i
        · subst h'; simp [Indep, h]
        · have : ¬ i ^^^ k = 0 := by rw [xor_eq_zero_iff']; exact fun h => h' h.symm
          simp [Indep, h, h', h1, this]
    · have : i = j := by unfold Indep at hij; tauto
      subst this
      simp only [Nat.xor_self, Nat.xor_zero]
      by_cases h : k = 0
      · subst h; simp
      · cases sg n i k <;> cases sg n k i <;> simp [h]

/-- The four-element set `{0, i, j, i ⊕ j}`. -/
private def quad (i j : ℕ) : Finset ℕ := {0, i, j, i ^^^ j}

private theorem quad_card {i j : ℕ} (h : Indep i j) : (quad i j).card = 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e3 : i ^^^ j ≠ 0 := by rwa [Ne, xor_eq_zero_iff']
  have ei : i ^^^ j ≠ i := by rwa [Ne, xor_eq_left_iff]
  have ej : i ^^^ j ≠ j := by rwa [Ne, xor_eq_right_iff]
  unfold quad
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simpa using ej.symm
  · simp [h3, ei.symm]
  · simp [h1.symm, h2.symm, e3.symm]

private theorem pl_quad {i j k : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : Indep i j)
    (hk : k ∈ quad i j) : pl n i j k = true := by
  obtain ⟨m1, m2, m3⟩ := sg_main n
  have hs := m2 i j hi hj hij
  obtain ⟨h1, h2, h3⟩ := hij
  have a0 := m1 i 0 hi (by positivity) h1
  have b0 := m1 j 0 hj (by positivity) h2
  have a1 := m1 i j hi hj h1
  have b1 := m1 j i hj hi h2
  rw [Nat.xor_zero, (sg_zero n i hi).2] at a0
  rw [Nat.xor_zero, (sg_zero n j hj).2] at b0
  rw [Nat.xor_comm] at b1
  simp only [quad, Finset.mem_insert, Finset.mem_singleton] at hk
  unfold pl
  rcases hk with rfl | rfl | rfl | rfl
  · rw [Nat.zero_xor, (sg_zero n i hi).2, (sg_zero n j hj).2, a1, b1, hs]
    cases sg n j i <;> rfl
  · rw [(xor_shift' k j k).2 rfl, a0, b0, hs]; cases sg n j k <;> rfl
  · rw [(xor_shift i k k).2 rfl, a0, b0, hs]; cases sg n k i <;> rfl
  · rw [Nat.xor_self, (sg_zero n i hi).2, (sg_zero n j hj).2, a1, b1, hs]
    cases sg n j i <;> rfl

private theorem pl_opp_indep {i j k : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hk : k < 2 ^ n)
    (hij : Indep i j) :
    ((sg n i k ^^ sg n (k ^^^ (i ^^^ j)) i) ^^
      ((decide (k ≠ 0) ^^ sg n j k) ^^ (decide (k ^^^ (i ^^^ j) = 0) ^^ sg n (k ^^^ (i ^^^ j)) j)))
      = (decide (k ∈ quad i j) || !pl n i j k) := by
  have hd : k ^^^ (i ^^^ j) < 2 ^ n := Nat.xor_lt_two_pow hk (Nat.xor_lt_two_pow hi hj)
  have hQ := fun h => pl_quad (k := k) hi hj hij h
  rw [sg_comm hd hi, sg_comm hd hj]
  obtain ⟨h1, h2, h3⟩ := hij
  have e0 : k ^^^ (i ^^^ j) = 0 ↔ k = i ^^^ j := xor_eq_zero_iff' _ _
  have e3 : i ^^^ j ≠ 0 := by rwa [Ne, xor_eq_zero_iff']
  have ei : i ^^^ j ≠ i := by rwa [Ne, xor_eq_left_iff]
  have ej : i ^^^ j ≠ j := by rwa [Ne, xor_eq_right_iff]
  have key : ((decide (Indep (k ^^^ (i ^^^ j)) i) ^^ decide (Indep (k ^^^ (i ^^^ j)) j)) ^^
      (decide (k ≠ 0) ^^ decide (k ^^^ (i ^^^ j) = 0))) = !decide (k ∈ quad i j) := by
    unfold Indep
    simp only [ne_eq, e0, xor_shift, xor_shift', quad, Finset.mem_insert, Finset.mem_singleton]
    by_cases h4 : k = 0
    · subst h4; simp [h1, h2, e3.symm, Ne.symm h1, Ne.symm h2]
    · by_cases h5 : k = i ^^^ j
      · subst h5; simp [e3]
      · by_cases h6 : k = i <;> by_cases h7 : k = j <;> simp_all
  revert key hQ
  unfold pl
  generalize decide (Indep (k ^^^ (i ^^^ j)) i) = c2
  generalize decide (Indep (k ^^^ (i ^^^ j)) j) = c4
  generalize decide (k ≠ 0) = c5
  generalize decide (k ^^^ (i ^^^ j) = 0) = c6
  generalize sg n i k = s1
  generalize sg n i (k ^^^ (i ^^^ j)) = s2
  generalize sg n j k = s3
  generalize sg n j (k ^^^ (i ^^^ j)) = s4
  by_cases hq : k ∈ quad i j
  · simp only [hq, decide_true, forall_const]
    revert c2 c4 c5 c6 s1 s2 s3 s4
    decide
  · simp only [hq, decide_false, false_implies, forall_const]
    revert c2 c4 c5 c6 s1 s2 s3 s4
    decide

/-- number of indices with plane sign `+1` -/
private def cnt (n a b : ℕ) : ℕ := ((Finset.range (2 ^ n)).filter fun k => pl n a b k = false).card

private theorem card_range_succ (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range (2 ^ (n + 1))).filter p).card =
      ((Finset.range (2 ^ n)).filter p).card + ((Finset.range (2 ^ n)).filter fun q =>
          p (2 ^ n + q)).card := by
  rw [pow_succ, mul_two, Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_map, Finset.card_map]
    rfl
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
    rintro x ⟨h, _⟩ ⟨⟨y, _, rfl⟩, _⟩
    omega

private theorem cnt_symm (n a b : ℕ) : cnt n a b = cnt n b a := by
  unfold cnt pl
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  rw [Nat.xor_comm b a]
  generalize sg n a k = s1
  generalize sg n a (k ^^^ (a ^^^ b)) = s2
  generalize sg n b k = s3
  generalize sg n b (k ^^^ (a ^^^ b)) = s4
  revert s1 s2 s3 s4; decide

private theorem cnt_ll {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : i ≠ j) :
    cnt (n + 1) i j = 2 * cnt n i j := by
  have hd : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hj
  unfold cnt
  rw [card_range_succ, two_mul]
  congr 2
  · refine Finset.filter_congr fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    unfold pl
    rw [sg_ll hi hk, sg_ll hj hk, sg_ll hi (Nat.xor_lt_two_pow hk hd),
        sg_ll hj (Nat.xor_lt_two_pow hk hd)]
  · refine Finset.filter_congr fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [← pr_eq_pl hi hj hk hij]
    unfold pl pr
    rw [((index_halves n).2 k hk _ hd).2.1, sg_lh hi, sg_lh hj, sg_lh hi, sg_lh hj]

private theorem cnt_hh {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : i ≠ j) :
    cnt (n + 1) (2 ^ n + i) (2 ^ n + j) = 2 * cnt n i j := by
  have hd : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hj
  unfold cnt
  rw [card_range_succ, two_mul]
  congr 2
  · refine Finset.filter_congr fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    unfold pl
    rw [((index_halves n).2 i hi j hj).2.2, sg_hl hk, sg_hl hk, sg_hl (Nat.xor_lt_two_pow hk hd),
      sg_hl (Nat.xor_lt_two_pow hk hd)]
    generalize decide (k ≠ 0) = c1
    generalize decide (k ^^^ (i ^^^ j) ≠ 0) = c2
    generalize sg n i k = s1
    generalize sg n i (k ^^^ (i ^^^ j)) = s2
    generalize sg n j k = s3
    generalize sg n j (k ^^^ (i ^^^ j)) = s4
    revert c1 c2 s1 s2 s3 s4; decide
  · refine Finset.filter_congr fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [← pr_eq_pl hi hj hk hij]
    unfold pl pr
    rw [((index_halves n).2 i hi j hj).2.2, ((index_halves n).2 k hk _ hd).2.1, sg_hh, sg_hh,
      sg_hh, sg_hh]
    generalize decide (k = 0) = c1
    generalize decide (k ^^^ (i ^^^ j) = 0) = c2
    generalize sg n k i = s1
    generalize sg n (k ^^^ (i ^^^ j)) i = s2
    generalize sg n k j = s3
    generalize sg n (k ^^^ (i ^^^ j)) j = s4
    revert c1 c2 s1 s2 s3 s4; decide

/-- the lower-level description of the plane sign for opposite halves -/
private def pt (n i j k : ℕ) : Bool :=
  (sg n i k ^^ sg n (k ^^^ (i ^^^ j)) i) ^^
      ((decide (k ≠ 0) ^^ sg n j k) ^^ (decide (k ^^^ (i ^^^ j) = 0) ^^ sg n (k ^^^ (i ^^^ j)) j))

private theorem cnt_lh {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    cnt (n + 1) i (2 ^ n + j) = 2 * ((Finset.range (2 ^ n)).filter fun k => pt n i j k =
        false).card := by
  have hd : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hj
  unfold cnt
  rw [card_range_succ, two_mul]
  congr 1
  · congr 1
    refine Finset.filter_congr fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    unfold pl pt
    rw [((index_halves n).2 i hi j hj).1, ((index_halves n).2 k hk _ hd).1, sg_ll hi hk,
      sg_lh hi, sg_hl hk, sg_hh]
  · refine Finset.card_nbij' (· ^^^ (i ^^^ j)) (· ^^^ (i ^^^ j)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk ⊢
      obtain ⟨hk, h⟩ := hk
      refine ⟨Nat.xor_lt_two_pow hk hd, ?_⟩
      have hkd := Nat.xor_lt_two_pow hk hd
      have hc : k ^^^ (i ^^^ j) ^^^ (i ^^^ j) = k := by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [← h]
      unfold pl pt
      rw [((index_halves n).2 i hi j hj).1, ((index_halves n).2 k hk _ hd).2.2, sg_lh hi,
        sg_ll hi hkd, sg_hl hkd, sg_hh, hc]
      generalize sg n i _ = s1
      generalize sg n k i = s2
      generalize sg n j _ = s3
      generalize sg n k j = s4
      generalize decide (_ ≠ 0) = c1
      generalize decide (_ = 0) = c2
      revert c1 c2 s1 s2 s3 s4; decide
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk ⊢
      obtain ⟨hk, h⟩ := hk
      refine ⟨Nat.xor_lt_two_pow hk hd, ?_⟩
      have hkd := Nat.xor_lt_two_pow hk hd
      have hc : k ^^^ (i ^^^ j) ^^^ (i ^^^ j) = k := by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [← h]
      unfold pl pt
      rw [((index_halves n).2 i hi j hj).1, ((index_halves n).2 _ hkd _ hd).2.2, sg_lh hi, hc,
        sg_ll hi hk, sg_hl hk, sg_hh]
      generalize sg n i _ = s1
      generalize sg n _ i = s2
      generalize sg n j _ = s3
      generalize sg n _ j = s4
      generalize decide (_ ≠ 0) = c1
      generalize decide (_ = 0) = c2
      revert c1 c2 s1 s2 s3 s4; decide
    · intro k _; simp
    · intro k _; simp

private theorem cnt_lh_dep {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : ¬ Indep i j) :
    cnt (n + 1) i (2 ^ n + j) = 0 := by
  rw [cnt_lh hi hj, Finset.filter_eq_empty_iff.2]
  · rfl
  · intro k hk
    have := pl_opp_dep hi hj (Finset.mem_range.1 hk) hij
    unfold pt
    rw [this]; decide

private theorem cnt_lh_indep {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hij : Indep i j) :
    cnt (n + 1) i (2 ^ n + j) + 2 * (4 + cnt n i j) = 2 * 2 ^ n := by
  have hd : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hj
  rw [cnt_lh hi hj, ← mul_add]
  congr 1
  rw [← quad_card hij]
  unfold cnt
  have hdis : Disjoint (quad i j) ((Finset.range (2 ^ n)).filter fun k => pl n i j k = false) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [Finset.mem_filter, pl_quad hi hj hij hk] at hk'
    exact absurd hk'.2 (by decide)
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_union_of_disjoint]
  · conv_rhs => rw [← Finset.card_range (2 ^ n)]
    congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    have hq : k ∈ quad i j → k < 2 ^ n := by
      simp only [quad, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl) <;> first | assumption | positivity
    constructor
    · rintro (⟨h, _⟩ | h | ⟨h, _⟩)
      · exact h
      · exact hq h
      · exact h
    · intro hk
      have := pl_opp_indep hi hj hk hij
      unfold pt
      rw [this]
      by_cases h : k ∈ quad i j
      · simp [h]
      · cases h' : pl n i j k <;> simp [h, hk]
  · rw [Finset.disjoint_left]
    intro k hk hk'
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have := pl_opp_indep hi hj hk.1 hij
    unfold pt at hk
    rw [this] at hk
    rw [Finset.mem_union, Finset.mem_filter] at hk'
    rcases hk' with h | h
    · simp [h] at hk
    · simp [h.2] at hk

/-! ### Comparison with the nullity integer -/

private theorem cnt_eq (n a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) :
    cnt n a b = 2 * nu n a b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have opp : ∀ i j, i < 2 ^ n → j < 2 ^ n →
        cnt (n + 1) i (2 ^ n + j) = 2 * nu (n + 1) i (2 ^ n + j) := by
      intro i j hi hj
      by_cases h : Indep i j
      · have h1 := cnt_lh_indep hi hj h
        have h2 := (nu_opposite hi hj).1 h
        rw [ih i j hi hj h.2.2] at h1
        omega
      · rw [cnt_lh_dep hi hj h, (nu_opposite hi hj).2 h]
    rcases (index_halves n).1 a ha with ha | ⟨i, hi, rfl⟩ <;>
    rcases (index_halves n).1 b hb with hb | ⟨j, hj, rfl⟩
    · rw [cnt_ll ha hb hab, ih a b ha hb hab,
        (nu_recursion n a b).1 (by simp [ha, hb]), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    · exact opp a j ha hj
    · rw [cnt_symm, nu_symm]; exact opp b i hb hi
    · have hij : i ≠ j := fun h => hab (by rw [h])
      rw [cnt_hh hi hj hij, ih i j hi hj hij,
        (nu_recursion n _ _).1 (by simp), Nat.add_mod_left, Nat.mod_eq_of_lt hi, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj]

private theorem agree_iff (n a b k : ℕ) : Agree n a b k ↔ pl n a b k = false := by
  rw [Agree, sign_eq, sign_eq, sign_eq, sign_eq]
  unfold pl
  cases sg n a k <;> cases sg n a (k ^^^ (a ^^^ b)) <;> cases sg n b k <;>
    cases sg n b (k ^^^ (a ^^^ b)) <;> decide

/-- For distinct indices `a, b < 2^n`, the sign products of `e a` and `e b` on the coordinate plane
of `k` and `k xor a xor b` agree for exactly `2 * nu n a b` indices `k < 2^n`. -/
theorem card_sign_agreement {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) :
    ((Finset.range (2 ^ n)).filter (Agree n a b)).card = 2 * nu n a b := by
  rw [← cnt_eq n a b ha hb hab, cnt]
  congr 1
  exact Finset.filter_congr fun k _ => agree_iff n a b k

/-! ### Associators -/

/-- the associator sign and the plane sign for opposite halves are opposite -/
private theorem assoc_pt {i j k : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hk : k < 2 ^ n) :
    ((sg n i k ^^ sg n (i ^^^ k) j) ^^ (sg n k j ^^ sg n i (k ^^^ j))) = !pt n i j k := by
  obtain ⟨m1, m2, m3⟩ := sg_main n
  have hki := Nat.xor_lt_two_pow hk hi
  have hkj := Nat.xor_lt_two_pow hk hj
  have hd : k ^^^ (i ^^^ j) < 2 ^ n := Nat.xor_lt_two_pow hk (Nat.xor_lt_two_pow hi hj)
  have e1 : k ^^^ (i ^^^ j) = j ^^^ (i ^^^ k) := by
    rw [Nat.xor_comm k, Nat.xor_comm i, Nat.xor_assoc]
  have e2 : k ^^^ (i ^^^ j) = i ^^^ (k ^^^ j) := by
    rw [← Nat.xor_assoc, Nat.xor_comm k, Nat.xor_assoc]
  have e0 : k ^^^ (i ^^^ j) = 0 ↔ k = i ^^^ j := xor_eq_zero_iff' _ _
  have a1 : sg n (k ^^^ (i ^^^ j)) j = (decide (j ≠ 0) ^^ sg n (i ^^^ k) j) := by
    by_cases h : j = 0
    · subst h; rw [(sg_zero n _ hd).2, (sg_zero n _ (Nat.xor_lt_two_pow hi hk)).2]; rfl
    · rw [e1, m3 j _ hj (Nat.xor_lt_two_pow hi hk) h]; simp [h]
  have a2 : sg n (k ^^^ (i ^^^ j)) i = (decide (i ≠ 0) ^^ sg n (k ^^^ j) i) := by
    by_cases h : i = 0
    · subst h; rw [(sg_zero n _ hd).2, (sg_zero n _ hkj).2]; rfl
    · rw [e2, m3 i _ hi hkj h]; simp [h]
  have a3 := sg_comm hi hkj
  have a4 := sg_comm hk hj
  have key : ((decide (j ≠ 0) ^^ decide (i ≠ 0)) ^^
      (decide (Indep i (k ^^^ j)) ^^ decide (Indep k j)) ^^
      (decide (k ≠ 0) ^^ decide (k ^^^ (i ^^^ j) = 0))) = true := by
    have h1 : k ^^^ j = 0 ↔ k = j := xor_eq_zero_iff' _ _
    have h3 : i = k ^^^ j ↔ k = i ^^^ j := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    have h4 : i ^^^ j = j ↔ i = 0 := xor_eq_right_iff _ _
    have h5 : i ^^^ j = 0 ↔ i = j := xor_eq_zero_iff' _ _
    unfold Indep
    simp only [ne_eq, e0, h1, h3]
    by_cases c1 : k = i ^^^ j
    · subst c1
      simp only [h4, h5]
      by_cases c2 : i = 0
      · subst c2; by_cases c3 : j = 0 <;> simp [c3, eq_comm]
      · by_cases c3 : j = 0
        · subst c3; simp [c2]
        · by_cases c4 : i = j <;> simp [c2, c3, c4]
    · by_cases c2 : i = 0
      · subst c2
        rw [Nat.zero_xor] at c1
        by_cases c3 : j = 0
        · subst c3; simp [c1]
        · by_cases c4 : k = 0
          · subst c4; simp [c1, c3]
          · simp [c1, c3, c4]
      · by_cases c3 : j = 0
        · subst c3
          by_cases c4 : k = 0 <;> simp_all
        · by_cases c4 : k = 0
          · subst c4; simp [c1, c2, c3, Ne.symm c3]
          · by_cases c5 : k = j
            · subst c5; simp [c1, c2, c3]
            · simp [c1, c2, c3, c4, c5]
  unfold pt
  rw [a1, a2, a3, a4]
  revert key
  generalize decide (j ≠ 0) = b1
  generalize decide (i ≠ 0) = b2
  generalize decide (Indep i (k ^^^ j)) = b3
  generalize decide (Indep k j) = b4
  generalize decide (k ≠ 0) = b5
  generalize decide (k ^^^ (i ^^^ j) = 0) = b6
  generalize sg n i k = s1
  generalize sg n (i ^^^ k) j = s2
  generalize sg n j k = s3
  generalize sg n (k ^^^ j) i = s4
  revert b1 b2 b3 b4 b5 b6 s1 s2 s3 s4
  decide

/-- For `i, j < 2^m`, the integer `nu (m+1) i (2^m + j)` is the number of basis vectors `e k` of the
standard algebra with `2^m` basis vectors for which `(e i * e k) * e j ≠ e i * (e k * e j)`. -/
theorem nu_eq_ncard_associator {F : Type*} [Field F] {m i j : ℕ} (h2 : (2 : F) ≠ 0)
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    nu (m + 1) i (2 ^ m + j) = {k | k < 2 ^ m ∧
      e (std F) m i * e (std F) m k * e (std F) m j ≠
        e (std F) m i * (e (std F) m k * e (std F) m j)}.ncard := by
  classical
  have h1 := cnt_eq (m + 1) i (2 ^ m + j) (by rw [pow_succ]; omega)
      (by rw [pow_succ]; omega) (by omega)
  rw [cnt_lh hi hj] at h1
  rw [← Nat.eq_of_mul_eq_mul_left (by norm_num) h1, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  refine and_congr_right fun hk => ?_
  have hC : ∀ a b, coeff (std F) m a b = if sg m a b then -1 else 1 := fun a b => by
    rw [coeff, sign_eq]; cases sg m a b <;> simp [std]
  have hmul := (basis_products (g := std F) m).2.1
  have hik := Nat.xor_lt_two_pow hi hk
  have hkj := Nat.xor_lt_two_pow hk hj
  have hne : e (std F) m (i ^^^ (k ^^^ j)) ≠ 0 := by
    rw [← (basis_products (g := std F) m).1 ⟨_, Nat.xor_lt_two_pow hi hkj⟩]
    exact (basis (std F) m).ne_zero _
  rw [hmul i hi k hk, hmul k hk j hj, smul_mul_assoc, mul_smul_comm, hmul _ hik j hj,
    hmul i hi _ hkj, smul_smul, smul_smul, Nat.xor_assoc, hC, hC, hC, hC, Ne, smul_left_inj hne]
  have h := assoc_pt hi hj hk
  revert h
  generalize sg m i k = s1
  generalize sg m (i ^^^ k) j = s2
  generalize sg m k j = s3
  generalize sg m i (k ^^^ j) = s4
  have h3 : ¬ (1 : F) = -1 := fun h => h2 (by linear_combination h)
  have h4 : ¬ (-1 : F) = 1 := fun h => h2 (by linear_combination -h)
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases pt m i j k <;> simp [h3, h4]

end D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
