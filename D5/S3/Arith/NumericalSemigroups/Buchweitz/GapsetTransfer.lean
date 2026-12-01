/- GID: D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reflection realizes a fringe and interval as a depth-two gapset and computes its signed excess. -/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Transfer from a fringe and an interval to a Buchweitz gapset

Reflection gives a finite complement of an additive submonoid of the
naturals. A sufficiently long interval fills the portion of every
iterated sumset above the fringe cutoff. This yields the gapset's
multiplicity, conductor, and signed excess.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer

open scoped Pointwise

/-- Buchweitz's signed excess. Pointwise `n • G` sums exactly `n` elements of `G`
with repetitions, as in `Finset.mem_nsmul`. -/
def beta (G : Finset ℕ) (n : ℕ) : ℤ :=
  ((n • G).card : ℤ) - (2 * (n : ℤ) - 1) * ((G.card : ℤ) - 1)

/-- The positive support of the Buchweitz function at indices at least two. -/
def buchweitzSet (G : Finset ℕ) : Set ℕ := {n | 2 ≤ n ∧ 0 < beta G n}

variable {F A : Finset ℕ} {L D f n : ℕ}

private def fringeInterval (F : Finset ℕ) (L D : ℕ) : Finset ℕ := F ∪ Finset.Icc L D

def truncatedFringe (F : Finset ℕ) (L n : ℕ) : Finset ℕ :=
  (n • F).filter fun x => x < L

/-- Reflection of a finset bounded above by the center parameter. -/
private def reflect (f : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun x => f - x)

def reflectedGapset (F : Finset ℕ) (L D : ℕ) : Finset ℕ :=
  reflect (D + 1) (fringeInterval F L D)

/-- The first positive integer after the initial interval of gaps. -/
def gapBoundary (L D : ℕ) : ℕ := D + 2 - L

private theorem mem_truncatedFringe {x : ℕ} :
    x ∈ truncatedFringe F L n ↔ x ∈ n • F ∧ x < L :=
  Finset.mem_filter

private theorem nsmul_bound (hA : ∀ x ∈ A, x ≤ f) (n : ℕ) :
    ∀ x ∈ n • A, x ≤ n * f := by
  induction n with
  | zero =>
    intro x hx
    rw [zero_nsmul, Finset.mem_zero] at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    simpa [Nat.succ_mul] using Nat.add_le_add (ih y hy) (hA z hz)

private theorem fringeInterval_bound (hF : ∀ x ∈ F, x < L) (hLD : L ≤ D + 1) :
    ∀ x ∈ fringeInterval F L D, x ≤ D := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · have := hF x hx
    omega
  · exact (Finset.mem_Icc.mp hx).2

private theorem mem_nsmul_fringeInterval_below (n : ℕ) {x : ℕ} (hx : x < L) :
    x ∈ n • fringeInterval F L D ↔ x ∈ n • F := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      have hzF : z ∈ F := by
        rcases Finset.mem_union.mp hz with hzF | hzI
        · exact hzF
        · have := (Finset.mem_Icc.mp hzI).1
          omega
      exact ⟨y, (ih (by omega)).mp hy, z, hzF, rfl⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, (ih (by omega)).mpr hy, z, Finset.mem_union_left _ hz, rfl⟩

private theorem interval_subset_nsmul (h0 : 0 ∈ F) (hD : 2 * L - 1 ≤ D)
    (hn : 1 ≤ n) : Finset.Icc L (n * D) ⊆ n • fringeInterval F L D := by
  have hzero : 0 ∈ fringeInterval F L D := Finset.mem_union_left _ h0
  have hinterval : Finset.Icc L D ⊆ fringeInterval F L D :=
    fun _ hx => Finset.mem_union_right _ hx
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      change Finset.Icc L (1 * D) ⊆ 1 • fringeInterval F L D
      rwa [Nat.one_mul, one_nsmul]
    | succ n =>
      have ih := ih (Nat.succ_pos n)
      have hbase : D ≤ (n + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos n)
      intro x hx
      obtain ⟨hxL, hxD⟩ := Finset.mem_Icc.mp hx
      rw [succ_nsmul, Finset.mem_add]
      rw [Nat.succ_mul] at hxD
      by_cases hxOld : x ≤ (n + 1) * D
      · exact ⟨x, ih (Finset.mem_Icc.mpr ⟨hxL, hxOld⟩), 0, hzero, Nat.add_zero x⟩
      by_cases hxTop : (n + 1) * D + L ≤ x
      · refine ⟨(n + 1) * D, ih (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
          x - (n + 1) * D, hinterval (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
      · refine ⟨x - L, ih (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          L, hinterval (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), by omega⟩

/-- Exact decomposition of the original sumset into disjoint low and high parts. -/
private theorem nsmul_fringeInterval (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hn : 1 ≤ n) :
    n • fringeInterval F L D = truncatedFringe F L n ∪ Finset.Icc L (n * D) := by
  ext x
  simp only [Finset.mem_union, mem_truncatedFringe, Finset.mem_Icc]
  constructor
  · intro hx
    by_cases hlow : x < L
    · exact Or.inl ⟨(mem_nsmul_fringeInterval_below n hlow).mp hx, hlow⟩
    · exact Or.inr ⟨Nat.le_of_not_gt hlow, nsmul_bound (fringeInterval_bound hF (by omega)) n x hx⟩
  · rintro (⟨hx, hlow⟩ | hx)
    · exact (mem_nsmul_fringeInterval_below n hlow).mpr hx
    · exact interval_subset_nsmul h0 hD hn (Finset.mem_Icc.mpr hx)

private theorem card_nsmul_fringeInterval (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hn : 1 ≤ n) :
    (n • fringeInterval F L D).card = (truncatedFringe F L n).card + (n * D + 1 - L) := by
  rw [nsmul_fringeInterval h0 hF hD hn, Finset.card_union_of_disjoint, Nat.card_Icc]
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    (Nat.not_lt_of_ge (Finset.mem_Icc.mp hy).1) (mem_truncatedFringe.mp hx).2

private theorem card_reflect (hA : ∀ x ∈ A, x ≤ f) : (reflect f A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := hA x hx
  have hy' := hA y hy
  change f - x = f - y at hxy
  omega

private theorem reflect_Icc {a b : ℕ} (ha : a ≤ f) (hb : b ≤ f) :
    reflect f (Finset.Icc a b) = Finset.Icc (f - b) (f - a) := by
  ext x
  simp only [reflect, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    omega
  · intro hx
    exact ⟨f - x, ⟨by omega, by omega⟩, by omega⟩

/-- Reflection sends each exact n-term sum to its reflection around n times the parameter. -/
private theorem nsmul_reflect (hA : ∀ x ∈ A, x ≤ f) (n : ℕ) :
    n • reflect f A = reflect (n * f) (n • A) := by
  induction n with
  | zero =>
    ext x
    simp [reflect, Finset.mem_zero]
  | succ n ih =>
    rw [succ_nsmul, ih, Nat.succ_mul, succ_nsmul]
    ext x
    simp only [reflect, Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      have hna := nsmul_bound hA n a ha
      have hfb := hA b hb
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by omega⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      have hna := nsmul_bound hA n a ha
      have hfb := hA b hb
      exact ⟨n * f - a, ⟨a, ha, rfl⟩, f - b, ⟨b, hb, rfl⟩, by omega⟩

private theorem card_nsmul_reflectedGapset_eq (hF : ∀ x ∈ F, x < L) (hLD : L ≤ D + 1) (n : ℕ) :
    (n • reflectedGapset F L D).card = (n • fringeInterval F L D).card := by
  have hA : ∀ x ∈ fringeInterval F L D, x ≤ D + 1 :=
    fun x hx => Nat.le_succ_of_le (fringeInterval_bound hF (by omega) x hx)
  rw [reflectedGapset, nsmul_reflect hA, card_reflect (nsmul_bound hA n)]

theorem card_nsmul_reflectedGapset (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hn : 1 ≤ n) :
    (n • reflectedGapset F L D).card = (truncatedFringe F L n).card + (n * D + 1 - L) :=
  (card_nsmul_reflectedGapset_eq hF (by omega) n).trans (card_nsmul_fringeInterval h0 hF hD hn)

private theorem reflectedGapset_eq (hLD : L ≤ D) :
    reflectedGapset F L D = Finset.Icc 1 (gapBoundary L D - 1) ∪ reflect (D + 1) F := by
  unfold reflectedGapset fringeInterval
  have hI := reflect_Icc (f := D + 1) (a := L) (b := D) (by omega) (by omega)
  have hupper : D + 1 - L = gapBoundary L D - 1 := by unfold gapBoundary; omega
  unfold reflect at hI ⊢
  rw [Finset.image_union, hI, hupper, Nat.add_sub_cancel_left, Finset.union_comm]

private theorem reflectedGapset_bounds (hF : ∀ x ∈ F, x < L) (hLD : L ≤ D + 1) {x : ℕ}
    (hx : x ∈ reflectedGapset F L D) : 0 < x ∧ x ≤ D + 1 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have := fringeInterval_bound hF hLD a ha
  omega

private theorem gapBoundary_le_of_not_mem (hD : 2 * L - 1 ≤ D) {x : ℕ}
    (hx0 : 0 < x) (hx : x ∉ reflectedGapset F L D) : gapBoundary L D ≤ x := by
  by_contra! h
  apply hx
  rw [reflectedGapset_eq (by omega : L ≤ D)]
  exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- A cofinite additive submonoid whose finite complement is the reflected gapset. -/
def reflectedSemigroup (F : Finset ℕ) (L D : ℕ)
    (hF : ∀ x ∈ F, x < L) (hD : 2 * L - 1 ≤ D) : AddSubmonoid ℕ where
  carrier := (reflectedGapset F L D : Set ℕ)ᶜ
  zero_mem' := fun hx => (Nat.lt_irrefl 0) (reflectedGapset_bounds hF (by omega) hx).1
  add_mem' := by
    intro x y hx hy
    change x ∉ reflectedGapset F L D at hx
    change y ∉ reflectedGapset F L D at hy
    change x + y ∉ reflectedGapset F L D
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa using hx
    have hx' := gapBoundary_le_of_not_mem hD (Nat.pos_of_ne_zero hx0) hx
    have hy' := gapBoundary_le_of_not_mem hD (Nat.pos_of_ne_zero hy0) hy
    intro hxy
    have := (reflectedGapset_bounds hF (by omega) hxy).2
    unfold gapBoundary at hx' hy'
    omega

theorem reflectedGapset_eq_complement (hF : ∀ x ∈ F, x < L) (hD : 2 * L - 1 ≤ D) :
    (reflectedGapset F L D : Set ℕ) = (reflectedSemigroup F L D hF hD : Set ℕ)ᶜ :=
  (compl_compl _).symm

private theorem reflectedSemigroup_conductor (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) :
    IsLeast {c : ℕ | ∀ x, c ≤ x → x ∈ reflectedSemigroup F L D hF hD} (D + 2) := by
  refine ⟨?_, ?_⟩
  · intro x hcx hx
    have := (reflectedGapset_bounds hF (by omega) hx).2
    omega
  · intro c hc
    change ∀ x, c ≤ x → x ∈ reflectedSemigroup F L D hF hD at hc
    by_contra! h
    apply hc (D + 1) (by omega)
    exact Finset.mem_image.mpr ⟨0, Finset.mem_union_left _ h0, Nat.sub_zero _⟩

/-- The endpoint condition makes the gap boundary the actual multiplicity. -/
private theorem reflectedSemigroup_multiplicity (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hmissing : L - 1 ∉ F) :
    IsLeast {x : ℕ | 0 < x ∧ x ∈ reflectedSemigroup F L D hF hD} (gapBoundary L D) := by
  have hLD : L ≤ D := by omega
  refine ⟨⟨by unfold gapBoundary; omega, ?_⟩, ?_⟩
  · change gapBoundary L D ∉ reflectedGapset F L D
    rw [reflectedGapset_eq hLD, Finset.mem_union]
    rintro (hi | hf)
    · have := (Finset.mem_Icc.mp hi).2
      unfold gapBoundary at *
      omega
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hf
      have := hF a ha
      have he : a = L - 1 := by unfold gapBoundary at heq; omega
      exact hmissing (he ▸ ha)
  · intro x hx
    exact gapBoundary_le_of_not_mem hD hx.1 hx.2

private theorem depth_two_of_bounds {m c : ℕ} (hm : m < c) (hc : c ≤ 2 * m) :
    (c + m - 1) / m = 2 := by
  apply Nat.div_eq_of_lt_le <;> omega

/-- Depth is the ceiling of conductor divided by multiplicity. -/
theorem reflectedSemigroup_depth_two (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hmissing : L - 1 ∉ F) :
    IsLeast {x : ℕ | 0 < x ∧ x ∈ reflectedSemigroup F L D hF hD} (gapBoundary L D) ∧
      IsLeast {c : ℕ | ∀ x, c ≤ x → x ∈ reflectedSemigroup F L D hF hD} (D + 2) ∧
      (D + 2 + gapBoundary L D - 1) / gapBoundary L D = 2 := by
  have hL := hF 0 h0
  refine ⟨reflectedSemigroup_multiplicity hF hD hmissing,
    reflectedSemigroup_conductor h0 hF hD, ?_⟩
  apply depth_two_of_bounds <;> unfold gapBoundary <;> omega

private theorem card_reflectedGapset (hF : ∀ x ∈ F, x < L) (hLD : L ≤ D + 1) :
    (reflectedGapset F L D).card = F.card + (D + 1 - L) := by
  rw [reflectedGapset, card_reflect, fringeInterval, Finset.card_union_of_disjoint, Nat.card_Icc]
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hy).1) (hF _ hx)
  · exact fun x hx => Nat.le_succ_of_le (fringeInterval_bound hF (by omega) x hx)

/-- Signed formula in the original Buchweitz definition. -/
private theorem beta_reflectedGapset (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hD : 2 * L - 1 ≤ D) (hn : 1 ≤ n) :
    beta (reflectedGapset F L D) n =
      ((truncatedFringe F L n).card : ℤ) - ((F.card : ℤ) - 1) -
        ((D : ℤ) - 2 * (L : ℤ) + 2 * (F.card : ℤ)) * ((n : ℤ) - 1) := by
  have hLD : L ≤ D + 1 := by omega
  have hnLD : L ≤ n * D + 1 := by
    have := Nat.le_mul_of_pos_left D hn
    omega
  rw [beta, card_nsmul_reflectedGapset h0 hF hD hn, card_reflectedGapset hF hLD]
  simp only [Int.natCast_add, Int.natCast_sub hLD, Int.natCast_sub hnLD,
    Int.natCast_mul, Int.natCast_one]
  ring

/-- In the construction the multiplicity is `L + d` and `D = L + m - 2`. -/
theorem beta_reflectedGapset_construction {d : ℕ} (h0 : 0 ∈ F) (hF : ∀ x ∈ F, x < L)
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    beta (reflectedGapset F L (L + (L + d) - 2)) n =
      ((truncatedFringe F L n).card : ℤ) - ((F.card : ℤ) - 1) -
        ((d : ℤ) + 2 * ((F.card : ℤ) - 1)) * ((n : ℤ) - 1) := by
  have hL := hF 0 h0
  rw [beta_reflectedGapset h0 hF (by omega) hn, Int.natCast_sub (by omega)]
  push_cast
  ring

end D5.S3.Arith.NumericalSemigroups.Buchweitz.GapsetTransfer
