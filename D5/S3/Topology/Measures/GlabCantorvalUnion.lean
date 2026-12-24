/- GID: D5/S3/Topology/Measures/GlabCantorvalUnion
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/GlabCantorvalUnion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two distinct achievable Cantorvals whose union is the interval [0, 9/5]. -/

module

import all D5.S3.Topology.Measures.MarchwickiOddCentre.DigitSeries
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-! The affirmative construction for Głąb and Prus-Wiśniowski's Problem 20. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Topology.Measures.GlabCantorvalUnion

open D5.S3.Topology.Measures.MarchwickiOddCentre

noncomputable section

/-- The exact values of subseries selected by arbitrary subsets of the indices. -/
@[expose] public def subsums (a : ℕ → ℝ) : Set ℝ :=
  {z | ∃ A : Set ℕ, HasSum (fun i : A => a i.val) z}

private def q : ℝ := 1 / 6
private def r : ℝ := 1 / 3
private def T : ℝ := 9 / 5
private def h : ℝ := 6 / 5

private lemma q_pos : 0 < q := by norm_num [q]
private lemma q_lt_one : q < 1 := by norm_num [q]
private lemma r_pos : 0 < r := by norm_num [r]
private lemma T_pos : 0 < T := by norm_num [T]

private def weights : Fin 3 → ℤ := ![4, 3, 2]

/-- The blocks at depth n are (4, 3, 2) times (1/6)^(n+1). -/
public def x : ℕ → ℝ := blockTerm q (fun i => q * (weights i : ℝ))

/-- The head is 6/5 and the remaining terms are one third of the first sequence. -/
public def y : ℕ → ℝ := consTerm h (fun n => r * x n)

private lemma x_pos (n : ℕ) : 0 < x n := by
  have hw : ∀ i : Fin 3, 0 < weights i := by decide
  change 0 < (q * (weights (Nat.divModEquiv 3 n).2 : ℝ)) * q ^ (Nat.divModEquiv 3 n).1
  exact mul_pos (mul_pos q_pos (by exact_mod_cast hw (Nat.divModEquiv 3 n).2)) (pow_pos q_pos _)

private lemma x_sum : HasSum x T := by
  have he : (∑ i : Fin 3, q * (weights i : ℝ)) / (1 - q) = T := by
    norm_num [T, q, weights, Fin.sum_univ_three]
  rw [← he]
  exact blockTerm_hasSum q_pos.le q_lt_one _

private lemma y_pos (n : ℕ) : 0 < y n := by
  cases n with
  | zero => norm_num [y, consTerm, h]
  | succ n => exact mul_pos r_pos (x_pos n)

private lemma y_sum : HasSum y T := by
  have he : h + r * T = T := by norm_num [h, r, T]
  exact he ▸ consTerm_hasSum (h := h) (x_sum.mul_left r)

private abbrev E := subsums x
private abbrev F := subsums y

private abbrev Bits := Fin 3 → Fin 2
private def digit : Bits → ℤ := blockDigit weights

private lemma digit_cases (d : Bits) :
    digit d = 0 ∨ digit d = 2 ∨ digit d = 3 ∨ digit d = 4 ∨
    digit d = 5 ∨ digit d = 6 ∨ digit d = 7 ∨ digit d = 9 := by
  revert d
  decide

private lemma digit_zero : digit (fun _ => 0) = 0 := by decide
private lemma digit_two : digit ![0, 0, 1] = 2 := by decide

private lemma digit_bound (d : Bits) : |(digit d : ℝ)| ≤ 9 := by
  rcases digit_cases d with hd | hd | hd | hd | hd | hd | hd | hd <;> norm_num [hd]

private lemma digit_sparse (d : Bits) : digit d = 0 ∨ (2 : ℝ) ≤ digit d := by
  rcases digit_cases d with hd | hd | hd | hd | hd | hd | hd | hd <;> norm_num [hd]

private def value (w : ℕ → Bits) : ℝ := q * expansion q digit w

private lemma mem_E {z : ℝ} : z ∈ E ↔ ∃ w, value w = z := by
  have hw : ∀ i : Fin 3, 0 ≤ weights i := by decide
  have hm : minkowski 1 (achievement x) = achievement x := by
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      simpa only [Fin.sum_univ_one] using hf 0
    · intro ha
      exact ⟨fun _ => a, fun _ => ha, Fin.sum_univ_one _⟩
  change z ∈ achievement x ↔ _
  rw [← hm]
  exact block_minkowski q_pos.le q_lt_one q_pos.le weights hw 1

private lemma mem_F {z : ℝ} :
    z ∈ F ↔ (∃ a ∈ E, z = r * a) ∨ (∃ a ∈ E, z = h + r * a) := by
  classical
  change z ∈ achievement y ↔ _
  rw [mem_achievement_iff]
  constructor
  · rintro ⟨c, hc⟩
    let d (n : ℕ) := c (n + 1)
    have hd := (countTerm_summable x_sum.summable (fun n => (x_pos n).le) d).hasSum
    have he : countTerm y c = consTerm ((c 0).val * h) (fun n => r * countTerm x d n) := by
      funext n
      cases n with
      | zero => rfl
      | succ n =>
        change ((c (n + 1)).val : ℝ) * (r * x n) = r * (((c (n + 1)).val : ℝ) * x n)
        ring
    have hz := (he ▸ hc).unique (consTerm_hasSum (hd.mul_left r))
    have ha : (∑' n, countTerm x d n) ∈ E := mem_achievement_iff.mpr ⟨d, hd⟩
    have hbit : c 0 = 0 ∨ c 0 = 1 := by have := (c 0).isLt; omega
    rcases hbit with hbit | hbit
    · exact Or.inl ⟨_, ha, by simpa [hbit] using hz⟩
    · exact Or.inr ⟨_, ha, by simpa [hbit] using hz⟩
  · have cons_mem (b : Fin 2) {a : ℝ} (ha : a ∈ E) :
        ∃ c : ℕ → Fin 2, HasSum (countTerm y c) ((b.val : ℝ) * h + r * a) := by
      obtain ⟨d, hd⟩ := mem_achievement_iff.mp ha
      let c : ℕ → Fin 2 := prepend b d
      refine ⟨c, ?_⟩
      convert consTerm_hasSum (h := b.val * h) (hd.mul_left r) using 1
      funext n
      cases n with
      | zero => rfl
      | succ n =>
        change (d n).val * (r * x n) = r * ((d n).val * x n)
        ring
    rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · simpa using cons_mem 0 ha
    · simpa using cons_mem 1 ha

private lemma bound {a : ℕ → ℝ} (ha : HasSum a T) (hp : ∀ n, 0 ≤ a n) :
    subsums a ⊆ Icc 0 T := by
  rintro z ⟨A, hA⟩
  refine ⟨hA.nonneg (fun i : A => hp i.val), ?_⟩
  rw [← hA.tsum_eq, ← ha.tsum_eq]
  exact ha.summable.tsum_subtype_le a A hp

private lemma reflect {a : ℕ → ℝ} (ha : HasSum a T) {z : ℝ} (hz : z ∈ subsums a) :
    T - z ∈ subsums a := by
  classical
  obtain ⟨A, hA⟩ := hz
  refine ⟨Aᶜ, hasSum_subtype_iff_indicator.mpr ?_⟩
  convert ha.sub (hasSum_subtype_iff_indicator.mp hA) using 1
  funext n
  by_cases hn : n ∈ A <;> simp [Set.indicator, hn]

private lemma E_bound : E ⊆ Icc 0 T := bound x_sum fun n => (x_pos n).le
private lemma F_bound : F ⊆ Icc 0 T := bound y_sum fun n => (y_pos n).le

private lemma E_zero : 0 ∈ E :=
  mem_E.mpr ⟨fun _ => fun _ => 0, by simp [value, expansion, digitTerm, digit_zero]⟩

private lemma E_total : T ∈ E := by simpa using reflect x_sum E_zero

private lemma E_compact : IsCompact E := by
  let : TopologicalSpace Bits := ⊥
  let : DiscreteTopology Bits := ⟨rfl⟩
  have he : E = (fun z : ℝ => q * z) '' digitSet q digit := by
    ext z
    rw [mem_E]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, mem_range_self w, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, rfl⟩
  rw [he]
  exact (digitSet_compact q_pos.le q_lt_one digit_bound).image (continuous_const.mul continuous_id)

private lemma F_compact : IsCompact F := by
  have he : F = (fun z : ℝ => r * z) '' E ∪ (fun z : ℝ => h + r * z) '' E := by
    ext z
    rw [mem_F]
    simp only [mem_union, mem_image, eq_comm]
  rw [he]
  exact (E_compact.image (continuous_const.mul continuous_id)).union
    (E_compact.image (continuous_const.add (continuous_const.mul continuous_id)))

private lemma value_head (w : ℕ → Bits) :
    value w = q * (digit (w 0) : ℝ) + q * value (fun n => w (n + 1)) := by
  unfold value
  rw [expansion_head q_pos.le q_lt_one digit_bound w, mul_add]

private lemma prepend_E (d : Bits) {z : ℝ} (hz : z ∈ E) :
    q * (digit d : ℝ) + q * z ∈ E := by
  obtain ⟨w, rfl⟩ := mem_E.mp hz
  exact mem_E.mpr ⟨prepend d w, value_head _⟩

private lemma scale_E (k : ℕ) {z : ℝ} (hz : z ∈ E) : q ^ k * z ∈ E := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    simpa [digit_zero, pow_succ', mul_assoc] using prepend_E (fun _ => 0) ih

private lemma E_two (k : ℕ) : 2 * q ^ (k + 1) ∈ E := by
  have ht : q * 2 ∈ E := by simpa [digit_two] using prepend_E ![0, 0, 1] E_zero
  convert scale_E k ht using 1
  rw [pow_succ]
  ring

private lemma gap_E (k : ℕ) {z : ℝ} (hz : z ∈ Ioo (T * q ^ (k + 1)) (2 * q ^ (k + 1))) :
    z ∉ E := by
  induction k generalizing z with
  | zero =>
    intro he
    obtain ⟨w, rfl⟩ := mem_E.mp he
    have ht := E_bound (mem_E.mpr ⟨_, rfl⟩ : value (fun n => w (n + 1)) ∈ E)
    have heq := value_head w
    rcases digit_sparse (w 0) with hd | hd
    · rw [hd, Int.cast_zero, mul_zero, zero_add] at heq
      have hle := mul_le_mul_of_nonneg_left ht.2 q_pos.le
      simp only [zero_add, pow_one] at hz
      linarith [hz.1]
    · have hle := mul_le_mul_of_nonneg_left hd q_pos.le
      have hn := mul_nonneg q_pos.le ht.1
      simp only [zero_add, pow_one] at hz
      linarith [hz.2]
  | succ k ih =>
    intro he
    obtain ⟨w, rfl⟩ := mem_E.mp he
    have ht : value (fun n => w (n + 1)) ∈ E := mem_E.mpr ⟨_, rfl⟩
    have heq := value_head w
    rcases digit_sparse (w 0) with hd | hd
    · rw [hd, Int.cast_zero, mul_zero, zero_add] at heq
      apply ih _ ht
      rw [heq, pow_succ' q (k + 1), mul_left_comm T, mul_left_comm (2 : ℝ)] at hz
      exact ⟨lt_of_mul_lt_mul_left hz.1 q_pos.le, lt_of_mul_lt_mul_left hz.2 q_pos.le⟩
    · have hn := mul_nonneg q_pos.le (E_bound ht).1
      have hle := mul_le_mul_of_nonneg_left hd q_pos.le
      have hpow : q ^ (k + 1 + 1) ≤ q := by
        rw [pow_succ']
        exact mul_le_of_le_one_right q_pos.le (pow_le_one₀ q_pos.le q_lt_one.le)
      linarith [hz.2]

private def a : ℝ := 2 / 5
private def b : ℝ := 7 / 5

private lemma I_in_E : Icc a b ⊆ E := by
  intro z hz
  have hz' : z - a ∈ Icc (0 : ℝ) 1 := by
    have ⟨hl, hu⟩ := hz
    constructor <;> norm_num [a, b] at * <;> linarith
  obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (by decide : 1 < 6) hz'
  have hdigit : ∀ i : Fin 6, ∃ v : Bits, digit v = (i.val : ℤ) + 2 := by decide
  choose w hw using fun n => hdigit (d n)
  refine mem_E.mpr ⟨w, ?_⟩
  have hgeo := (hasSum_geometric_of_lt_one q_pos.le q_lt_one).mul_left (2 * q)
  have hterm (n : ℕ) :
      q * digitTerm q digit w n = Real.ofDigitsTerm d n + (2 * q) * q ^ n := by
    simp only [digitTerm, hw, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Real.ofDigitsTerm,
      Nat.cast_ofNat, ← inv_pow]
    rw [pow_succ']
    have hq : (6 : ℝ)⁻¹ = q := by norm_num [q]
    rw [hq]
    ring
  unfold value expansion
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [Real.summable_ofDigitsTerm.tsum_add hgeo.summable, ← Real.ofDigits, hd, hgeo.tsum_eq]
  norm_num [q, a]

private lemma scaled_I {s z : ℝ} (hs : 0 < s) (hz : z ∈ Icc (s * a) (s * b)) :
    ∃ u ∈ Icc a b, z = s * u := by
  refine ⟨z / s, ⟨(le_div_iff₀ hs).mpr ?_, (div_le_iff₀ hs).mpr ?_⟩, ?_⟩
  · simpa [mul_comm] using hz.1
  · simpa [mul_comm] using hz.2
  · field_simp

private lemma band (k : ℕ) : Icc (q ^ (k + 1) * a) (q ^ k * b) ⊆ E ∪ F := by
  intro z hz
  have hp := pow_pos q_pos k
  by_cases hleft : z ≤ q ^ (k + 1) * b
  · obtain ⟨u, hu, rfl⟩ := scaled_I (pow_pos q_pos (k + 1)) ⟨hz.1, hleft⟩
    exact Or.inl (scale_E _ (I_in_E hu))
  by_cases hmiddle : z ≤ (r * q ^ k) * b
  · have hlow : (r * q ^ k) * a ≤ q ^ (k + 1) * b := by
      rw [pow_succ]
      nlinarith only [hp, show r * a ≤ q * b by norm_num [q, r, a, b]]
    obtain ⟨u, hu, rfl⟩ := scaled_I (mul_pos r_pos hp) ⟨hlow.trans (le_of_not_ge hleft), hmiddle⟩
    exact Or.inr (mem_F.mpr (Or.inl ⟨_, scale_E k (I_in_E hu), mul_assoc _ _ _⟩))
  · have hlow : q ^ k * a ≤ (r * q ^ k) * b := by
      nlinarith only [hp, show a ≤ r * b by norm_num [r, a, b]]
    obtain ⟨u, hu, rfl⟩ := scaled_I hp ⟨hlow.trans (le_of_not_ge hmiddle), hz.2⟩
    exact Or.inl (scale_E k (I_in_E hu))

private lemma lower_cover : Icc 0 b ⊆ E ∪ F := by
  intro z hz
  by_cases hzero : z = 0
  · exact Or.inl (hzero ▸ E_zero)
  have hpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hzero)
  have ht : Tendsto (fun k : ℕ => q ^ (k + 1) * a) atTop (𝓝 0) := by
    simpa [pow_succ, mul_assoc] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).mul_const (q * a)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  let P (k : ℕ) := q ^ (k + 1) * a ≤ z
  have hex : ∃ k, P k := ⟨k, hk.le⟩
  have hmin := Nat.find_spec hex
  apply band (Nat.find hex)
  refine ⟨hmin, ?_⟩
  cases heq : Nat.find hex with
  | zero => simpa using hz.2
  | succ j =>
    have hj := Nat.find_min hex (show j < Nat.find hex by omega)
    have h' : z ≤ q ^ (j + 1) * a := le_of_not_ge hj
    exact h'.trans (mul_le_mul_of_nonneg_left (by norm_num [a, b]) (pow_nonneg q_pos.le _))

private lemma union_eq : E ∪ F = Icc 0 T := by
  apply Subset.antisymm (union_subset E_bound F_bound)
  intro z hz
  by_cases hlow : z ≤ b
  · exact lower_cover ⟨hz.1, hlow⟩
  have hr : T - z ∈ Icc 0 b := by
    refine ⟨sub_nonneg.mpr hz.2, ?_⟩
    have hb : T ≤ b + b := by norm_num [T, b]
    linarith
  rcases lower_cover hr with he | hf
  · exact Or.inl (by simpa using reflect x_sum he)
  · exact Or.inr (by simpa using reflect y_sum hf)

private lemma distinct : E ≠ F := by
  intro heq
  have he : (9 / 10 : ℝ) ∈ E := I_in_E (by constructor <;> norm_num [a, b])
  rw [heq] at he
  rcases mem_F.mp he with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · have hu := (E_bound hz).2
    norm_num [T, r] at *
    linarith
  · have hl := (E_bound hz).1
    norm_num [h, r] at he
    linarith

/-- The bounded complementary component between two points of the set. -/
@[expose] public def BoundedGap (A : Set ℝ) (u v : ℝ) : Prop :=
  u < v ∧ u ∈ A ∧ v ∈ A ∧ Ioo u v ⊆ Aᶜ

/-- Every finite endpoint of a complementary component is approached by other bounded
gaps and by nondegenerate connected components. The least and greatest points are the
endpoints of the two exterior rays. All approximating components lie in the neighborhood. -/
@[expose] public def IsCantorval (A : Set ℝ) : Prop :=
  IsCompact A ∧ (∃ u v, BoundedGap A u v) ∧
  (∀ u v, BoundedGap A u v → ∀ p ∈ ({u, v} : Set ℝ), ∀ ε > 0,
    (∃ l m, BoundedGap A l m ∧ Icc l m ⊆ Ioo (p - ε) (p + ε) ∧ (l, m) ≠ (u, v)) ∧
    (∃ z ∈ A, (connectedComponentIn A z).Nontrivial ∧
      connectedComponentIn A z ⊆ Ioo (p - ε) (p + ε))) ∧
  (∀ p, IsLeast A p ∨ IsGreatest A p → ∀ ε > 0,
    (∃ l m, BoundedGap A l m ∧ Icc l m ⊆ Ioo (p - ε) (p + ε)) ∧
    (∃ z ∈ A, (connectedComponentIn A z).Nontrivial ∧
      connectedComponentIn A z ⊆ Ioo (p - ε) (p + ε)))

/-- Two bounded gaps bracketing an interval all lie inside the window. -/
private def WindowPattern (A : Set ℝ) (L U : ℝ) : Prop :=
  ∃ l m c d e f, L < l ∧ m < c ∧ c < d ∧ d < e ∧ f < U ∧
    BoundedGap A l m ∧ Icc c d ⊆ A ∧ BoundedGap A e f

private lemma E_pattern (ε : ℝ) (hε : 0 < ε) : WindowPattern E 0 ε := by
  have ht : Tendsto (fun k : ℕ => 2 * q ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).const_mul (2 * q)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let s := q ^ (k + 1)
  have hs : 0 < s := pow_pos q_pos _
  have gap (j : ℕ) : BoundedGap E (T * q ^ (j + 1)) (2 * q ^ (j + 1)) :=
    ⟨mul_lt_mul_of_pos_right (by norm_num [T]) (pow_pos q_pos _),
      by simpa [mul_comm] using scale_E (j + 1) E_total, E_two j, fun _ hz => gap_E j hz⟩
  refine ⟨T * q ^ (k + 1 + 1), 2 * q ^ (k + 1 + 1), s * a, s * b, T * s, 2 * s,
    mul_pos T_pos (pow_pos q_pos _), ?_, ?_, ?_, hk, gap (k + 1), ?_, gap k⟩
  · rw [pow_succ]
    change 2 * (s * q) < s * a
    nlinarith only [hs, show 2 * q < a by norm_num [q, a]]
  · exact mul_lt_mul_of_pos_left (by norm_num [a, b]) hs
  · rw [mul_comm T s]
    exact mul_lt_mul_of_pos_left (by norm_num [T, b]) hs
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := scaled_I hs hz
    exact scale_E (k + 1) (I_in_E hw)

private lemma mem_affine {s p z : ℝ} (hs : 0 < s) :
    z ∈ (fun w : ℝ => p + s * w) '' E ↔ (z - p) / s ∈ E := by
  have he : p + s * ((z - p) / s) = z := by field_simp; ring
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1
    simp [hs.ne']
  · intro hz
    exact ⟨_, hz, he⟩

private def HasCylinders (A : Set ℝ) (s : ℝ) : Prop :=
  ∃ P : Finset ℝ, ∀ z : ℝ, z ∈ A ↔ ∃ p ∈ P, ∃ w ∈ E, z = p + s * w

private lemma digit_head_mem {z : ℝ} :
    z ∈ E ↔ ∃ d : Bits, ∃ w ∈ E, z = q * (digit d : ℝ) + q * w := by
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := mem_E.mp hz
    exact ⟨w 0, _, mem_E.mpr ⟨_, rfl⟩, value_head w⟩
  · rintro ⟨d, w, hw, rfl⟩
    exact prepend_E d hw

private lemma E_cylinders (k : ℕ) : HasCylinders E (q ^ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨{0}, fun z => ?_⟩
    simp
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(Finset.univ.product P).image (fun d : Bits × ℝ => q * (digit d.1 : ℝ) + q * d.2),
      fun z => ?_⟩
    simp only [Finset.mem_image, Prod.exists]
    constructor
    · intro hz
      obtain ⟨d, w, hw, rfl⟩ := digit_head_mem.mp hz
      obtain ⟨p, hp, u, hu, rfl⟩ := (hP w).mp hw
      exact ⟨_, ⟨d, p, Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩,
        u, hu, by rw [pow_succ']; ring⟩
    · rintro ⟨_, ⟨d, p, hp, rfl⟩, u, hu, rfl⟩
      have hw := (hP (p + q ^ k * u)).mpr ⟨p, (Finset.mem_product.mp hp).2, u, hu, rfl⟩
      refine digit_head_mem.mpr ⟨d, _, hw, ?_⟩
      rw [pow_succ']
      ring

private lemma F_cylinders (k : ℕ) : HasCylinders F (r * q ^ k) := by
  classical
  obtain ⟨P, hP⟩ := E_cylinders k
  refine ⟨P.image (fun p => r * p) ∪ P.image (fun p => h + r * p), fun z => ?_⟩
  constructor
  · intro hz
    rcases mem_F.mp hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨p, hp, u, hu, rfl⟩ := (hP w).mp hw
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), u, hu, by ring⟩
    · obtain ⟨p, hp, u, hu, rfl⟩ := (hP w).mp hw
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), u, hu, by ring⟩
  · rintro ⟨p, hp, w, hw, rfl⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_F.mpr (Or.inl ⟨_, (hP _).mpr ⟨v, hv, w, hw, rfl⟩, by ring⟩)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_F.mpr (Or.inr ⟨_, (hP _).mpr ⟨v, hv, w, hw, rfl⟩, by ring⟩)

private lemma local_cylinder {A : Set ℝ} {u v s : ℝ} (hg : BoundedGap A u v)
    (hs : 0 < s) (hsmall : s * T < v - u) (hc : HasCylinders A s) :
    ∃ δ > 0, ∀ z ∈ Ioo (v - δ) (v + δ), z ∈ A ↔ (z - v) / s ∈ E := by
  classical
  obtain ⟨P, hP⟩ := hc
  have ends (p : ℝ) (hp : p ∈ P) : p ∈ A ∧ p + s * T ∈ A :=
    ⟨(hP p).mpr ⟨p, hp, 0, E_zero, by simp⟩, (hP _).mpr ⟨p, hp, T, E_total, rfl⟩⟩
  have hull {p w : ℝ} (hw : w ∈ E) :
      p + s * w ∈ Icc p (p + s * T) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hs.le (E_bound hw).1),
      add_le_add_right (mul_le_mul_of_nonneg_left (E_bound hw).2 hs.le) p⟩
  have unique (p : ℝ) (hp : p ∈ P) (hv : v ∈ Icc p (p + s * T)) : p = v := by
    by_contra hne
    exact hg.2.2.2 ⟨by linarith only [hv.2, hsmall], lt_of_le_of_ne hv.1 hne⟩ (ends p hp).1
  have hvP : v ∈ P := by
    obtain ⟨p, hp, w, hw, he⟩ := (hP v).mp hg.2.2.1
    have hv : v ∈ Icc p (p + s * T) := he ▸ hull hw
    exact unique p hp hv ▸ hp
  let C : Set ℝ := ⋃ p ∈ P.erase v, Icc p (p + s * T)
  have hC : IsClosed C := isClosed_biUnion_finset (fun _ _ => isClosed_Icc)
  have hvC : v ∈ Cᶜ := by
    intro hv
    obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp hv
    exact (Finset.mem_erase.mp hp).1 (unique p (Finset.mem_of_mem_erase hp) hmem)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl v hvC
  refine ⟨δ, hδ, fun z hz => ⟨?_, ?_⟩⟩
  · intro hzA
    obtain ⟨p, hp, w, hw, he⟩ := (hP z).mp hzA
    have hzC : z ∈ Cᶜ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hpv : p = v := by
      by_contra hne
      exact hzC (mem_iUnion₂.mpr ⟨p, Finset.mem_erase.mpr ⟨hne, hp⟩, he ▸ hull hw⟩)
    subst p
    exact (mem_affine hs).mp ⟨w, hw, he.symm⟩
  · intro hzE
    obtain ⟨w, hw, he⟩ := (mem_affine hs).mpr hzE
    exact (hP z).mpr ⟨v, hvP, w, hw, he.symm⟩

private lemma lift_pattern {A : Set ℝ} {v s δ ε : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hε : 0 < ε) (hlocal : ∀ z ∈ Ioo (v - δ) (v + δ), z ∈ A ↔ (z - v) / s ∈ E) :
    WindowPattern A v (v + ε) := by
  let η := min δ ε / s
  let f (w : ℝ) := v + s * w
  have hη : 0 < η := div_pos (lt_min hδ hε) hs
  obtain ⟨l, m, c, d, e, g, hl, hmc, hcd, hde, hg, h₁, hI, h₂⟩ := E_pattern η hη
  have hf : StrictMono f := fun _ _ hlt => add_lt_add_right (mul_lt_mul_of_pos_left hlt hs) v
  have hgδ : f g < v + δ := by
    have hb := (lt_div_iff₀ hs).mp hg
    dsimp [f]
    linarith only [hb, min_le_left δ ε]
  have hgε : f g < v + ε := by
    have hb := (lt_div_iff₀ hs).mp hg
    dsimp [f]
    linarith only [hb, min_le_right δ ε]
  have hl' : v < f l := by simpa [f] using hf hl
  have loc (z : ℝ) (hz : z ∈ Icc (f l) (f g)) : z ∈ A ↔ (z - v) / s ∈ E :=
    hlocal z ⟨by linarith [hz.1], hz.2.trans_lt hgδ⟩
  have inv (w : ℝ) : (f w - v) / s = w := by simp [f, hs.ne']
  have lift_gap {i j : ℝ} (hi : l ≤ i) (hj : j ≤ g) (hgap : BoundedGap E i j) :
      BoundedGap A (f i) (f j) := by
    obtain ⟨hij, hiE, hjE, hgap⟩ := hgap
    refine ⟨hf hij, (loc _ ⟨hf.monotone hi, hf.monotone (hij.le.trans hj)⟩).mpr (by rw [inv i]; exact hiE),
      (loc _ ⟨hf.monotone (hi.trans hij.le), hf.monotone hj⟩).mpr (by rw [inv j]; exact hjE), ?_⟩
    intro z hz hzA
    have hzE := (loc z ⟨(hf.monotone hi).trans hz.1.le, hz.2.le.trans (hf.monotone hj)⟩).mp hzA
    apply hgap _ hzE
    exact ⟨(lt_div_iff₀ hs).mpr (by dsimp [f] at hz; linarith [hz.1]),
      (div_lt_iff₀ hs).mpr (by dsimp [f] at hz; linarith [hz.2])⟩
  refine ⟨f l, f m, f c, f d, f e, f g, hl', hf hmc, hf hcd, hf hde, hgε,
    lift_gap le_rfl (by linarith [h₂.1]) h₁, ?_, lift_gap (by linarith [h₁.1]) le_rfl h₂⟩
  intro z hz
  apply (loc z ⟨(hf.monotone (by linarith [h₁.1] : l ≤ c)).trans hz.1,
    hz.2.trans (hf.monotone (by linarith [h₂.1] : d ≤ g))⟩).mpr
  apply hI
  exact ⟨(le_div_iff₀ hs).mpr (by dsimp [f] at hz; linarith [hz.1]),
    (div_le_iff₀ hs).mpr (by dsimp [f] at hz; linarith [hz.2])⟩

private lemma mirror_pattern {A : Set ℝ} (hA : ∀ z ∈ A, T - z ∈ A) {L U : ℝ}
    (hp : WindowPattern A L U) : WindowPattern A (T - U) (T - L) := by
  obtain ⟨l, m, c, d, e, f, hl, hmc, hcd, hde, hf, hg₁, hI, hg₂⟩ := hp
  have mirror_gap {i j : ℝ} (hg : BoundedGap A i j) : BoundedGap A (T - j) (T - i) := by
    refine ⟨by linarith [hg.1], hA _ hg.2.2.1, hA _ hg.2.1, ?_⟩
    intro z hz hzA
    exact hg.2.2.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩ (hA _ hzA)
  refine ⟨T - f, T - e, T - d, T - c, T - m, T - l,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    mirror_gap hg₂, ?_, mirror_gap hg₁⟩
  intro z hz
  simpa using hA (T - z) (hI ⟨by linarith [hz.2], by linarith [hz.1]⟩)

/-- The interval in the window belongs to a component confined by the flanking gaps. -/
private lemma WindowPattern.component {A : Set ℝ} {L U : ℝ} (hp : WindowPattern A L U) :
    ∃ z ∈ A, (connectedComponentIn A z).Nontrivial ∧ connectedComponentIn A z ⊆ Ioo L U := by
  obtain ⟨l, m, c, d, e, f, hl, hmc, hcd, hde, hf, hg₁, hI, hg₂⟩ := hp
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
  have hsub := isPreconnected_Icc.subset_connectedComponentIn hc hI
  have hC := isPreconnected_connectedComponentIn (F := A) (x := c) |>.ordConnected
  have hm₁ : (l + m) / 2 ∉ A := hg₁.2.2.2 ⟨by linarith [hg₁.1], by linarith [hg₁.1]⟩
  have hm₂ : (e + f) / 2 ∉ A := hg₂.2.2.2 ⟨by linarith [hg₂.1], by linarith [hg₂.1]⟩
  refine ⟨c, hI hc, ⟨c, hsub hc, d, hsub ⟨hcd.le, le_rfl⟩, hcd.ne⟩, ?_⟩
  intro z hz
  constructor
  · by_contra! h
    exact hm₁ (connectedComponentIn_subset A c
      (hC.out hz (hsub hc) ⟨by linarith [hg₁.1], by linarith [hg₁.1]⟩))
  · by_contra! h
    exact hm₂ (connectedComponentIn_subset A c
      (hC.out (hsub hc) hz ⟨by linarith [hg₂.1], by linarith [hg₂.1]⟩))

private lemma cantorval_of_cylinders {A : Set ℝ} (hcompact : IsCompact A)
    (hgap : ∃ u v, BoundedGap A u v)
    (hrefl : ∀ z ∈ A, T - z ∈ A) (hmin : IsLeast A 0)
    (near_zero : ∀ ε > 0, WindowPattern A 0 ε)
    (small : ∀ η > 0, ∃ s > 0, s * T < η ∧ HasCylinders A s) :
    IsCantorval A := by
  have hmax : IsGreatest A T :=
    ⟨by simpa using hrefl 0 hmin.1, fun _ hz => sub_nonneg.mp (hmin.2 (hrefl _ hz))⟩
  refine ⟨hcompact, hgap, ?_, ?exterior⟩
  case exterior =>
    intro p hp ε hε
    obtain ⟨L, U, hpat, hsub⟩ : ∃ L U, WindowPattern A L U ∧
        Ioo L U ⊆ Ioo (p - ε) (p + ε) := by
      rcases hp with hp | hp
      · rw [← hmin.unique hp]
        exact ⟨0, ε, near_zero ε hε, fun _ hz => ⟨by linarith [hz.1], by simpa using hz.2⟩⟩
      · rw [← hmax.unique hp]
        exact ⟨T - ε, T - 0, mirror_pattern hrefl (near_zero ε hε),
          fun _ hz => ⟨hz.1, by linarith [hz.2]⟩⟩
    obtain ⟨z, hz, hn, hC⟩ := hpat.component
    obtain ⟨l, m, c, d, e, f, hl, hmc, hcd, hde, hf, hg₁, _, hg₂⟩ := hpat
    refine ⟨⟨l, m, hg₁, ?_⟩, z, hz, hn, hC.trans hsub⟩
    intro w hw
    exact hsub ⟨hl.trans_le hw.1, by linarith [hw.2, hg₂.1]⟩
  have right_pattern (u v ε : ℝ) (hg : BoundedGap A u v) (hε : 0 < ε) :
      WindowPattern A v (v + ε) := by
    obtain ⟨s, hs, hdiam, hc⟩ := small (v - u) (sub_pos.mpr hg.1)
    obtain ⟨δ, hδ, hloc⟩ := local_cylinder hg hs hdiam hc
    exact lift_pattern hs hδ hε hloc
  intro u v hg p hp ε hε
  have hp' : p = u ∨ p = v := by simpa using hp
  rcases hp' with hp' | hp'
  · subst p
    have hmirror : BoundedGap A (T - v) (T - u) := by
      refine ⟨by linarith [hg.1], hrefl _ hg.2.2.1, hrefl _ hg.2.1, ?_⟩
      intro z hz hzA
      exact hg.2.2.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩ (hrefl _ hzA)
    have hpat : WindowPattern A (u - ε) u := by
      convert mirror_pattern hrefl (right_pattern _ _ ε hmirror hε) using 1 <;> ring
    obtain ⟨z, hz, hn, hC⟩ := hpat.component
    obtain ⟨l, m, c, d, e, f, hl, hmc, hcd, hde, hf, hg₁, _, hg₂⟩ := hpat
    refine ⟨⟨l, m, hg₁, ?_, ?_⟩, z, hz, hn, hC.trans (fun _ hz => ⟨hz.1, by linarith [hz.2]⟩)⟩
    · intro w hw
      exact ⟨hl.trans_le hw.1, by linarith [hw.2, hg₂.1]⟩
    · intro he
      have hl' := congrArg Prod.fst he
      dsimp at hl'
      linarith [hg₁.1, hg₂.1]
  · subst p
    have hpat := right_pattern u v ε hg hε
    obtain ⟨z, hz, hn, hC⟩ := hpat.component
    obtain ⟨l, m, c, d, e, f, hl, hmc, hcd, hde, hf, hg₁, _, hg₂⟩ := hpat
    refine ⟨⟨l, m, hg₁, ?_, ?_⟩, z, hz, hn, hC.trans (fun _ hz => ⟨by linarith [hz.1], hz.2⟩)⟩
    · intro w hw
      exact ⟨by linarith [hw.1], by linarith [hw.2, hg₂.1]⟩
    · intro he
      have hl' := congrArg Prod.fst he
      dsimp at hl'
      linarith [hg.1]

private lemma cantorval_scaled {A : Set ℝ} (hc : IsCompact A)
    (hgap : ∃ u v, BoundedGap A u v) (hr : ∀ z ∈ A, T - z ∈ A)
    (hmin : IsLeast A 0) (near_zero : ∀ ε > 0, WindowPattern A 0 ε)
    {s : ℝ} (hs : 0 < s) (hC : ∀ k : ℕ, HasCylinders A (s * q ^ k)) : IsCantorval A := by
  apply cantorval_of_cylinders hc hgap hr hmin near_zero
  intro η hη
  have ht : Tendsto (fun k : ℕ => (s * q ^ k) * T) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).const_mul s).mul_const T
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨s * q ^ k, mul_pos hs (pow_pos q_pos _), hk, hC k⟩

private lemma E_has_gap : ∃ u v, BoundedGap E u v := by
  obtain ⟨l, m, _, _, _, _, _, _, _, _, _, hg, _, _⟩ := E_pattern 1 one_pos
  exact ⟨l, m, hg⟩

private lemma F_has_gap : ∃ u v, BoundedGap F u v := by
  refine ⟨r * T, h, by norm_num [r, T, h], ?_, ?_, ?_⟩
  · exact mem_F.mpr (Or.inl ⟨T, E_total, rfl⟩)
  · exact mem_F.mpr (Or.inr ⟨0, E_zero, by simp⟩)
  · intro z hz hzF
    rcases mem_F.mp hzF with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
    · exact (not_le_of_gt hz.1) (he ▸ mul_le_mul_of_nonneg_left (E_bound hw).2 r_pos.le)
    · exact (not_le_of_gt hz.2) (he ▸ le_add_of_nonneg_right (mul_nonneg r_pos.le (E_bound hw).1))

private lemma F_pattern (ε : ℝ) (hε : 0 < ε) : WindowPattern F 0 ε := by
  rw [← zero_add ε]
  apply lift_pattern (s := r) (δ := h) r_pos (by norm_num [h]) hε
  intro z hz
  rw [sub_zero, mem_F]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · simpa [r_pos.ne'] using hw
    · have hle : h ≤ h + r * w := le_add_of_nonneg_right (mul_nonneg r_pos.le (E_bound hw).1)
      exact (hle.not_gt (by simpa only [zero_add] using hz.2)).elim
  · intro hzE
    exact Or.inl ⟨z / r, hzE, by rw [mul_comm, div_mul_cancel₀ _ r_pos.ne']⟩

/-- The explicit achievement sets give an affirmative answer to Problem 20. -/
public theorem result :
    (∀ n, 0 < x n) ∧ (∀ n, 0 < y n) ∧ HasSum x (9 / 5) ∧ HasSum y (9 / 5) ∧
      IsCantorval (subsums x) ∧ IsCantorval (subsums y) ∧
      subsums x ≠ subsums y ∧ subsums x ∪ subsums y = Icc 0 (9 / 5) := by
  refine ⟨x_pos, y_pos, x_sum, y_sum, ?_, ?_, distinct, union_eq⟩
  · exact cantorval_scaled E_compact E_has_gap (fun _ hz => reflect x_sum hz)
      ⟨E_zero, fun _ hz => (E_bound hz).1⟩ E_pattern (s := 1) one_pos
      (fun k => by simpa using E_cylinders k)
  · have hz : 0 ∈ F := mem_F.mpr (Or.inl ⟨0, E_zero, by simp⟩)
    exact cantorval_scaled F_compact F_has_gap (fun _ hz => reflect y_sum hz)
      ⟨hz, fun _ hz => (F_bound hz).1⟩ F_pattern r_pos F_cylinders

end
end D5.S3.Topology.Measures.GlabCantorvalUnion
