/- GID: D5/S3/Arith/Additive/HooshmandQuestion332
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HooshmandQuestion332
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Positive finite and countably infinite stable subindices of open real sets. -/

import D5.S3.Arith.Additive.HooshmandG1Refutation
import Mathlib.Analysis.Real.Cardinality

/-! # Hooshmand's Question 3.32

Separated rational intervals realize prescribed finite difference complements.
Intervals based at powers of four admit infinite maximal packings only.
-/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.HooshmandQuestion332

open Set Cardinal HooshmandG1Refutation
open scoped Pointwise

private theorem direct_iff (A B : Set ℝ) :
    direct (G := Multiplicative ℝ) A B ↔
      ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b - c ∉ A - A := by
  constructor
  · intro h b hb c hc hne hd
    obtain ⟨a, ha, a', ha', he⟩ := Set.mem_sub.mp hd
    have hp : a' + b = a + c := by linarith
    have heq := h (a₁ := (⟨a', ha'⟩, ⟨b, hb⟩)) (a₂ := (⟨a, ha⟩, ⟨c, hc⟩)) hp
    exact hne (congrArg (fun p : A × B => (p.2 : ℝ)) heq)
  · rintro h ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨c, hc⟩⟩ hp
    change a.toAdd + b.toAdd = a'.toAdd + c.toAdd at hp
    have he : b.toAdd = c.toAdd := by
      by_contra hn
      exact h b.toAdd hb c.toAdd hc hn (Set.mem_sub.mpr ⟨a'.toAdd, ha', a.toAdd, ha, by linarith⟩)
    exact Prod.ext (Subtype.ext (show a.toAdd = a'.toAdd by linarith)) (Subtype.ext he)

private theorem exists_subfactor (A : Set ℝ) :
    ∃ B : Set ℝ, rightSubfactor (G := Multiplicative ℝ) A B := by
  let S : Set (Set ℝ) := {B | direct (G := Multiplicative ℝ) A B}
  obtain ⟨B, hB⟩ := zorn_subset S (by
    intro C hC hc
    refine ⟨⋃₀ C, (direct_iff _ _).mpr ?_, fun D hD => subset_sUnion_of_mem hD⟩
    intro b hb c hc' hne
    obtain ⟨U, hU, hbU⟩ := mem_sUnion.mp hb
    obtain ⟨V, hV, hcV⟩ := mem_sUnion.mp hc'
    rcases hc.total hU hV with hUV | hVU
    · exact (direct_iff _ _).mp (hC hV) b (hUV hbU) c hcV hne
    · exact (direct_iff _ _).mp (hC hU) b hbU c (hVU hcV) hne)
  exact ⟨B, hB.prop, fun C hBC hC => hB.le_of_ge hC hBC⟩

private theorem subfactor_nonempty {A B : Set ℝ}
    (h : rightSubfactor (G := Multiplicative ℝ) A B) : B.Nonempty := by
  by_contra hn
  have hd : direct (G := Multiplicative ℝ) A ({0} : Set ℝ) :=
    (direct_iff _ _).mpr (by
      intro b hb c hc hne
      exact (hne ((mem_singleton_iff.mp hb).trans (mem_singleton_iff.mp hc).symm)).elim)
  exact hn ⟨0, h.2 ({0} : Set ℝ) (fun x hx => (hn ⟨x, hx⟩).elim) hd (mem_singleton (0 : ℝ))⟩

private theorem uncountable_of_interval {A : Set ℝ}
    (h : ∃ l u : ℝ, l < u ∧ Ioo l u ⊆ A) : ¬ A.Countable := by
  obtain ⟨l, u, hlu, hs⟩ := h
  intro hc
  exact (not_le_of_gt hlu) (Real.Ioo_countable_iff.mp (hc.mono hs))

private def forbidden (n : ℕ) : Set ℝ :=
  (fun z : ℤ => (z : ℝ)) '' (Ioo (-(n : ℤ)) (n : ℤ) \ {0})

private theorem mem_forbidden {n : ℕ} {x : ℝ} :
    x ∈ forbidden n ↔ ∃ z : ℤ, -(n : ℤ) < z ∧ z < n ∧ z ≠ 0 ∧ (z : ℝ) = x := by
  simp only [forbidden, mem_image, mem_sdiff, mem_Ioo, mem_singleton_iff]
  aesop

private theorem forbidden_finite (n : ℕ) : (forbidden n).Finite :=
  ((Set.finite_Ioo _ _).sdiff : (Ioo (-(n : ℤ)) (n : ℤ) \ {0}).Finite).image _

private theorem forbidden_neg {n : ℕ} {x : ℝ} (hx : x ∈ forbidden n) :
    -x ∈ forbidden n := by
  obtain ⟨z, h₁, h₂, h₃, hz⟩ := mem_forbidden.mp hx
  exact mem_forbidden.mpr ⟨-z, by omega, by omega, neg_ne_zero.mpr h₃, by simp [hz]⟩

private theorem forbidden_bounds {n : ℕ} {x : ℝ} (hx : x ∈ forbidden n) :
    -(n : ℝ) < x ∧ x < n ∧ 1 ≤ |x| := by
  obtain ⟨z, h₁, h₂, h₃, rfl⟩ := mem_forbidden.mp hx
  refine ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, ?_⟩
  rw [← Int.cast_abs]
  exact_mod_cast (Int.one_le_abs h₃)

private def admissible (n : ℕ) :=
  {p : ℚ × ℚ // 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 / 4 ∧
    Ioo ((p.1 : ℝ) - p.2) ((p.1 : ℝ) + p.2) ⊆ (forbidden n)ᶜ}

private theorem rational_cover (n : ℕ) {x : ℝ} (hx : x ∉ forbidden n) :
    ∃ p : admissible n, x ∈ Ioo ((p.val.1 : ℝ) - p.val.2) ((p.val.1 : ℝ) + p.val.2) := by
  have ho : IsOpen (forbidden n)ᶜ := (forbidden_finite n).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho x hx
  let δ : ℝ := min (ε / 4) (1 / 16)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show δ < 2 * δ by linarith)
  refine ⟨⟨(q, r), ?_, ?_, ?_⟩, ?_, ?_⟩
  · linarith
  · linarith
  · intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · linarith
  · linarith

private def endpoint (n : ℕ) (q r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => endpoint n q r j + n + 1 + max 0 (-(q j)) + max 0 (q j) + r j

private def start (n : ℕ) (q r : ℕ → ℝ) (j : ℕ) : ℝ :=
  endpoint n q r j + n + 1 + max 0 (-(q j))

private def block (n : ℕ) (q r : ℕ → ℝ) (j : ℕ) : Set ℝ :=
  Ioo (start n q r j) (start n q r j + r j) ∪
    Ioo (start n q r j + q j) (start n q r j + q j + r j)

private theorem block_bounds (n : ℕ) (q r : ℕ → ℝ) (j : ℕ) {x : ℝ}
    (hx : x ∈ block n q r j) :
    endpoint n q r j + n + 1 < x ∧ x < endpoint n q r (j+1) := by
  have h₁ := le_max_left 0 (-(q j))
  have h₂ := le_max_right 0 (-(q j))
  have h₃ := le_max_left 0 (q j)
  have h₄ := le_max_right 0 (q j)
  rcases hx with hx | hx <;>
    change _ < x ∧ x < _ at hx <;>
    simp only [start, endpoint] at hx ⊢ <;> constructor <;> linarith [hx.1, hx.2]

private theorem within_block {n : ℕ} (q r : ℕ → ℝ) (j : ℕ)
    (hr : r j < 1 / 4)
    (hq : Ioo (q j - r j) (q j + r j) ⊆ (forbidden n)ᶜ)
    {x y : ℝ} (hx : x ∈ block n q r j) (hy : y ∈ block n q r j) :
    x - y ∉ forbidden n := by
  intro hf
  have h := (forbidden_bounds hf).2.2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have ha : |x-y| < 1 := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    linarith
  · have hh : y-x ∈ forbidden n := by simpa using forbidden_neg hf
    exact hq (show y-x ∈ Ioo (q j-r j) (q j+r j) from
      ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩) hh
  · exact hq (show x-y ∈ Ioo (q j-r j) (q j+r j) from
      ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) hf
  · have ha : |x-y| < 1 := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    linarith

private theorem finite_witness (n : ℕ) :
    ∃ A : Set ℝ, IsOpen A ∧ (∀ t : ℝ, ∃ a ∈ A, t < a) ∧
      (∃ l u : ℝ, l < u ∧ Ioo l u ⊆ A) ∧ A - A = (forbidden n)ᶜ := by
  classical
  have hz : (0 : ℝ) ∉ forbidden n := by
    intro h
    obtain ⟨z, _, _, hn, he⟩ := mem_forbidden.mp h
    exact hn (by exact_mod_cast he)
  obtain ⟨p, _⟩ := rational_cover n hz
  let : Nonempty (admissible n) := ⟨p⟩
  let : Countable (admissible n) := inferInstanceAs (Countable {p : ℚ × ℚ // _})
  obtain ⟨f, hf⟩ := exists_surjective_nat (admissible n)
  let q : ℕ → ℝ := fun j => (f j).val.1
  let r : ℕ → ℝ := fun j => (f j).val.2
  have hr (j : ℕ) : 0 < r j := (f j).property.1
  have hr' (j : ℕ) : r j < 1 / 4 := (f j).property.2.1
  have hq (j : ℕ) : Ioo (q j - r j) (q j + r j) ⊆ (forbidden n)ᶜ :=
    (f j).property.2.2
  have hstep (j : ℕ) : endpoint n q r j + 1 ≤ endpoint n q r (j+1) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [endpoint]
    linarith [hr j, le_max_left 0 (-(q j)), le_max_left 0 (q j)]
  have hmono : Monotone (endpoint n q r) := monotone_nat_of_le_succ (fun j => by linarith [hstep j])
  have hlarge (j : ℕ) : (j : ℝ) ≤ endpoint n q r j := by
    induction j with
    | zero => simp [endpoint]
    | succ j ih => push_cast; linarith [hstep j]
  let A := ⋃ j, block n q r j
  have hin (j : ℕ) : Ioo (start n q r j) (start n q r j + r j) ⊆ A :=
    fun _ hx => mem_iUnion.mpr ⟨j, Or.inl hx⟩
  refine ⟨A, isOpen_iUnion (fun j => isOpen_Ioo.union isOpen_Ioo), ?_, ?_, ?_⟩
  · intro t
    obtain ⟨j, hj⟩ := exists_nat_gt t
    let x := start n q r j + r j / 2
    have hx : x ∈ Ioo (start n q r j) (start n q r j + r j) :=
      ⟨by dsimp [x]; linarith [hr j], by dsimp [x]; linarith [hr j]⟩
    refine ⟨x, hin j hx, ?_⟩
    have hb := block_bounds n q r j (Or.inl hx)
    linarith [hlarge j, hb.1, Nat.cast_nonneg (α := ℝ) n]
  · exact ⟨start n q r 0, start n q r 0 + r 0, by linarith [hr 0], hin 0⟩
  · ext d
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      change x-y ∉ forbidden n
      intro hd
      have hbd := forbidden_bounds hd
      have hxi := block_bounds n q r i hi
      have hyj := block_bounds n q r j hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hm := hmono (Nat.succ_le_of_lt hij)
        linarith [hxi.2, hyj.1, hbd.1]
      · exact within_block q r i (hr' i) (hq i) hi hj hd
      · have hm := hmono (Nat.succ_le_of_lt hji)
        linarith [hxi.1, hyj.2, hbd.2.1]
    · intro hd
      obtain ⟨p, hp⟩ := rational_cover n hd
      obtain ⟨j, rfl⟩ := hf p
      change q j - r j < d ∧ d < q j + r j at hp
      let s := d - q j
      let x := start n q r j + q j + (r j + s)/2
      let y := start n q r j + (r j - s)/2
      refine Set.mem_sub.mpr ⟨x, mem_iUnion.mpr ⟨j, Or.inr ?_⟩, y, hin j ?_, ?_⟩
      · constructor <;> dsimp [x, s] <;> linarith [hp.1, hp.2]
      · constructor <;> dsimp [y, s] <;> linarith [hp.1, hp.2]
      · dsimp [x, y, s]; ring

private theorem finite_cardinal {n : ℕ} (hn : 0 < n) {A B : Set ℝ}
    (hA : A - A = (forbidden n)ᶜ)
    (hB : rightSubfactor (G := Multiplicative ℝ) A B) :
    Cardinal.mk B = n := by
  classical
  have hcompat : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b-c ∈ forbidden n := by
    intro b hb c hc hne
    have h := (direct_iff A B).mp hB.1 b hb c hc hne
    rw [hA] at h
    exact not_not.mp h
  obtain ⟨b₀, hb₀⟩ := subfactor_nonempty hB
  have hfin : B.Finite := by
    apply ((forbidden_finite n).insert 0 |>.image (fun d => b₀+d)).subset
    intro b hb
    refine ⟨b-b₀, ?_, by ring⟩
    by_cases he : b = b₀
    · simp [he]
    · exact mem_insert_of_mem _ (hcompat b hb b₀ hb₀ he)
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image B id hfin ⟨b₀, hb₀⟩
  let C := Set.range (fun i : Fin n => b + (i.val : ℝ))
  have hsub : B ⊆ C := by
    intro c hc
    have hbc : b ≤ c := hmin c hc
    by_cases he : c = b
    · exact ⟨⟨0, hn⟩, by simp [he]⟩
    · obtain ⟨z, _, hz₂, _, hz⟩ := mem_forbidden.mp (hcompat c hc b hb he)
      have hznon : 0 ≤ z := by exact_mod_cast (show (0 : ℝ) ≤ z by linarith)
      have hnat : z.toNat < n := by omega
      refine ⟨⟨z.toNat, hnat⟩, ?_⟩
      have heq : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hznon
      change b + (z.toNat : ℝ) = c
      linarith
  have hd : direct (G := Multiplicative ℝ) A C := (direct_iff A C).mpr (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [hA]
    apply not_not.mpr
    have hij : i.val ≠ j.val := fun h => hne (by dsimp; rw [h])
    refine mem_forbidden.mpr ⟨(i.val : ℤ) - j.val, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · push_cast; ring)
  have heq : B = C := Subset.antisymm hsub (hB.2 C hsub hd)
  have hinj : Function.Injective (fun i : Fin n => b + (i.val : ℝ)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  rw [heq, Cardinal.mk_range_eq _ hinj, Cardinal.mk_fin]

private def infiniteSet : Set ℝ := ⋃ j : ℕ, Ioo ((4 : ℝ) ^ j) ((4 : ℝ) ^ j + 1 / 4)

private theorem infinite_interval :
    Ioo (1 : ℝ) (1 + 1 / 4) ⊆ infiniteSet := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, by simpa using hx⟩

private theorem small_difference {d : ℝ} (hd : |d| < 1 / 4) :
    d ∈ infiniteSet - infiniteSet := by
  have h := abs_lt.mp hd
  refine mem_sub.mpr ⟨1 + (1 / 4 + d)/2, infinite_interval ?_,
    1 + (1 / 4 - d)/2, infinite_interval ?_, by ring⟩
  all_goals constructor <;> linarith [h.1, h.2]

private theorem power_gap (m : ℕ) {d : ℝ}
    (hl : (4 : ℝ) ^ m + 1 / 4 < d) (hu : d < 3 * (4 : ℝ) ^ m - 1 / 4) :
    d ∉ infiniteSet - infiniteSet := by
  rintro ⟨x, hx, y, hy, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  have hpow (k : ℕ) : 1 ≤ (4 : ℝ)^k := one_le_pow₀ (by norm_num)
  by_cases him : i ≤ m
  · have hle := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) him
    linarith [hi.2, hj.1, hpow j]
  · by_cases hij : i ≤ j
    · have hle := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hij
      linarith [hi.2, hj.1, hpow m]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have hjk : j ≤ k := by omega
      have hmk : m ≤ k := by omega
      have h₁ := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hjk
      have h₂ := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hmk
      rw [pow_succ] at hi
      linarith [hi.1, hj.2]

private theorem infinite_cardinal {B : Set ℝ}
    (hB : rightSubfactor (G := Multiplicative ℝ) infiniteSet B) :
    Cardinal.mk B = ℵ₀ := by
  classical
  have hsep (b c : ℝ) (hb : b ∈ B) (hc : c ∈ B) (hne : b ≠ c) :
      1 / 4 ≤ |b-c| := by
    by_contra! hh
    exact (direct_iff _ _).mp hB.1 b hb c hc hne (small_difference hh)
  have hcount : Countable B := (show Function.Injective (fun b : B => ⌊4 * (b : ℝ)⌋) from by
      intro b c h
      apply Subtype.ext
      by_contra hne
      have h₁ := Int.floor_le (4 * (b : ℝ))
      have h₂ := Int.lt_floor_add_one (4 * (b : ℝ))
      have h₃ := Int.floor_le (4 * (c : ℝ))
      have h₄ := Int.lt_floor_add_one (4 * (c : ℝ))
      change ⌊4 * (b : ℝ)⌋ = ⌊4 * (c : ℝ)⌋ at h
      rw [h] at h₁ h₂
      have hh : |(b : ℝ)-(c : ℝ)| < 1 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact (not_lt_of_ge (hsep b c b.property c.property hne)) hh).countable
  have hinf : Infinite B := by
    by_contra! h
    have hf : B.Finite := Set.toFinite B
    have hbounded : BddAbove ((fun b : ℝ => |b|) '' B) := (hf.image _).bddAbove
    obtain ⟨C, hC⟩ := hbounded
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max C 0 + 1 / 4) (show (1 : ℝ) < 4 by norm_num)
    let x := 2 * (4 : ℝ) ^ m
    have hgap (b : ℝ) (hb : b ∈ B) : x-b ∉ infiniteSet - infiniteSet := by
      have hab : |b| ≤ C := hC ⟨b, hb, rfl⟩
      have hupper := le_abs_self b
      have hlower := neg_abs_le b
      apply power_gap m <;> dsimp [x] <;> linarith [le_max_left C 0]
    have hx : x ∉ B := by
      intro hx
      have hab : |x| ≤ C := hC ⟨x, hx, rfl⟩
      have hxle := le_abs_self x
      have hnon : 0 ≤ (4 : ℝ) ^ m := by positivity
      dsimp [x] at hxle
      linarith [le_max_left C 0]
    have hd : direct (G := Multiplicative ℝ) infiniteSet (insert x B) := (direct_iff _ _).mpr (by
      intro b hb c hc hne
      rcases mem_insert_iff.mp hb with rfl | hb <;> rcases mem_insert_iff.mp hc with rfl | hc
      · exact (hne rfl).elim
      · exact hgap c hc
      · intro hdiff
        obtain ⟨a, ha, a', ha', he⟩ := mem_sub.mp hdiff
        exact hgap b hb (mem_sub.mpr ⟨a', ha', a, ha, by linarith⟩)
      · exact (direct_iff _ _).mp hB.1 b hb c hc hne)
    exact hx (hB.2 _ (subset_insert x B) hd (mem_insert x B))
  exact Cardinal.mk_eq_aleph0 B

/-- Every cardinal from one to aleph-zero occurs as the common cardinality of all actual
maximal direct-addition complements of an unbounded open real set containing an interval. -/
theorem result (k : Cardinal) (hk₁ : 1 ≤ k) (hk₂ : k ≤ ℵ₀) :
    ∃ A : Set ℝ, IsOpen A ∧ (∀ t : ℝ, ∃ a ∈ A, t < a) ∧ ¬ A.Countable ∧
      (∃ l u : ℝ, l < u ∧ Ioo l u ⊆ A) ∧
      (∃ B : Set ℝ, rightSubfactor (G := Multiplicative ℝ) A B) ∧
      ∀ B : Set ℝ, rightSubfactor (G := Multiplicative ℝ) A B → Cardinal.mk B = k := by
  rcases lt_or_eq_of_le hk₂ with hfin | rfl
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    have hn : 0 < n := by
      by_contra! h
      have he : n = 0 := by omega
      simp [he] at hk₁
    obtain ⟨A, ho, hu, hi, hd⟩ := finite_witness n
    exact ⟨A, ho, hu, uncountable_of_interval hi, hi, exists_subfactor A,
      fun B hB => finite_cardinal hn hd hB⟩
  · have hi : ∃ l u : ℝ, l < u ∧ Ioo l u ⊆ infiniteSet :=
      ⟨1, 1 + 1 / 4, by norm_num, infinite_interval⟩
    refine ⟨infiniteSet, isOpen_iUnion (fun _ => isOpen_Ioo), ?_,
      uncountable_of_interval hi, hi, exists_subfactor infiniteSet,
      fun B hB => infinite_cardinal hB⟩
    intro t
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t (show (1 : ℝ) < 4 by norm_num)
    exact ⟨(4 : ℝ) ^ m + 1 / 8,
      mem_iUnion.mpr ⟨m, ⟨by linarith, by linarith⟩⟩, by linarith⟩

end D5.S3.Arith.Additive.HooshmandQuestion332
