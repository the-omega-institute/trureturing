/- GID: D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue
   generality: I
   mirror-B: D5/B/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries]
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.claim; result=D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.result; claim=D5/S1/Depth/ContinuedFractions/GravgaardLeeZeroResidue.claim
   digest: The mixed sumset of bounded regular continued fractions and their closed-interval complement omits the zero residue. -/

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Reflection of bounded continued fractions and the zero residue

Gravgaard and Lee, arXiv:2506.12513v2, Sections 1.1 and 2.1 (Conjecture 2.8).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Function GenContFract Set
open scoped Pointwise

namespace D5.S1.Depth.ContinuedFractions.GravgaardLeeZeroResidue

/-- The class of infinite regular continued fractions in `(0, 1)` with digits at most `k`.
Every entry of the stream must exist and have numerator one. -/
def boundedDigitClass (k : ℕ) : Set ℝ :=
  {x ∈ Ioo 0 1 | ∀ n : ℕ, ∃ a : ℤ, 1 ≤ a ∧ a ≤ (k : ℤ) ∧
    (GenContFract.of x).s.get? n = some ⟨1, (a : ℝ)⟩}

/-- The union of the bounded stream digit classes over all digit bounds. -/
def B : Set ℝ := ⋃ k : ℕ, boundedDigitClass k

/-- The fractional part of the reciprocal. -/
private noncomputable def gauss (x : ℝ) : ℝ := Int.fract x⁻¹

private theorem of_get_zero {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (GenContFract.of x).s.get? 0 = some ⟨1, (⌊x⁻¹⌋ : ℤ)⟩ := by
  have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
  have hn : Int.fract x ≠ 0 := hf.symm ▸ hx.1.ne'
  change (GenContFract.of x).s.head = _
  simpa only [hf] using of_s_head (v := x) hn

private theorem of_get_succ {x : ℝ} (hx : x ∈ Ioo 0 1) (n : ℕ) :
    (GenContFract.of x).s.get? (n + 1) = (GenContFract.of (gauss x)).s.get? n := by
  rw [of_s_succ, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩, gauss]
  cases n with
  | zero =>
    simp only [of_s_head_aux, IntFractPair.stream, IntFractPair.of, Option.bind_some,
      Int.fract_fract]
  | succ n =>
    rw [of_s_succ, of_s_succ, Int.fract_fract]

private theorem one_le_floor_inv {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 ≤ ⌊x⁻¹⌋ := by
  apply Int.le_floor.mpr
  simpa only [Int.cast_one] using ((one_lt_inv₀ hx.1).mpr hx.2).le

private theorem boundedDigitClass_step {k : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x ∈ boundedDigitClass k ↔ ⌊x⁻¹⌋ ≤ (k : ℤ) ∧ gauss x ∈ boundedDigitClass k := by
  constructor
  · rintro ⟨_, hdigits⟩
    obtain ⟨a, _, ha, hentry⟩ := hdigits 0
    have hfirst := Option.some.inj (hentry.symm.trans (of_get_zero hx))
    have hcast := congrArg (fun p : GenContFract.Pair ℝ => p.b) hfirst
    change (a : ℝ) = (⌊x⁻¹⌋ : ℤ) at hcast
    have hafloor : a = ⌊x⁻¹⌋ := by exact_mod_cast hcast
    have hnonzero : gauss x ≠ 0 := by
      intro hz
      obtain ⟨b, _, _, hb⟩ := hdigits 1
      have hz' : gauss x = ((0 : ℤ) : ℝ) := by simpa only [Int.cast_zero] using hz
      rw [of_get_succ hx 0, hz', of_s_of_int, Stream'.Seq.get?_nil] at hb
      cases hb
    refine ⟨hafloor ▸ ha, ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnonzero),
      Int.fract_lt_one _⟩, ?_⟩
    intro n
    simpa only [of_get_succ hx] using hdigits (n + 1)
  · rintro ⟨hbound, _, hdigits⟩
    refine ⟨hx, fun n => ?_⟩
    cases n with
    | zero => exact ⟨⌊x⁻¹⌋, one_le_floor_inv hx, hbound, of_get_zero hx⟩
    | succ n => simpa only [of_get_succ hx] using hdigits n

/-- Gauss tails compute exactly the bounded digit classes of the continued-fraction stream. -/
private theorem mem_boundedDigitClass_iff {k : ℕ} {x : ℝ} :
    x ∈ boundedDigitClass k ↔
      ∀ n : ℕ, (gauss^[n]) x ∈ Ioo 0 1 ∧ ⌊((gauss^[n]) x)⁻¹⌋ ≤ (k : ℤ) := by
  constructor
  · intro hx
    have htail (n : ℕ) : (gauss^[n]) x ∈ boundedDigitClass k := by
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [iterate_succ_apply']
        exact ((boundedDigitClass_step ih.1).mp ih).2
    exact fun n => ⟨(htail n).1, ((boundedDigitClass_step (htail n).1).mp (htail n)).1⟩
  · intro h
    have hentry (n : ℕ) (z : ℝ) (hz : ∀ m : ℕ, (gauss^[m]) z ∈ Ioo 0 1) :
        (GenContFract.of z).s.get? n = some ⟨1, (⌊((gauss^[n]) z)⁻¹⌋ : ℤ)⟩ := by
      induction n generalizing z with
      | zero => exact of_get_zero (hz 0)
      | succ n ih =>
        have hz0 : z ∈ Ioo 0 1 := hz 0
        rw [of_get_succ hz0, iterate_succ_apply]
        exact ih (gauss z) fun m => by simpa only [iterate_succ_apply] using hz (m + 1)
    exact ⟨(h 0).1, fun n =>
      ⟨⌊((gauss^[n]) x)⁻¹⌋, one_le_floor_inv (h n).1, (h n).2, hentry n x fun m => (h m).1⟩⟩

/-- The Gauss characterization requires every tail to lie in the open unit interval. -/
private theorem mem_B_iff {x : ℝ} :
    x ∈ B ↔ ∃ k : ℕ, ∀ n : ℕ,
      (gauss^[n]) x ∈ Ioo 0 1 ∧ ⌊((gauss^[n]) x)⁻¹⌋ ≤ (k : ℤ) :=
  Set.mem_iUnion.trans (exists_congr fun _ => mem_boundedDigitClass_iff)

private theorem mem_Ioo_of_mem_B {x : ℝ} (hx : x ∈ B) : x ∈ Ioo 0 1 :=
  (Set.mem_iUnion.mp hx).elim fun _ h => h.1

/-- Dropping the first digit preserves boundedness. Restoring it takes the maximum of the
tail bound and the first digit. -/
private theorem gauss_mem_B_iff {x : ℝ} (hx : x ∈ Ioo 0 1) : gauss x ∈ B ↔ x ∈ B := by
  rw [mem_B_iff, mem_B_iff]
  constructor
  · rintro ⟨k, hk⟩
    let a : ℕ := ⌊x⁻¹⌋.toNat
    have ha : ⌊x⁻¹⌋ ≤ (a : ℤ) := by
      dsimp [a]
      rw [Int.toNat_of_nonneg ((by decide : (0 : ℤ) ≤ 1).trans (one_le_floor_inv hx))]
    refine ⟨max a k, ?_⟩
    intro n
    cases n with
    | zero =>
      exact ⟨hx, ha.trans (by exact_mod_cast le_max_left a k)⟩
    | succ n =>
      rw [iterate_succ_apply]
      exact ⟨(hk n).1, (hk n).2.trans (by exact_mod_cast le_max_right a k)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, fun n => by simpa only [iterate_succ_apply] using hk (n + 1)⟩

private theorem one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 - x ∈ Ioo 0 1 :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

/-- Reflection on the left half adds one Gauss step before the tails agree. -/
private theorem gauss_reflect_of_lt_half {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hhalf : x < 1 / 2) :
    gauss (1 - x) = x / (1 - x) ∧ gauss (1 - x) ∈ Ioo 0 1 ∧
      gauss (gauss (1 - x)) = gauss x := by
  have hden : 0 < 1 - x := sub_pos.mpr hx.2
  have hratio : x / (1 - x) ∈ Ioo 0 1 :=
    ⟨div_pos hx.1 hden, (div_lt_one hden).mpr (by linarith)⟩
  have hrewrite : (1 - x)⁻¹ = x / (1 - x) + 1 := by
    field_simp
    ring
  have hfirst : gauss (1 - x) = x / (1 - x) := by
    unfold gauss
    rw [hrewrite, Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨hratio.1.le, hratio.2⟩
  refine ⟨hfirst, hfirst.symm ▸ hratio, ?_⟩
  have hinv : (x / (1 - x))⁻¹ = x⁻¹ - 1 := by
    field_simp [hx.1.ne']
  rw [hfirst]
  unfold gauss
  rw [hinv, Int.fract_sub_one]

/-- Reflection on the right half removes one Gauss step before the tails agree. -/
private theorem gauss_reflect_of_half_lt {x : ℝ} (hx : x ∈ Ioo 0 1) (hhalf : 1 / 2 < x) :
    gauss x = (1 - x) / x ∧ gauss x ∈ Ioo 0 1 ∧ gauss (1 - x) = gauss (gauss x) := by
  have hlt : 1 - x < 1 / 2 := by linarith
  obtain ⟨hfirst, hinner, htail⟩ := gauss_reflect_of_lt_half (one_sub_mem_Ioo hx) hlt
  rw [sub_sub_cancel] at hfirst hinner htail
  exact ⟨hfirst, hinner, htail.symm⟩

/-- On the left half of the interval one Gauss step from `x` and two from `1 - x`
reach the same tail. -/
private theorem reflect_mem_of_lt_half {x : ℝ} (hx : x ∈ Ioo 0 1)
    (hhalf : x < 1 / 2) : 1 - x ∈ B ↔ x ∈ B := by
  obtain ⟨_, hinterior, htail⟩ := gauss_reflect_of_lt_half hx hhalf
  rw [← gauss_mem_B_iff (one_sub_mem_Ioo hx), ← gauss_mem_B_iff hinterior, htail,
    gauss_mem_B_iff hx]

/-- Reflection about the midpoint of the unit interval preserves the union of bounded classes. -/
private theorem one_sub_mem_B_iff (x : ℝ) : 1 - x ∈ B ↔ x ∈ B := by
  have reflect_mem {z : ℝ} (hz : z ∈ B) : 1 - z ∈ B := by
    have hi := mem_Ioo_of_mem_B hz
    rcases lt_trichotomy z (1 / 2) with hlt | heq | hgt
    · exact (reflect_mem_of_lt_half hi hlt).mpr hz
    · have hzero : gauss z = 0 := by
        rw [heq, gauss, show ((1 / 2 : ℝ))⁻¹ = (2 : ℤ) by norm_num, Int.fract_intCast]
      obtain ⟨_, htails⟩ := mem_B_iff.mp hz
      have hpos := (htails 1).1.1
      change 0 < gauss z at hpos
      rw [hzero] at hpos
      exact (lt_irrefl 0 hpos).elim
    · obtain ⟨_, hinterior, htail⟩ := gauss_reflect_of_half_lt hi hgt
      rw [← gauss_mem_B_iff (one_sub_mem_Ioo hi), htail, gauss_mem_B_iff hinterior,
        gauss_mem_B_iff hi]
      exact hz
  exact ⟨fun h => by simpa only [sub_sub_cancel] using reflect_mem h, reflect_mem⟩

/-- The mixed sum has no integer values, including when the complement summand is an endpoint. -/
private theorem add_ne_intCast {x y : ℝ} (hx : x ∈ B) (hy : y ∈ Icc 0 1 \ B) (m : ℤ) :
    x + y ≠ (m : ℝ) := by
  intro heq
  have hi := mem_Ioo_of_mem_B hx
  have hpos : 0 < x + y := add_pos_of_pos_of_nonneg hi.1 hy.1.1
  have hlt : x + y < 2 := by linarith [hi.2, hy.1.2]
  rw [heq] at hpos hlt
  have hm0 : 0 < m := by exact_mod_cast hpos
  have hm2 : m < 2 := by exact_mod_cast hlt
  have hm1 : m = 1 := by omega
  have hy_eq : y = 1 - x := by
    rw [hm1, Int.cast_one] at heq
    linarith
  exact hy.2 (hy_eq.symm ▸ (one_sub_mem_B_iff x).mpr hx)

/-- Zero is absent from the fractional parts of the mixed sumset. -/
private theorem zero_residue_excluded : (0 : ℝ) ∉ Int.fract '' (B + (Icc 0 1 \ B)) := by
  rintro ⟨s, hs, hzero⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hs
  obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp hzero
  exact add_ne_intCast hx hy m hm.symm

/-- Fractional-part coverage of the mixed sumset formed from the stream digit union. -/
private def residueCoverage : Prop :=
  ∀ r : ℝ, Int.fract r ∈ Int.fract '' (B + (Icc 0 1 \ B))

/-- Fractional-part coverage is equivalent to coverage by integer translates. -/
private theorem residueCoverage_iff_integer_translates :
    residueCoverage ↔
      ∀ r : ℝ, ∃ x ∈ B, ∃ y ∈ Icc 0 1 \ B, ∃ m : ℤ, x + y = r + (m : ℝ) := by
  constructor
  · intro h r
    obtain ⟨s, hs, hfrac⟩ := h r
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hs
    refine ⟨x, hx, y, hy, ⌊x + y⌋ - ⌊r⌋, ?_⟩
    push_cast
    unfold Int.fract at hfrac
    linarith
  · intro h r
    obtain ⟨x, hx, y, hy, m, hm⟩ := h r
    refine ⟨x + y, Set.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [hm, Int.fract_add_intCast]

section SourceEquivalence

open Filter
open scoped Topology

/-- The nested reciprocal of the first `n` digits with leading integer part zero. -/
private noncomputable def finiteRegularCF : (ℕ → ℕ) → ℕ → ℝ
  | _, 0 => 0
  | a, n + 1 => ((a 0 : ℝ) + finiteRegularCF (fun j => a (j + 1)) n)⁻¹

private theorem finiteRegularCF_succ_bounds {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ a j ∧ a j ≤ k) (n : ℕ) :
    finiteRegularCF a (n + 1) ∈ Icc ((k : ℝ) + 1)⁻¹ 1 := by
  have hden : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  have hlower : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr hden
  induction n generalizing a with
  | zero =>
    have hfirst : (1 : ℝ) ≤ a 0 := by exact_mod_cast (ha 0).1
    have hlast : (a 0 : ℝ) ≤ k := by exact_mod_cast (ha 0).2
    simpa only [finiteRegularCF, add_zero] using
      (show (a 0 : ℝ)⁻¹ ∈ Icc ((k : ℝ) + 1)⁻¹ 1 from
        ⟨(inv_le_inv₀ hden (zero_lt_one.trans_le hfirst)).mpr (by linarith),
          inv_le_one_of_one_le₀ hfirst⟩)
  | succ n ih =>
    let tail : ℕ → ℕ := fun j => a (j + 1)
    have ht := ih (a := tail) (fun j => ha (j + 1))
    have hfirst : (1 : ℝ) ≤ a 0 := by exact_mod_cast (ha 0).1
    have hlast : (a 0 : ℝ) ≤ k := by exact_mod_cast (ha 0).2
    have hle : 1 ≤ (a 0 : ℝ) + finiteRegularCF tail (n + 1) :=
      le_add_of_le_of_nonneg hfirst (hlower.le.trans ht.1)
    exact ⟨(inv_le_inv₀ hden (zero_lt_one.trans_le hle)).mpr (add_le_add hlast ht.2),
      inv_le_one_of_one_le₀ hle⟩

private theorem limit_mem_Ioo {k : ℕ} {a : ℕ → ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ a j ∧ a j ≤ k) (hx : Tendsto (finiteRegularCF a) atTop (𝓝 x)) :
    x ∈ Ioo 0 1 := by
  let lower : ℝ := ((k : ℝ) + 1)⁻¹
  have hpos : 0 < lower :=
    inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  refine ⟨hpos.trans_le (ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr hx)
    fun n => (finiteRegularCF_succ_bounds ha n).1), ?_⟩
  have hden : 1 < 1 + lower := lt_add_of_pos_right 1 hpos
  refine (le_of_tendsto' ((tendsto_add_atTop_iff_nat 2).mpr hx)
    (b := (1 + lower)⁻¹) ?_).trans_lt (inv_lt_one_of_one_lt₀ hden)
  intro n
  let tail : ℕ → ℕ := fun j => a (j + 1)
  have ht := finiteRegularCF_succ_bounds (a := tail) (fun j => ha (j + 1)) n
  have hfirst : (1 : ℝ) ≤ a 0 := by exact_mod_cast (ha 0).1
  have hle := add_le_add hfirst ht.1
  change ((a 0 : ℝ) + finiteRegularCF tail (n + 1))⁻¹ ≤ (1 + lower)⁻¹
  exact (inv_le_inv₀ ((zero_lt_one.trans hden).trans_le hle) (zero_lt_one.trans hden)).mpr hle

private theorem limit_step {k : ℕ} {a : ℕ → ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ a j ∧ a j ≤ k) (hx : Tendsto (finiteRegularCF a) atTop (𝓝 x)) :
    ⌊x⁻¹⌋ = (a 0 : ℤ) ∧ Tendsto (finiteRegularCF (fun j => a (j + 1))) atTop (𝓝 (gauss x)) := by
  have hi := limit_mem_Ioo ha hx
  have hinv := ((tendsto_add_atTop_iff_nat 1).mpr hx).inv₀ hi.1.ne'
  have hshift : Tendsto (finiteRegularCF (fun j => a (j + 1))) atTop (𝓝 (x⁻¹ - (a 0 : ℝ))) := by
    simpa only [finiteRegularCF, inv_inv, add_sub_cancel_left] using hinv.sub_const (a 0 : ℝ)
  have htail := limit_mem_Ioo (a := fun j => a (j + 1)) (fun j => ha (j + 1)) hshift
  have hf : ⌊x⁻¹⌋ = (a 0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith [htail.1], by linarith [htail.2]⟩
  exact ⟨hf, by simpa only [gauss, Int.fract, hf, Int.cast_natCast] using hshift⟩

private theorem convsAux_eq_finiteRegularCF (n : ℕ)
    (s : Stream'.Seq (GenContFract.Pair ℝ)) (a : ℕ → ℕ)
    (hs : ∀ j, s.get? j = some ⟨1, (a j : ℝ)⟩) :
    GenContFract.convs'Aux s n = finiteRegularCF a n := by
  induction n generalizing s a with
  | zero => rfl
  | succ n ih =>
    have hhead : s.head = some ⟨1, (a 0 : ℝ)⟩ := hs 0
    rw [convs'Aux_succ_some hhead, ih s.tail (fun j => a (j + 1))
      (fun j => (Stream'.Seq.get?_tail s j).trans (hs (j + 1)))]
    simp only [finiteRegularCF, one_div]

/-- The stream class is precisely the set of limits of the paper's bounded nested fractions. -/
private theorem mem_boundedDigitClass_iff_limit {k : ℕ} {x : ℝ} :
    x ∈ boundedDigitClass k ↔
      ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ k) ∧
        Tendsto (finiteRegularCF a) atTop (𝓝 x) := by
  constructor
  · rintro ⟨hi, hentries⟩
    choose b hb hbmax hentry using hentries
    let a : ℕ → ℕ := fun n => (b n).toNat
    have hcast (n : ℕ) : (a n : ℤ) = b n :=
      Int.toNat_of_nonneg ((by decide : (0 : ℤ) ≤ 1).trans (hb n))
    have hget (n : ℕ) : (GenContFract.of x).s.get? n = some ⟨1, (a n : ℝ)⟩ := by
      have hreal : (a n : ℝ) = (b n : ℝ) := by exact_mod_cast hcast n
      rw [hreal]
      exact hentry n
    have hconvs : (GenContFract.of x).convs = finiteRegularCF a := by
      funext n
      rw [of_convs_eq_convs', GenContFract.convs', of_h_eq_floor,
        Int.floor_eq_zero_iff.mpr ⟨hi.1.le, hi.2⟩, Int.cast_zero, zero_add]
      exact convsAux_eq_finiteRegularCF n (GenContFract.of x).s a hget
    refine ⟨a, fun n => ?_, hconvs ▸ GenContFract.of_convergence x⟩
    have hlow : (1 : ℤ) ≤ (a n : ℤ) := (hcast n).symm ▸ hb n
    have hhigh : (a n : ℤ) ≤ (k : ℤ) := (hcast n).symm ▸ hbmax n
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
  · rintro ⟨a, ha, hlim⟩
    have htail (n : ℕ) : ∃ b : ℕ → ℕ, (∀ j, 1 ≤ b j ∧ b j ≤ k) ∧
        Tendsto (finiteRegularCF b) atTop (𝓝 ((gauss^[n]) x)) := by
      induction n with
      | zero => exact ⟨a, ha, hlim⟩
      | succ n ih =>
        obtain ⟨b, hb, hlimb⟩ := ih
        rw [iterate_succ_apply']
        exact ⟨fun j => b (j + 1), fun j => hb (j + 1), (limit_step hb hlimb).2⟩
    apply mem_boundedDigitClass_iff.mpr
    intro n
    obtain ⟨b, hb, hlimb⟩ := htail n
    refine ⟨limit_mem_Ioo hb hlimb, ?_⟩
    rw [(limit_step hb hlimb).1]
    exact_mod_cast (hb 0).2

/-- The union of the paper's nested-fraction limit sets over all digit bounds. -/
private def limitDigitUnion : Set ℝ :=
  ⋃ k : ℕ, {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ k) ∧
    Tendsto (finiteRegularCF a) atTop (𝓝 x)}

private theorem limitDigitUnion_eq_B : limitDigitUnion = B := by
  ext x
  simp only [limitDigitUnion, B, Set.mem_iUnion, Set.mem_ofPred_eq, mem_boundedDigitClass_iff_limit]

/-- Conjecture 2.8, stated as coverage by integer translates of the mixed sumset
formed from the union of nested-fraction limit sets and its closed unit-interval complement. -/
def claim : Prop :=
  ∀ r : ℝ, ∃ x ∈ limitDigitUnion, ∃ y ∈ Icc 0 1 \ limitDigitUnion,
    ∃ m : ℤ, x + y = r + (m : ℝ)

/-- The missing zero residue refutes Conjecture 2.8. -/
theorem result : ¬ claim := by
  intro h
  rw [claim, limitDigitUnion_eq_B] at h
  have hcoverage := residueCoverage_iff_integer_translates.mpr h
  exact zero_residue_excluded (by simpa using hcoverage 0)

end SourceEquivalence

end D5.S1.Depth.ContinuedFractions.GravgaardLeeZeroResidue
