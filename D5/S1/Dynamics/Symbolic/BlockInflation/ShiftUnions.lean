/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A union of shifts commutes with block inflation at one scale only for a box of shifts. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unions of shifts

The step `X ↦ X + N` on subsets of `ℤ^ι` replaces every lit cell by a copy of the neighbourhood
`N`. The scale law at `b` compares `b` steps on the set inflated by `b` with the inflation of one
step.

* `inflate_translateUnion_subset`: one inclusion holds for every `N`.
* `scaleLaw_translateUnion_iff`: at each single `b ≥ 2` equality holds if and only if `N` is empty
  or a product of nonempty intervals, possibly unbounded. The proof fills in `N` between any two of
  its points, one midpoint at a time.
* `scaleLaw_symmetric_iff`: among the steps of radius one that commute with the symmetries of the
  cube, only the empty step, the identity and the step to all `3^d` cells of the surrounding cube
  satisfy the law. The step to the `2d` nearest neighbours is not one of them when `d ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open Pointwise

variable {V ι : Type*} {N : Set (ι → ℤ)} {b : ℕ}

/-- The step `X ↦ X + N` on subsets of the lattice: the union of the shifts of `X` by `N`. -/
def translateUnion [Add V] (N X : Set V) : Set V := X + N

/-- Inflation of a subset: `I_b X = b X + {0, …, b-1}^ι`, the set of all `v` with `⌊v / b⌋ ∈ X`. -/
def inflateSet [Div V] [NatCast V] (b : ℕ) (X : Set V) : Set V := {v | v / (b : V) ∈ X}

/-- The scale law `F^b (I_b X) = I_b (F X)` for steps on subsets. A subset is a configuration over
the alphabet of truth values, and this is the scale law for that alphabet. -/
def SetScaleLaw [Div V] [NatCast V] (F : Set V → Set V) (b : ℕ) : Prop :=
  ScaleLaw (V := V) (A := Prop) F b

private theorem setScaleLaw_iff [Div V] [NatCast V] {F : Set V → Set V} :
    SetScaleLaw F b ↔ ∀ X, F^[b] (inflateSet b X) = inflateSet b (F X) := Iff.rfl

private theorem mem_translateUnion [Add V] {N X : Set V} {v : V} :
    v ∈ translateUnion N X ↔ ∃ x ∈ X, ∃ n ∈ N, x + n = v := Iff.rfl

private theorem mem_inflate [Div V] [NatCast V] {X : Set V} {v : V} :
    v ∈ inflateSet b X ↔ v / (b : V) ∈ X := Iff.rfl

private theorem add_nsmul_mem_iterate {X : Set (ι → ℤ)} {x n : ι → ℤ} (hx : x ∈ X)
    (hn : n ∈ N) (t : ℕ) : x + (t : ℤ) • n ∈ (translateUnion N)^[t] X := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨_, ih, n, hn, ?_⟩
    funext i
    change x i + (t : ℤ) * n i + n i = x i + ((t + 1 : ℕ) : ℤ) * n i
    push_cast
    ring

/-- **One inclusion always holds.** For every set `N` of shifts, one coarse step is reached by `b`
fine steps: `I_b (X + N) ⊆ F^b (I_b X)` for `F X = X + N`. -/
theorem inflate_translateUnion_subset (N X : Set (ι → ℤ)) (hb : 1 ≤ b) :
    inflateSet b (translateUnion N X) ⊆ (translateUnion N)^[b] (inflateSet b X) := by
  rintro v ⟨x, hx, n, hn, hv⟩
  have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hmem : v - (b : ℤ) • n ∈ inflateSet b X := by
    rw [mem_inflate]
    convert hx using 1
    funext i
    have hi : x i + n i = v i / (b : ℤ) := congrFun hv i
    change (v i - (b : ℤ) * n i) / (b : ℤ) = x i
    rw [Int.sub_mul_ediv_left _ _ hb0, ← hi]
    ring
  simpa using add_nsmul_mem_iterate hmem hn b

/-- The basic consequence of the law at `b`: from `n, m ∈ N` one reaches every `p` with
`|(m - n) - b (p - n)| < b` in every coordinate. -/
private theorem mem_of_scaleLaw (hb : 1 ≤ b) (h : SetScaleLaw (translateUnion N) b)
    {n m p : ι → ℤ}
    (hn : n ∈ N) (hm : m ∈ N) (hp : ∀ i, |m i - n i - b * (p i - n i)| < b) : p ∈ N := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  set c : ι → ℤ := fun i => max 0 ((a + 1 : ℕ) * (p i - n i) - (m i - n i)) with hc
  have hc0 : c ∈ inflateSet (a + 1) ({0} : Set (ι → ℤ)) := by
    rw [mem_inflate, Set.mem_singleton_iff]
    funext i
    have h1 := abs_lt.1 (hp i)
    change c i / ((a + 1 : ℕ) : ℤ) = 0
    exact Int.ediv_eq_zero_of_lt (le_max_left _ _) (max_lt (by positivity) (by linarith))
  have h1 : c + (a : ℤ) • n + m ∈ (translateUnion N)^[a + 1] (inflateSet (a + 1) {0}) := by
    rw [Function.iterate_succ_apply']
    exact ⟨_, add_nsmul_mem_iterate hc0 hn a, m, hm, rfl⟩
  rw [setScaleLaw_iff.1 h {0}] at h1
  obtain ⟨z, hz, q, hq, hzq⟩ := h1
  rw [Set.mem_singleton_iff] at hz
  subst hz
  convert hq using 1
  funext i
  have hi : 0 + q i = (c i + a * n i + m i) / ((a + 1 : ℕ) : ℤ) := congrFun hzq i
  rw [zero_add] at hi
  rw [hi]
  have h2 := abs_lt.1 (hp i)
  have hpos : (0 : ℤ) < ((a + 1 : ℕ) : ℤ) := by positivity
  have h3 : ((a + 1 : ℕ) : ℤ) * (p i - n i) - (m i - n i) ≤ c i := le_max_right _ _
  have h4 : 0 ≤ c i := le_max_left _ _
  have h5 : c i < ((a + 1 : ℕ) : ℤ) * (p i - n i) - (m i - n i) + ((a + 1 : ℕ) : ℤ) :=
    max_lt (by linarith) (by linarith)
  symm
  rw [Int.ediv_eq_iff_of_pos hpos]
  push_cast at *
  constructor <;> nlinarith

/-- An intermediate point `e` of `[0, d]` with `|d - b e| < b`, strictly inside if `|d| ≥ 2`. -/
private theorem exists_midpoint {b : ℤ} (hb : 2 ≤ b) (d : ℤ) :
    ∃ e, |d - b * e| < b ∧ (0 ≤ e ∧ e ≤ d ∨ d ≤ e ∧ e ≤ 0) ∧
      (2 ≤ d.natAbs → e ≠ 0 ∧ e ≠ d) := by
  have key : ∀ d : ℤ, 0 ≤ d → ∃ e, |d - b * e| < b ∧ 0 ≤ e ∧ e ≤ d ∧
      (2 ≤ d.natAbs → e ≠ 0 ∧ e ≠ d) := by
    intro d hd
    have h1 := Int.mul_ediv_add_emod (d + b - 1) b
    have h2 := Int.emod_nonneg (d + b - 1) (show b ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (d + b - 1) (show 0 < b by omega)
    generalize (d + b - 1) / b = e at *
    generalize (d + b - 1) % b = r at *
    refine ⟨e, abs_lt.2 ⟨by linarith, by linarith⟩, ?_, ?_, fun h => ⟨?_, ?_⟩⟩
    · by_contra hlt
      nlinarith [show e ≤ -1 by omega]
    · by_contra hlt
      nlinarith [show d + 1 ≤ e by omega]
    · rintro rfl
      have : 2 ≤ d := by omega
      linarith
    · rintro rfl
      have : 2 ≤ e := by omega
      nlinarith
  rcases le_total 0 d with hd | hd
  · obtain ⟨e, h1, h2, h3, h4⟩ := key d hd
    exact ⟨e, h1, Or.inl ⟨h2, h3⟩, h4⟩
  · obtain ⟨e, h1, h2, h3, h4⟩ := key (-d) (by omega)
    refine ⟨-e, ?_, Or.inr ⟨by omega, by omega⟩, fun h => ?_⟩
    · rw [← abs_neg]
      convert h1 using 2
      ring
    · have := h4 (by omega)
      omega

/-- Under the law at one `b ≥ 2`, the set `N` contains the whole box spanned by any two of its
points. -/
private theorem box_subset_of_scaleLaw [Fintype ι] (hb : 2 ≤ b)
    (h : SetScaleLaw (translateUnion N) b) (D : ℕ) :
    ∀ n ∈ N, ∀ m ∈ N, ∑ i, (m i - n i).natAbs = D → ∀ p : ι → ℤ,
      (∀ i, n i ≤ p i ∧ p i ≤ m i ∨ m i ≤ p i ∧ p i ≤ n i) → p ∈ N := by
  classical
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro n hn m hm hD p hp
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  by_cases hsmall : ∀ i, (m i - n i).natAbs ≤ 1
  · refine mem_of_scaleLaw (by omega) h hn hm fun i => ?_
    have h1 := hsmall i
    have h2 := hp i
    obtain h3 | h3 : p i = n i ∨ p i = m i := by omega
    · rw [h3, sub_self, mul_zero, sub_zero, abs_lt]
      omega
    · rw [h3]
      obtain h4 | h4 | h4 : m i - n i = 0 ∨ m i - n i = 1 ∨ m i - n i = -1 := by omega
      all_goals rw [h4, abs_lt]; constructor <;> linarith
  push Not at hsmall
  obtain ⟨j, hj⟩ := hsmall
  choose e he1 he2 he3 using fun i => exists_midpoint hb' (m i - n i)
  have hq : (fun i => n i + e i) ∈ N := by
    refine mem_of_scaleLaw (by omega) h hn hm fun i => ?_
    have := he1 i
    simpa using this
  have hj3 := he3 j (by omega)
  have hlt : ∀ f : ι → ℕ, (∀ i, f i ≤ (m i - n i).natAbs) → f j < (m j - n j).natAbs →
      ∑ i, f i < D := by
    intro f hf hfj
    rw [← hD]
    exact Finset.sum_lt_sum (fun i _ => hf i) ⟨j, Finset.mem_univ j, hfj⟩
  have hpm : (fun i => if n i ≤ p i ∧ p i ≤ n i + e i ∨ n i + e i ≤ p i ∧ p i ≤ n i then p i
      else n i + e i) ∈ N := by
    refine ih _ (hlt (fun i => (n i + e i - n i).natAbs) (fun i => ?_) ?_) n hn _ hq rfl _
      fun i => ?_
    · have := he2 i; omega
    · have := he2 j; omega
    · split_ifs with hc
      · exact hc
      · omega
  have hpp : (fun i => if n i + e i ≤ p i ∧ p i ≤ m i ∨ m i ≤ p i ∧ p i ≤ n i + e i then p i
      else n i + e i) ∈ N := by
    refine ih _ (hlt (fun i => (m i - (n i + e i)).natAbs) (fun i => ?_) ?_) _ hq m hm rfl _
      fun i => ?_
    · have := he2 i; omega
    · have := he2 j; omega
    · split_ifs with hc
      · exact hc
      · have := he2 i; omega
  refine ih _ (hlt _ (fun i => ?_) ?_) _ hpm _ hpp rfl p fun i => ?_
  · have h1 := he2 i
    have h2 := hp i
    split_ifs <;> omega
  · have h1 := he2 j
    have h2 := hp j
    split_ifs <;> omega
  · have h1 := he2 i
    have h2 := hp i
    split_ifs <;> omega

private theorem exists_bounds_of_mem_iterate {J : ι → Set ℤ} (hJ : ∀ i, (J i).Nonempty)
    (X : Set (ι → ℤ)) (t : ℕ) : ∀ v ∈ (translateUnion (Set.univ.pi J))^[t] X, ∃ w ∈ X, ∀ i,
      ∃ lo ∈ J i, ∃ hi ∈ J i, t * lo ≤ v i - w i ∧ v i - w i ≤ t * hi := by
  induction t with
  | zero =>
    intro v hv
    exact ⟨v, hv, fun i => ⟨_, (hJ i).some_mem, _, (hJ i).some_mem, by simp, by simp⟩⟩
  | succ t ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    obtain ⟨u, hu, n, hn, rfl⟩ := hv
    obtain ⟨w, hw, hb⟩ := ih u hu
    refine ⟨w, hw, fun i => ?_⟩
    obtain ⟨lo, hlo, hi, hhi, h1, h2⟩ := hb i
    have hni : n i ∈ J i := hn i (Set.mem_univ i)
    have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
    refine ⟨min lo (n i), ?_, max hi (n i), ?_, ?_, ?_⟩
    · rcases min_choice lo (n i) with h | h <;> rw [h] <;> assumption
    · rcases max_choice hi (n i) with h | h <;> rw [h] <;> assumption
    · have h3 := mul_le_mul_of_nonneg_left (min_le_left lo (n i)) ht
      have h4 := min_le_right lo (n i)
      dsimp only [Pi.add_apply]
      push_cast
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (le_max_left hi (n i)) ht
      have h4 := le_max_right hi (n i)
      dsimp only [Pi.add_apply]
      push_cast
      linarith

/-- **Unions of shifts.** Let `N` be any set of shifts of `ℤ^ι`, finite or infinite. At each single
scale `b ≥ 2` the step `X ↦ X + N` satisfies the scale law if and only if `N` is empty or a product
of nonempty intervals of `ℤ`, bounded or not. The index type `ι` has to be finite: for infinite `ι`
the set of all vectors with finitely many nonzero entries satisfies the law and is not a product. -/
theorem scaleLaw_translateUnion_iff [Finite ι] (N : Set (ι → ℤ)) (hb : 2 ≤ b) :
    SetScaleLaw (translateUnion N) b ↔ N = ∅ ∨ ∃ J : ι → Set ℤ,
      (∀ i, (J i).Nonempty) ∧ (∀ i, (J i).OrdConnected) ∧ N = Set.univ.pi J := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro h
    rcases N.eq_empty_or_nonempty with hN | ⟨a₀, ha₀⟩
    · exact Or.inl hN
    have hbox := fun n hn m hm => box_subset_of_scaleLaw hb h _ n hn m hm rfl
    refine Or.inr ⟨fun i => (fun v => v i) '' N, fun i => ⟨_, a₀, ha₀, rfl⟩, fun i => ?_, ?_⟩
    · refine ⟨?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ t ht
      refine ⟨Function.update a i t, hbox a ha a' ha' _ fun k => ?_, by simp⟩
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        exact Or.inl ht
      · rw [Function.update_of_ne hk]
        omega
    · refine Set.Subset.antisymm (fun p hp i _ => ⟨p, hp, rfl⟩) fun p hp => ?_
      have key : ∀ s : Finset ι, ∃ a ∈ N, ∀ i ∈ s, a i = p i := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨a₀, ha₀, by simp⟩
        | insert j s _ ih =>
          obtain ⟨a, ha, has⟩ := ih
          obtain ⟨a', ha', haj⟩ := hp j (Set.mem_univ j)
          refine ⟨Function.update a j (p j), hbox a ha a' ha' _ fun k => ?_, fun i hi => ?_⟩
          · by_cases hk : k = j
            · subst hk
              rw [Function.update_self]
              dsimp only at haj
              omega
            · rw [Function.update_of_ne hk]
              omega
          · by_cases hk : i = j
            · subst hk
              rw [Function.update_self]
            · rw [Function.update_of_ne hk]
              exact has i ((Finset.mem_insert.1 hi).resolve_left hk)
      obtain ⟨a, ha, hap⟩ := key Finset.univ
      rwa [show a = p from funext fun i => hap i (Finset.mem_univ i)] at ha
  · refine fun h => setScaleLaw_iff.2 fun X => ?_
    rcases h with rfl | ⟨J, hne, hJ, rfl⟩
    · have h0 : ∀ Y : Set (ι → ℤ), translateUnion ∅ Y = ∅ := fun Y => Set.add_empty
      obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
      rw [Function.iterate_succ_apply', h0, h0]
      rfl
    · refine Set.Subset.antisymm (fun v hv => ?_)
        (inflate_translateUnion_subset _ X (by omega))
      obtain ⟨w, hw, hbd⟩ := exists_bounds_of_mem_iterate hne _ b v hv
      refine ⟨_, hw, v / (b : ι → ℤ) - w / (b : ι → ℤ), fun i _ => ?_,
        add_sub_cancel (w / (b : ι → ℤ)) _⟩
      obtain ⟨lo, hlo, hi, hhi, h1, h2⟩ := hbd i
      refine (hJ i).out hlo hhi ?_
      have hbpos : (0 : ℤ) < b := by exact_mod_cast (by omega : 0 < b)
      change lo ≤ v i / b - w i / b ∧ v i / b - w i / b ≤ hi
      have h3 := Int.mul_ediv_add_emod (w i) b
      have h4 := Int.emod_nonneg (w i) hbpos.ne'
      have h5 := Int.emod_lt_of_pos (w i) hbpos
      constructor
      · rw [le_sub_iff_add_le, Int.le_ediv_iff_mul_le hbpos]
        linarith
      · rw [sub_le_iff_le_add, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hbpos]
        linarith

/-- The action of a signed permutation of the axes on the lattice. -/
def signedPerm (π : Equiv.Perm ι) (ε : ι → ℤˣ) (v : ι → ℤ) : ι → ℤ :=
  fun i => ε i * v (π i)

/-- **Symmetric steps of radius one.** Let `F` be a step on subsets of `ℤ^ι` that commutes with
shifts, with arbitrary unions and with all signed permutations of the axes, and that has radius
one. At each single scale `b ≥ 2` it satisfies the scale law if and only if it is constantly
empty, the identity, or the step `X ↦ X + {-1, 0, 1}^ι` to all neighbours including the
diagonal ones. For infinite `ι` there is another step with these properties, the one given by the
vectors with entries in `{-1, 0, 1}` of which finitely many are nonzero. -/
theorem scaleLaw_symmetric_iff [Finite ι] {F : Set (ι → ℤ) → Set (ι → ℤ)}
    (hshift : ∀ p X, F ((· + p) '' X) = (· + p) '' F X)
    (hunion : ∀ S : Set (Set (ι → ℤ)), F (⋃₀ S) = ⋃ X ∈ S, F X)
    (hperm : ∀ π ε X, F (signedPerm π ε '' X) = signedPerm π ε '' F X)
    (hradius : F {0} ⊆ Set.Icc (-1) 1) (hb : 2 ≤ b) :
    SetScaleLaw F b ↔ (F = fun _ => ∅) ∨ F = id ∨ F = fun X => X + Set.Icc (-1) 1 := by
  classical
  have hF : F = translateUnion (F {0}) := by
    funext X
    have h1 : X = ⋃₀ ((fun p => ({p} : Set (ι → ℤ))) '' X) := by
      ext v; simp
    have h2 : ∀ p, F {p} = (· + p) '' F {0} := by
      intro p
      rw [← hshift]
      simp
    conv_lhs => rw [h1]
    rw [hunion]
    ext v
    simp only [Set.mem_image, Set.iUnion_exists, Set.biUnion_and', Set.iUnion_iUnion_eq_right,
      Set.mem_iUnion, exists_prop, mem_translateUnion]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [h2]
    simp only [Set.mem_image]
    exact exists_congr fun n => and_congr_right fun _ => by rw [add_comm]
  have hsymm : ∀ π ε, ∀ v ∈ F {0}, signedPerm π ε v ∈ F {0} := by
    intro π ε v hv
    have h1 : signedPerm π ε '' {0} = {0} := by
      rw [Set.image_singleton]
      congr 1
      funext i
      simp [signedPerm]
    have h2 := hperm π ε {0}
    rw [h1] at h2
    rw [h2]
    exact ⟨v, hv, rfl⟩
  constructor
  · intro h
    rw [hF, scaleLaw_translateUnion_iff _ hb] at h
    rcases h with h | ⟨J, hne, hJ, hN⟩
    · refine Or.inl ?_
      rw [hF, h]
      funext X
      exact Set.add_empty
    · refine Or.inr ?_
      have hJ1 : ∀ i, ∀ t ∈ J i, -1 ≤ t ∧ t ≤ 1 := by
        intro i t ht
        have hv : Function.update (fun k => (hne k).some) i t ∈ F {0} := by
          rw [hN]
          intro k _
          by_cases hk : k = i
          · subst hk
            rwa [Function.update_self]
          · rw [Function.update_of_ne hk]
            exact (hne k).some_mem
        have := hradius hv
        have h1 := this.1 i
        have h2 := this.2 i
        simpa using And.intro h1 h2
      by_cases hall : ∃ v ∈ F {0}, ∃ i, v i ≠ 0
      · refine Or.inr ?_
        obtain ⟨v, hv, i, hvi⟩ := hall
        have hone : ∀ k, (1 : ℤ) ∈ J k ∧ (-1 : ℤ) ∈ J k := by
          intro k
          have hvi' : v i = 1 ∨ v i = -1 := by
            have := hJ1 i (v i) (by rw [hN] at hv; exact hv i (Set.mem_univ i))
            omega
          have hs : ∀ u : ℤˣ, (u : ℤ) * v i ∈ J k := by
            intro u
            have h1 := hsymm (Equiv.swap i k) (fun _ => u) v hv
            rw [hN] at h1
            simpa [signedPerm] using h1 k (Set.mem_univ k)
          have h1 := hs 1
          have h2 := hs (-1)
          rcases hvi' with h3 | h3 <;> rw [h3] at h1 h2 <;> norm_num at h1 h2 <;>
            exact ⟨by assumption, by assumption⟩
        have hIcc : F {0} = Set.Icc (-1) 1 := by
          refine Set.Subset.antisymm hradius fun w hw => ?_
          rw [hN]
          exact fun k _ => (hJ k).out (hone k).2 (hone k).1 ⟨hw.1 k, hw.2 k⟩
        rw [hF, hIcc]
        rfl
      · push Not at hall
        refine Or.inl ?_
        have h0 : F {0} = {0} := by
          refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv => funext (hall v hv)⟩
          obtain ⟨v, hv⟩ : (F {0}).Nonempty := by
            rw [hN]
            exact Set.univ_pi_nonempty_iff.2 hne
          rwa [show v = 0 from funext (hall v hv)] at hv
        rw [hF, h0]
        funext X
        change X + {0} = X
        rw [Set.singleton_zero, add_zero]
  · rintro (h | h | h)
    · rw [h]
      have : (fun _ : Set (ι → ℤ) => (∅ : Set (ι → ℤ))) = translateUnion ∅ := by
        funext X
        exact Set.add_empty.symm
      rw [this, scaleLaw_translateUnion_iff _ hb]
      exact Or.inl rfl
    · rw [h]
      refine setScaleLaw_iff.2 fun X => ?_
      rw [Function.iterate_id]
      rfl
    · rw [h]
      change SetScaleLaw (translateUnion (Set.Icc (-1) 1)) b
      rw [scaleLaw_translateUnion_iff _ hb]
      exact Or.inr ⟨fun _ => Set.Icc (-1) 1, fun _ => ⟨0, by simp⟩,
        fun _ => Set.ordConnected_Icc, (Set.pi_univ_Icc (-1 : ι → ℤ) 1).symm⟩

end D5.S1.Dynamics.Symbolic.BlockInflation.ShiftUnions
