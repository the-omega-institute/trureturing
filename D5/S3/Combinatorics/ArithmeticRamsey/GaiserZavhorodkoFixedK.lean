/- GID: D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK
   generality: G
   mirror-B: D5/B/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eventual off-diagonal forcing endpoint is at most the floor of (k + 1/q) times l. -/

module

public import D5.S3.Combinatorics.ArithmeticRamsey.GaiserZavhorodkoThree
public import Mathlib.Data.Rat.Floor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaiser–Zavhorodko Open Problem 5.1

The uniform fixed-`k` bound strengthens the slope in Open Problem 5.1 of
arXiv:2612.02949v1 from `k + 1` to `k + 1/q` for every positive integer `q`.
-/

namespace GaiserZavhorodko

/-- The reciprocal solution predicate with any prescribed number of blue inputs. -/
@[expose] public def HasBlue (l n : ℕ) (colour : ℕ → Bool) : Prop :=
  ∃ (u : List ℕ) (v : ℕ), u.length = l ∧
    (u.map fun x : ℕ => (1 : ℚ) / x).sum = (1 : ℚ) / v ∧
    (∀ x ∈ u, InColour n colour false x) ∧ InColour n colour false v

/-- The off-diagonal forcing property for the positive interval ending at `n`. -/
@[expose] public def Forces (k l n : ℕ) : Prop :=
  ∀ colour : ℕ → Bool, HasRed k n colour ∨ HasBlue l n colour

private def fanSize (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => p * fanSize p m + 1

-- Greedy thinning: each selected vertex sees all later selected vertices in one color.
private theorem fan {p : ℕ} (edge : ℕ → ℕ → Fin p) (m : ℕ) (S : Finset ℕ)
    (hS : fanSize p m ≤ S.card) :
    ∃ U ⊆ S, U.card = m ∧ ∃ label : ℕ → Fin p,
      ∀ a ∈ U, ∀ b ∈ U, a < b → edge a b = label a := by
  classical
  induction m generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, fun a => edge a a, by simp⟩
  | succ m ih =>
    change p * fanSize p m + 1 ≤ S.card at hS
    have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hnon
    have ha : a ∈ S := S.min'_mem hnon
    by_cases hm : m = 0
    · subst m
      exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp,
        fun b => edge b b, by simp⟩
    have hf : 0 < fanSize p m := by
      cases m with
      | zero => contradiction
      | succ => simp [fanSize]
    let V := S.erase a
    obtain ⟨c, _, hc⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := V) (t := (Finset.univ : Finset (Fin p))) (f := edge a)
        (fun _ _ => Finset.mem_univ _) (n := fanSize p m - 1) (by
          rw [Finset.card_univ, Fintype.card_fin]
          have he : V.card + 1 = S.card := by
            dsimp [V]
            rw [Finset.card_erase_of_mem ha]
            omega
          have hlt := Nat.mul_lt_mul_of_pos_left
            (show fanSize p m - 1 < fanSize p m by omega) (Nat.zero_lt_of_lt (edge a a).isLt)
          omega)
    obtain ⟨U, hU, hcard, label, hlabel⟩ :=
      ih (V.filter (fun b => edge a b = c)) (by omega)
    have hmem {b} (hb : b ∈ U) : b ∈ V ∧ edge a b = c :=
      Finset.mem_filter.mp (hU hb)
    have hne : a ∉ U := fun h => (Finset.mem_erase.mp (hmem h).1).1 rfl
    refine ⟨insert a U, ?_, by simp [hne, hcard], fun b => if b = a then c else label b, ?_⟩
    · exact Finset.insert_subset_iff.mpr
        ⟨ha, fun b hb => (Finset.mem_erase.mp (hmem hb).1).2⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hy' : y ∈ U := (Finset.mem_insert.mp hy).resolve_left (by omega)
        simpa using (hmem hy').2
      · have hxa := (Finset.mem_erase.mp (hmem hx).1).1
        have hax := S.min'_le x (Finset.mem_erase.mp (hmem hx).1).2
        have hy' : y ∈ U := (Finset.mem_insert.mp hy).resolve_left (by omega)
        simpa [hxa] using hlabel x hx y hy' hxy

private theorem difference_sum (f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i ≤ f (i + 1)) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) + f 0 = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    omega

-- Color each edge by the color of its positive difference.
private theorem additiveMulticolor (k p : ℕ) (hk : 0 < k) :
    ∃ R > 0, ∀ c : ℕ → Fin p, ∃ (u : List ℕ) (v : ℕ) (b : Fin p),
      u.length = k ∧ u.sum = v ∧ (∀ x ∈ v :: u, 0 < x ∧ x ≤ R ∧ c x = b) := by
  classical
  let m := p * k + 1
  let R := fanSize p m + 1
  refine ⟨R, by simp [R], ?_⟩
  intro c
  obtain ⟨U, hU, hcard, label, hlabel⟩ :=
    fan (fun a b => c (b - a)) m (Finset.range R) (by simp [R])
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := U) (t := (Finset.univ : Finset (Fin p))) (f := label)
    (fun _ _ => Finset.mem_univ _) (n := k) (by simp [hcard, m])
  let V := U.filter (fun a => label a = b)
  let e := V.orderEmbOfCardLe (show k + 1 ≤ V.card by exact hb)
  let f (i : ℕ) : ℕ := if hi : i < k + 1 then e ⟨i, hi⟩ else 0
  have hf {i : ℕ} (hi : i ≤ k) : f i ∈ V := by
    simp only [f, dite_eq_left (show i < k + 1 by omega)]
    exact V.orderEmbOfCardLe_mem _ _
  have hlt {i j : ℕ} (hij : i < j) (hj : j ≤ k) : f i < f j := by
    simp only [f, dite_eq_left (show i < k + 1 by omega),
      dite_eq_left (show j < k + 1 by omega)]
    exact e.strictMono hij
  have hdiff {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
      0 < f j - f i ∧ f j - f i ≤ R ∧ c (f j - f i) = b := by
    have hi := Finset.mem_filter.mp (hf (show i ≤ k by omega))
    have hj' := Finset.mem_filter.mp (hf hj)
    have hjR := Finset.mem_range.mp (hU hj'.1)
    exact ⟨by have := hlt hij hj; omega, by omega,
      (hlabel _ hi.1 _ hj'.1 (hlt hij hj)).trans hi.2⟩
  let u := List.ofFn (fun i : Fin k => f (i + 1) - f i)
  refine ⟨u, f k - f 0, b, by simp [u], ?_, ?_⟩
  · have hs := difference_sum f k (fun i hi => (hlt (by omega) (by omega)).le)
    have he : u.sum = ∑ i ∈ Finset.range k, (f (i + 1) - f i) := by
      rw [List.sum_ofFn, Finset.sum_range]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hdiff (by omega) le_rfl
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hdiff (by omega) (by have := i.isLt; omega)

private def BlueList (n : ℕ) (colour : ℕ → Bool) (s : ℕ) (ρ : ℚ) : Prop :=
  ∃ u : List ℕ, u.length = s ∧ (u.map fun x : ℕ => (1 : ℚ) / x).sum = ρ ∧
    ∀ x ∈ u, InColour n colour false x

private theorem blueList_append {n s t : ℕ} {colour : ℕ → Bool} {ρ σ : ℚ}
    (hu : BlueList n colour s ρ) (hv : BlueList n colour t σ) :
    BlueList n colour (s + t) (ρ + σ) := by
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := hu
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hv
  exact ⟨u ++ v, by simp [hu₁, hv₁], by rw [List.map_append, List.sum_append, hu₂, hv₂],
    fun x hx => (List.mem_append.mp hx).elim (hu₃ x) (hv₃ x)⟩

private theorem blueList_replicate {n x : ℕ} {colour : ℕ → Bool}
    (hx : InColour n colour false x) (s : ℕ) :
    BlueList n colour s ((s : ℚ) / x) := by
  refine ⟨List.replicate s x, by simp, by simp [nsmul_eq_mul, div_eq_mul_inv], ?_⟩
  intro y hy
  rwa [List.eq_of_mem_replicate hy]

private theorem redMap {k n R D p : ℕ} {colour : ℕ → Bool}
    (hp : 0 < p) (hD : 0 < D) (hn : p * D * R ≤ n)
    (avoid : ¬ HasRed k n colour)
    (hR : ∀ c : ℕ → Fin p, ∃ (u : List ℕ) (v : ℕ) (b : Fin p),
      u.length = k ∧ u.sum = v ∧ (∀ x ∈ v :: u, 0 < x ∧ x ≤ R ∧ c x = b)) :
    ∃ a, 0 < a ∧ a ≤ R ∧
      ∀ j, 0 < j → j ≤ p → InColour n colour false (j * D * a) := by
  classical
  by_contra h
  have bound (a j : ℕ) (ha : a ≤ R) (hj : j ≤ p) : j * D * a ≤ n :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right D hj) ha).trans hn
  have red (a : ℕ) (ha : 0 < a ∧ a ≤ R) :
      ∃ j : Fin p, colour ((j.val + 1) * D * a) = true := by
    by_contra hnone
    apply h
    refine ⟨a, ha.1, ha.2, fun j hj hjp =>
      ⟨Nat.mul_pos (Nat.mul_pos hj hD) ha.1, bound a j ha.2 hjp, ?_⟩⟩
    cases he : colour (j * D * a)
    · rfl
    · exact (hnone ⟨⟨j - 1, by omega⟩, by simpa [show j - 1 + 1 = j by omega] using he⟩).elim
  let c (a : ℕ) : Fin p :=
    if ha : 0 < a ∧ a ≤ R then (red a ha).choose else ⟨0, hp⟩
  obtain ⟨u, v, b, hu, huv, hmono⟩ := hR c
  have hc (x : ℕ) (hx : x ∈ v :: u) : InColour n colour true ((b.val + 1) * D * x) := by
    obtain ⟨hx₀, hxR, hxb⟩ := hmono x hx
    refine ⟨by positivity, bound x (b.val + 1) hxR (by omega), ?_⟩
    rw [← hxb]
    have hxvalid : 0 < x ∧ x ≤ R := ⟨hx₀, hxR⟩
    simpa only [c, dite_eq_left hxvalid] using (red x hxvalid).choose_spec
  have scale (d : ℕ) (w : List ℕ) : (w.map (d * ·)).sum = d * w.sum := by
    induction w with
    | nil => simp
    | cons x w ih => simp [ih, Nat.mul_add]
  apply avoid
  refine ⟨u.map (fun x => (b.val + 1) * D * x), (b.val + 1) * D * v, by simp [hu], ?_,
    ?_, hc v (by simp)⟩
  · rw [scale, huv]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hc y (List.mem_cons_of_mem _ hy)

-- Each block of j copies at denominator j*A contributes exactly 1/A.
private theorem blueList_progression {n A p : ℕ} {colour : ℕ → Bool} (hA : 0 < A)
    (hblue : ∀ j, 0 < j → j ≤ p → InColour n colour false (j * A))
    (m s : ℕ) (hms : m ≤ s) (hsm : s ≤ p * m) :
    BlueList n colour s ((m : ℚ) / A) := by
  induction m generalizing s with
  | zero =>
    have hs : s = 0 := by simpa using hsm
    exact ⟨[], by simp [hs], by simp, by simp⟩
  | succ m ih =>
    let j := min p (s - m)
    have hp : 0 < p := by by_contra h; simp [show p = 0 by omega] at hsm; omega
    have hj : 0 < j := by dsimp [j]; omega
    have hjp : j ≤ p := min_le_left _ _
    have hjs : j ≤ s := (min_le_right _ _).trans (Nat.sub_le ..)
    have hrest₁ : m ≤ s - j := by have := min_le_right p (s - m); omega
    have hrest₂ : s - j ≤ p * m := by
      rw [Nat.mul_succ] at hsm
      dsimp [j]
      by_cases h : p ≤ s - m
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right (by omega : s - m ≤ p)]
        have := Nat.le_mul_of_pos_left m hp
        omega
    have hblock := blueList_replicate (hblue j hj hjp) j
    have hblockMass : (j : ℚ) / ((j * A : ℕ) : ℚ) = 1 / (A : ℚ) := by
      push_cast
      field_simp
    rw [hblockMass] at hblock
    have hab := blueList_append hblock (ih (s - j) hrest₁ hrest₂)
    rw [show j + (s - j) = s by omega] at hab
    push_cast
    rw [add_div, add_comm]
    exact hab

private theorem boundedLists (k D B T : ℕ) (hk : 0 < k) (hD : 0 < D) (hB : 0 < B) :
    ∃ N₀ H₀ : ℕ, ∀ n ≥ N₀, ∀ colour : ℕ → Bool, ¬ HasRed k n colour →
      ∃ H ≤ H₀, ∀ b, 0 < b → b ≤ B → ∀ s, H ≤ s → s ≤ H + T →
        BlueList n colour s ((b : ℚ) / D) := by
  let p := B + T
  obtain ⟨R, hR₀, hR⟩ := additiveMulticolor k p hk
  refine ⟨p * D * R, R * B, fun n hn colour avoid => ?_⟩
  obtain ⟨a, ha, haR, hblue⟩ := redMap (p := p) (by dsimp [p]; omega) hD hn avoid hR
  refine ⟨a * B, Nat.mul_le_mul_right B haR, fun b hb hbB s hs hsT => ?_⟩
  have hlower : a * b ≤ s := (Nat.mul_le_mul_left a hbB).trans hs
  have hupper : s ≤ p * (a * b) := by
    calc
      s ≤ a * B + T := hsT
      _ ≤ p * a := by
        dsimp [p]
        rw [Nat.add_mul, Nat.mul_comm B a]
        have := Nat.le_mul_of_pos_right T ha
        omega
      _ ≤ p * (a * b) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hb)
  have hlist := blueList_progression (A := D * a) (by positivity)
    (fun j hj hjp => by simpa [Nat.mul_assoc] using hblue j hj hjp) (a * b) s hlower hupper
  have hmass : ((a * b : ℕ) : ℚ) / ((D * a : ℕ) : ℚ) = (b : ℚ) / D := by
    push_cast
    field_simp
  rwa [hmass] at hlist

private theorem residueLength (H l m r : ℕ) (hm : 0 < m) (hl : H + r ≤ l) :
    ∃ s z : ℕ, H ≤ s ∧ s < H + m ∧ l = s + (m * z + r) := by
  let d := l - H - r
  refine ⟨H + d % m, d / m, by omega, ?_, ?_⟩
  · have := Nat.mod_lt d hm
    omega
  · have := Nat.mod_add_div d m
    dsimp [d] at *
    omega

private theorem forceRed {l n s x v : ℕ} {colour : ℕ → Bool} {ρ : ℚ}
    (avoid : ¬ HasBlue l n colour) (hv : InColour n colour false v)
    (hx : 0 < x) (hxn : x ≤ n) (hu : BlueList n colour s ρ)
    (hs : s ≤ l) (hmass : ρ + ((l - s : ℕ) : ℚ) / x = 1 / (v : ℚ)) :
    InColour n colour true x := by
  refine ⟨hx, hxn, ?_⟩
  cases hb : colour x
  · obtain ⟨u, hlen, hsum, hblue⟩ := blueList_append hu
      (blueList_replicate ⟨hx, hxn, hb⟩ (l - s))
    exact (avoid ⟨u, v, by omega, hsum.trans hmass, hblue, hv⟩).elim
  · rfl

private theorem redSum {k n x a v : ℕ} {colour : ℕ → Bool} (hk : 0 < k)
    (hx : InColour n colour true x) (ha : InColour n colour true a)
    (hv : InColour n colour true v) (he : x + (k - 1) * a = v) :
    HasRed k n colour := by
  refine ⟨x :: List.replicate (k - 1) a, v, by simp; omega, by simpa using he, ?_, hv⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · rwa [List.eq_of_mem_replicate hy]

/-- The exact natural endpoint for the rational slope `k + 1/q`. -/
@[expose] public def fixedKEndpoint (k q l : ℕ) : ℕ :=
  ⌊((k : ℚ) + 1 / q) * l⌋₊

private theorem scaledEndpoint {k q l x : ℕ} (hq : 0 < q)
    (hx : 3 * q * x ≤ (3 * q * k + 3) * l) : x ≤ fixedKEndpoint k q l := by
  have hx' : (3 * (q : ℚ)) * x ≤ (3 * q * k + 3) * l := by exact_mod_cast hx
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  apply Nat.le_floor
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 3 * q by positivity)
  calc
    (3 * (q : ℚ)) * x ≤ (3 * q * k + 3) * l := hx'
    _ = 3 * q * (((k : ℚ) + 1 / q) * l) := by field_simp

private theorem fitsSlope {k q l p d t : ℕ} (hq : 0 < q) (hd : 3 * q ≤ d)
    (hp : p ≤ 3 * q * k + 3) (ht : d * t ≤ l) : p * t ≤ fixedKEndpoint k q l := by
  apply scaledEndpoint hq
  calc
    3 * q * (p * t) = p * (3 * q * t) := by ring
    _ ≤ (3 * q * k + 3) * l :=
      Nat.mul_le_mul hp ((Nat.mul_le_mul_right t hd).trans ht)

private theorem blockFraction {d p t : ℕ} (ht : 0 < t) (hp : 0 < p) :
    ((d * t : ℕ) : ℚ) / ((p * t : ℕ) : ℚ) = (d : ℚ) / p := by
  push_cast
  field_simp

private theorem unaryForces {l n : ℕ} (hl : 0 < l) (hln : l ≤ n) :
    Forces 1 l n := by
  intro colour
  by_cases hred : ∃ x, InColour n colour true x
  · obtain ⟨x, hx⟩ := hred
    exact Or.inl ⟨[x], x, rfl, by simp, by simpa using hx, hx⟩
  · have blue {x : ℕ} (hx : 0 < x) (hxn : x ≤ n) : InColour n colour false x := by
      exact ⟨hx, hxn, Bool.eq_false_iff.mpr (fun h => hred ⟨x, hx, hxn, h⟩)⟩
    refine Or.inr ⟨List.replicate l l, 1, by simp, ?_, ?_, blue (by decide) (by omega)⟩
    · simp [List.map_replicate, nsmul_eq_mul]
      have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hl)
      field_simp
    · intro x hx
      obtain rfl := List.eq_of_mem_replicate hx
      exact blue hl hln

/-- For fixed `k ≥ 2` and every positive `q`, the endpoint with slope `k + 1/q`
forces a solution for every sufficiently large reciprocal arity. -/
private theorem eventualFixedKNonunary (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    ∃ L : ℕ, ∀ l ≥ L, Forces k l (fixedKEndpoint k q l) := by
  let d := 3 * q
  let p₁ := d * k + 1
  let p₂ := d * k + 2
  let M := 2 * q * k + 1
  let T := d * M
  let h := k - 1
  let D := p₁ * p₂ * k * M
  let b₁ := p₂ * k * M
  let b₂ := (d * h + 1) * p₂ * k * M
  let b₃ := p₂ * M
  let b₄ := 2 * p₁ * M
  let b₅ := p₁ * p₂
  let B := b₁ + b₂ + b₃ + b₄ + b₅
  have hk₀ : 0 < k := by omega
  have hq₀ : 0 < q := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hp₁ : 0 < p₁ := Nat.succ_pos _
  have hp₂ : 0 < p₂ := by dsimp [p₂]; omega
  have hM : 0 < M := Nat.succ_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  have hb₃ : 0 < b₃ := by dsimp [b₃]; positivity
  have hb₄ : 0 < b₄ := by dsimp [b₄]; positivity
  have hb₅ : 0 < b₅ := by dsimp [b₅]; positivity
  have hkh : k = h + 1 := by dsimp [h]; omega
  have hdk : d ≤ d * k := Nat.le_mul_of_pos_right _ hk₀
  have hkM : k ≤ M := by
    have hh := Nat.le_mul_of_pos_left k (show 0 < 2 * q by positivity)
    dsimp [M]
    omega
  have hT : d * k ≤ T := Nat.mul_le_mul_left _ hkM
  have hp₁M : 2 * p₁ + 1 = 3 * M := by dsimp [p₁, d, M]; ring
  have hp₂M : 2 * p₂ = 3 * M + 1 := by dsimp [p₂, d, M]; ring
  have hpM : p₁ + p₂ = 3 * M := by omega
  have hp₁Rat : (p₁ : ℚ) = (d : ℚ) * k + 1 := by simp [p₁]
  have hp₂Rat : (p₂ : ℚ) = (d : ℚ) * k + 2 := by simp [p₂]
  have hMRat : (M : ℚ) = 2 * (q : ℚ) * k + 1 := by simp [M]
  have hhRat : (k : ℚ) = (h : ℚ) + 1 := by exact_mod_cast hkh
  have mass₁ : (b₁ : ℚ) / D + ((d * k : ℕ) : ℚ) / p₁ = 1 := by
    dsimp only [b₁, D]
    push_cast
    field_simp
    rw [hp₁Rat]
    ring
  have mass₂ : (b₂ : ℚ) / D + (d : ℚ) / p₁ = 1 := by
    dsimp only [b₂, D]
    push_cast
    field_simp
    rw [hp₁Rat, hhRat]
    ring
  have mass₃ : (b₃ : ℚ) / D + (d : ℚ) / p₁ = 1 / (k : ℚ) := by
    dsimp only [b₃, D]
    push_cast
    field_simp
    rw [hp₁Rat]
    ring
  have mass₄ : (b₄ : ℚ) / D + (d : ℚ) / p₂ = 1 / (k : ℚ) := by
    dsimp only [b₄, D]
    push_cast
    field_simp
    rw [hp₂Rat]
    ring
  have mass₅ : (b₅ : ℚ) / D + ((q : ℚ) / M + (q : ℚ) / M) = 1 / (k : ℚ) := by
    dsimp only [b₅, D]
    push_cast
    field_simp
    rw [hMRat]
    ring
  obtain ⟨N₀, H₀, available⟩ := boundedLists k D B T hk₀ hD (by dsimp [B]; positivity)
  refine ⟨max N₀ (max (H₀ + T + d * (2 * h) + k) (d * h)), ?_⟩
  intro l hl colour
  by_contra hn
  let n := fixedKEndpoint k q l
  have avoidR : ¬ HasRed k n colour := fun hr => hn (Or.inl hr)
  have avoidB : ¬ HasBlue l n colour := fun hb => hn (Or.inr hb)
  have hl₀ : N₀ ≤ l := (le_max_left _ _).trans hl
  have hl₁ : H₀ + T + d * (2 * h) + k ≤ l :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hl₂ : d * h ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hln : l ≤ n := by
    apply scaledEndpoint hq₀
    apply Nat.mul_le_mul_right
    have := Nat.le_mul_of_pos_right (3 * q) hk₀
    omega
  have hkn : k ≤ n := (show k ≤ l by omega).trans hln
  obtain ⟨H, hH, lists⟩ := available n (hl₀.trans hln) colour avoidR
  have redOrBlue (x : ℕ) (hx : 0 < x) (hxn : x ≤ n) :
      InColour n colour true x ∨ InColour n colour false x := by
    cases hc : colour x
    · exact Or.inr ⟨hx, hxn, hc⟩
    · exact Or.inl ⟨hx, hxn, hc⟩
  have hp₁ub : p₁ ≤ 3 * q * k + 3 := by dsimp [p₁, d]; omega
  have hp₂ub : p₂ ≤ 3 * q * k + 3 := by dsimp [p₂, d]; omega
  rcases redOrBlue 1 (by decide) (by omega) with hr₁ | hb₀
  · -- Red 1 forces blue k. A single residue makes both shifted denominators multiples of M.
    have hkb : InColour n colour false k := by
      refine (redOrBlue k hk₀ hkn).resolve_left (fun hkr => avoidR ?_)
      exact redSum hk₀ hr₁ hr₁ hkr (by simp; omega)
    obtain ⟨s, z, hs, hsT, hsz⟩ :=
      residueLength H l T (d * (2 * h)) (by dsimp [T]; positivity) (by omega)
    let t := M * z + 2 * h
    have hst : l = s + d * t := by
      rw [hsz]
      dsimp [T, t]
      ring
    have ht : 0 < t := by dsimp [t, h]; omega
    have hds : d * t ≤ l := by omega
    have hsle : s ≤ H + T := hsT.le
    have hs₀ : s ≤ l := by omega
    have hm₁ := lists b₃ hb₃ (by dsimp [B]; omega) s hs hsle
    have hm₂ := lists b₄ hb₄ (by dsimp [B]; omega) s hs hsle
    have hm₃ := lists b₅ hb₅ (by dsimp [B]; omega) s hs hsle
    have hls : l - s = d * t := by omega
    have hn₁ := forceRed avoidB hkb (x := p₁ * t) (by positivity)
      (fitsSlope hq₀ (le_refl d) hp₁ub hds) hm₁ hs₀
      (by rw [hls, blockFraction ht hp₁]; exact mass₃)
    have hn₂ := forceRed avoidB hkb (x := p₂ * t) (by positivity)
      (fitsSlope hq₀ (le_refl d) hp₂ub hds) hm₂ hs₀
      (by rw [hls, blockFraction ht hp₂]; exact mass₄)
    let w₁ := p₁ * z + 3 * h
    let w₂ := p₂ * z + 3 * h
    let y₁ := M * w₁
    let y₂ := M * w₂
    have hw₁ : 0 < w₁ := by dsimp [w₁, h]; omega
    have hw₂ : 0 < w₂ := by dsimp [w₂, h]; omega
    have hy₁ : y₁ = p₁ * t + h := calc
      M * w₁ = p₁ * (M * z) + (3 * M) * h := by dsimp [w₁]; ring
      _ = p₁ * t + h := by rw [← hp₁M]; dsimp [t]; ring
    have hy₂ : y₂ + h = p₂ * t := calc
      M * w₂ + h = p₂ * (M * z) + (3 * M + 1) * h := by dsimp [w₂]; ring
      _ = p₂ * t := by rw [← hp₂M]; dsimp [t]; ring
    have hy₁n : y₁ ≤ n := by
      apply scaledEndpoint hq₀
      change d * y₁ ≤ (d * k + 3) * l
      calc
        d * y₁ = p₁ * (d * t) + d * h := by rw [hy₁]; ring
        _ ≤ p₁ * l + l := Nat.add_le_add (Nat.mul_le_mul_left _ hds) hl₂
        _ ≤ (d * k + 3) * l := by
          rw [← Nat.succ_mul]
          apply Nat.mul_le_mul_right
          dsimp [p₁]
          omega
    have hy₂n : y₂ ≤ n := (show y₂ ≤ p₂ * t by omega).trans hn₂.2.1
    have hy₁b : InColour n colour false y₁ :=
      (redOrBlue y₁ (by dsimp [y₁]; positivity) hy₁n).resolve_left fun hy =>
        avoidR (redSum hk₀ hn₁ hr₁ hy (by simpa [h] using hy₁.symm))
    have hy₂b : InColour n colour false y₂ :=
      (redOrBlue y₂ (by dsimp [y₂]; positivity) hy₂n).resolve_left fun hy =>
        avoidR (redSum hk₀ hy hr₁ hn₂ (by simpa [h] using hy₂))
    have hblocks : q * w₁ + q * w₂ = d * t := calc
      q * w₁ + q * w₂ = q * ((p₁ + p₂) * z + 6 * h) := by dsimp [w₁, w₂]; ring
      _ = d * t := by rw [hpM]; dsimp [d, t]; ring
    have hblock₁ := blueList_replicate hy₁b (q * w₁)
    have hblock₂ := blueList_replicate hy₂b (q * w₂)
    rw [show y₁ = M * w₁ from rfl, blockFraction hw₁ hM] at hblock₁
    rw [show y₂ = M * w₂ from rfl, blockFraction hw₂ hM] at hblock₂
    obtain ⟨u, hu, hsum, hall⟩ := blueList_append hm₃ (blueList_append hblock₁ hblock₂)
    exact avoidB ⟨u, k, by omega, hsum.trans mass₅, hall, hkb⟩
  · -- Blue 1 forces a red pair x and k*x.
    obtain ⟨s, t, hs, hsT, hst⟩ := residueLength H l (d * k) 0 (by positivity) (by omega)
    have ht : 0 < t := by
      by_contra hzero
      have : t = 0 := by omega
      simp [this] at hst
      omega
    have hsle : s ≤ H + T := by omega
    have hs₀ : s ≤ l := by omega
    have hls : l - s = (d * k) * t := by omega
    have hm₁ := lists b₁ hb₁ (by dsimp [B]; omega) s hs hsle
    have hm₂ := lists b₂ hb₂ (by dsimp [B]; omega) s hs hsle
    have hx := forceRed avoidB hb₀ (x := p₁ * t) (by positivity)
      (fitsSlope hq₀ hdk hp₁ub (by omega)) hm₁ hs₀ (by
        rw [hls, blockFraction ht hp₁]
        simpa using mass₁)
    have hxk := forceRed avoidB hb₀ (x := p₁ * (k * t)) (by positivity)
      (fitsSlope hq₀ (le_refl d) hp₁ub (by rw [← Nat.mul_assoc]; omega)) hm₂ hs₀ (by
        rw [hls, Nat.mul_assoc, blockFraction (Nat.mul_pos hk₀ ht) hp₁]
        simpa using mass₂)
    apply avoidR
    exact redSum hk₀ hx hx hxk (by
      calc
        p₁ * t + (k - 1) * (p₁ * t) = (k - 1 + 1) * (p₁ * t) := by ring
        _ = p₁ * (k * t) := by rw [show k - 1 + 1 = k by omega]; ring)

private theorem lowerForcing {k l n : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hf : Forces k l n) : k * l + k - 1 ≤ n := by
  by_contra hsmall
  let colour (x : ℕ) : Bool := decide (x < k ∨ k * l ≤ x)
  rcases hf colour with ⟨u, v, hlen, hsum, hu, hv⟩ | ⟨u, v, hlen, hsum, hu, hv⟩
  · have hred (x : ℕ) (hx : InColour n colour true x) : x < k ∨ k * l ≤ x :=
      of_decide_eq_true hx.2.2
    have hall : k ≤ u.sum := by
      have h := List.sum_le_sum (l := u) (f := fun _ => 1) (g := id)
        (fun x hx => (hu x hx).1)
      simpa [List.map_const', hlen] using h
    rcases hred v hv with hvs | hvl
    · omega
    · by_cases hb : ∃ x ∈ u, k * l ≤ x
      · obtain ⟨x, hx, hxl⟩ := hb
        obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
        have hmin (w : List ℕ) (hw : ∀ y ∈ w, 0 < y) : w.length ≤ w.sum := by
          have hh := List.sum_le_sum (l := w) (f := fun _ => 1) (g := id) hw
          simpa [List.map_const'] using hh
        have ha := hmin a (fun y hy => (hu y (by simp [hy])).1)
        have hb := hmin b (fun y hy => (hu y (by simp [hy])).1)
        simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at *
        have := hv.2.1
        omega
      · have hmax := List.sum_le_length_nsmul u (k - 1) (fun x hx => by
          have hs := (hred x (hu x hx)).resolve_right (fun hx' => hb ⟨x, hx, hx'⟩)
          omega)
        have hprod := Nat.mul_lt_mul_of_pos_left (show k - 1 < l by omega)
          (show 0 < k by omega)
        have hmax' : v ≤ k * (k - 1) := by simpa [hlen, hsum, nsmul_eq_mul] using hmax
        omega
  · have hblue (x : ℕ) (hx : InColour n colour false x) : k ≤ x ∧ x ≤ k * l - 1 := by
      have hh : ¬ (x < k ∨ k * l ≤ x) := of_decide_eq_false hx.2.2
      omega
    have hkv : (k : ℚ) ≤ v := by exact_mod_cast (hblue v hv).1
    have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    have hqv : (1 : ℚ) / v ≤ 1 / k := one_div_le_one_div_of_le hkq hkv
    have hkl₀ : 0 < k * l - 1 := by
      have := Nat.mul_le_mul (show 2 ≤ k from hk) (show 2 ≤ l by omega)
      omega
    have hklq : (0 : ℚ) < ((k * l - 1 : ℕ) : ℚ) := by exact_mod_cast hkl₀
    have hsumle := List.sum_le_sum (l := u) (f := fun _ => (1 : ℚ) / (k * l - 1 : ℕ))
      (g := fun x : ℕ => (1 : ℚ) / x) (fun x hx =>
        one_div_le_one_div_of_le (by exact_mod_cast (hu x hx).1)
          (by exact_mod_cast (hblue x (hu x hx)).2))
    rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul, mul_one_div, hsum]
      at hsumle
    have hgap : (1 : ℚ) / k < (l : ℚ) / (k * l - 1 : ℕ) := by
      apply (div_lt_div_iff₀ hkq hklq).2
      have h : ((k * l - 1 : ℕ) : ℚ) < (k : ℚ) * l := by
        exact_mod_cast (show k * l - 1 < k * l by omega)
      linarith only [h]
    exact hgap.not_ge (hsumle.trans hqv)

/-- Eventual forcing holds exactly at positive additive arity, with positive `q` for `k ≥ 2`. -/
public theorem eventualFixedK (k q : ℕ) :
    (∃ L : ℕ, ∀ l ≥ L, Forces k l (fixedKEndpoint k q l)) ↔
      1 ≤ k ∧ (k = 1 ∨ 1 ≤ q) := by
  constructor
  · rintro ⟨L, hL⟩
    have hk : 1 ≤ k := by
      by_contra h
      have hz : k = 0 := by omega
      subst k
      rcases hL L le_rfl (fun _ => true) with
        ⟨u, v, hlen, hsum, _, hv⟩ | ⟨_, _, _, _, _, hv⟩
      · obtain rfl := List.length_eq_zero_iff.mp hlen
        simp at hsum
        have := hv.1
        omega
      · simp [InColour] at hv
    refine ⟨hk, ?_⟩
    by_cases h : k = 1
    · exact Or.inl h
    right
    by_contra hq
    have hz : q = 0 := by omega
    subst q
    let l := max k L
    have hlo : k * l + k - 1 ≤ fixedKEndpoint k 0 l :=
      lowerForcing (by omega) (le_max_left k L) (hL l (le_max_right k L))
    have he : fixedKEndpoint k 0 l = k * l := by
      unfold fixedKEndpoint
      rw [Nat.cast_zero, div_zero, add_zero, ← Nat.cast_mul, Nat.floor_natCast]
    have hlt : k * l < k * l + k - 1 := by omega
    exact (not_le_of_gt hlt) (he ▸ hlo)
  · rintro ⟨hk, hq⟩
    by_cases h : 2 ≤ k
    · exact eventualFixedKNonunary k q h (hq.resolve_left (by omega))
    have : k = 1 := by omega
    subst k
    refine ⟨1, fun l hl => unaryForces hl ?_⟩
    apply Nat.le_floor
    have hnon : (0 : ℚ) ≤ (1 : ℚ) / q := by positivity
    have hbase : (1 : ℚ) ≤ 1 + 1 / q := le_add_of_nonneg_right hnon
    have hm := mul_le_mul_of_nonneg_right hbase (show (0 : ℚ) ≤ l by positivity)
    simpa using hm

/-- The least endpoint with the two-color forcing property for the given arities. -/
@[expose] public noncomputable def offDiagonalRado (k l : ℕ) : ℕ :=
  sInf {n : ℕ | Forces k l n}

private theorem forcesExist {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ n, Forces k l n := by
  obtain ⟨R, _, hR⟩ := additiveMulticolor k l hk
  refine ⟨l * 1 * R, fun colour => ?_⟩
  by_cases hr : HasRed k (l * 1 * R) colour
  · exact Or.inl hr
  · obtain ⟨a, ha, _, hblue⟩ := redMap hl (by decide : 0 < (1 : ℕ)) le_rfl hr hR
    have haBlue : InColour (l * 1 * R) colour false a := by simpa using hblue 1 (by decide) hl
    obtain ⟨u, hlen, hsum, hu⟩ := blueList_replicate (hblue l hl le_rfl) l
    have hmass : (l : ℚ) / ((l * 1 * a : ℕ) : ℚ) = 1 / (a : ℚ) := by
      push_cast
      field_simp
    exact Or.inr ⟨u, a, hlen, hsum.trans hmass, hu, haBlue⟩

private theorem lowerForcingProduct {k l n : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hf : Forces k l n) : k * l ≤ n := by
  by_contra hn
  let colour (x : ℕ) : Bool := decide (x < k)
  rcases hf colour with ⟨u, v, hlen, hsum, hu, hv⟩ | ⟨u, v, hlen, hsum, hu, hv⟩
  · have hshort : v < k := of_decide_eq_true hv.2.2
    have hsumMin := List.sum_le_sum (l := u) (f := fun _ => 1) (g := id)
      (fun x hx => (hu x hx).1)
    have hlong : k ≤ v := by simpa [List.map_const', hlen, hsum] using hsumMin
    omega
  · have hprod : k ≤ k * l := by simpa using Nat.mul_le_mul_left k hl
    have hkl : 0 < k * l - 1 := by omega
    have hklq : (0 : ℚ) < ((k * l - 1 : ℕ) : ℚ) := by exact_mod_cast hkl
    have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkv : (k : ℚ) ≤ v := by
      exact_mod_cast (Nat.le_of_not_gt (of_decide_eq_false hv.2.2))
    have hsumMin := List.sum_le_sum (l := u)
      (f := fun _ => (1 : ℚ) / (k * l - 1 : ℕ))
      (g := fun x : ℕ => (1 : ℚ) / x) (fun x hx =>
        one_div_le_one_div_of_le (by exact_mod_cast (hu x hx).1)
          (by
            have hxn := (hu x hx).2.1
            exact_mod_cast (show x ≤ k * l - 1 by omega)))
    rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul, mul_one_div, hsum]
      at hsumMin
    have hgap : (1 : ℚ) / k < (l : ℚ) / (k * l - 1 : ℕ) := by
      apply (div_lt_div_iff₀ hkq hklq).2
      rw [one_mul]
      exact_mod_cast (show k * l - 1 < l * k by rw [Nat.mul_comm l k]; omega)
    exact hgap.not_ge (hsumMin.trans (one_div_le_one_div_of_le hkq hkv))

private theorem unaryExact (l : ℕ) (hl : 0 < l) : offDiagonalRado 1 l = l := by
  have forcing := unaryForces hl (le_refl l)
  apply le_antisymm (Nat.sInf_le forcing)
  have h := Nat.sInf_mem (show {n : ℕ | Forces 1 l n}.Nonempty from ⟨l, forcing⟩)
  let n := offDiagonalRado 1 l
  change Forces 1 l n at h
  rcases h (fun _ => false) with ⟨u, v, _, _, _, hv⟩ | ⟨u, v, hlen, hsum, hu, hv⟩
  · simp [InColour] at hv
  have hn : 0 < n := by have := hv.1; have := hv.2.1; omega
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hs := List.sum_le_sum (l := u) (f := fun _ => (1 : ℚ) / n)
    (g := fun x : ℕ => (1 : ℚ) / x) (fun x hx =>
      one_div_le_one_div_of_le (by exact_mod_cast (hu x hx).1)
        (by exact_mod_cast (hu x hx).2.1))
  rw [List.map_const', List.sum_replicate, hlen, nsmul_eq_mul, mul_one_div, hsum] at hs
  have hvq : (1 : ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv.1)
  have htop : (1 : ℚ) / v ≤ 1 / 1 := one_div_le_one_div_of_le (by decide) hvq
  have hle : (l : ℚ) ≤ (n : ℚ) := by
    have := (div_le_iff₀ hnq).1 (show (l : ℚ) / n ≤ 1 by simpa using hs.trans htop)
    simpa using this
  exact_mod_cast hle

/-- Positive arities have a least forcing endpoint, with lower bounds, exact unary values,
and limiting slope. -/
public theorem fixedKThresholdLimit (k : ℕ) (hk : 1 ≤ k) :
    (∀ l ≥ k, k * l + k - 1 ≤ offDiagonalRado k l) ∧
    (∀ l ≥ 1, k * l ≤ offDiagonalRado k l) ∧
    (k = 1 → ∀ l ≥ 1, offDiagonalRado k l = l) ∧
    offDiagonalRado k 1 = k ∧
    (∀ l ≥ 1, IsLeast {n : ℕ | Forces k l n} (offDiagonalRado k l)) ∧
    Filter.Tendsto (fun l : ℕ => (offDiagonalRado k l : ℝ) / l)
      Filter.atTop (nhds (k : ℝ)) := by
  have least (l : ℕ) (hl : 1 ≤ l) : IsLeast {n : ℕ | Forces k l n} (offDiagonalRado k l) :=
    ⟨Nat.sInf_mem (forcesExist hk hl : {n : ℕ | Forces k l n}.Nonempty),
      fun _ hn => Nat.sInf_le hn⟩
  have unary : k = 1 → ∀ l ≥ 1, offDiagonalRado k l = l := by
    rintro rfl l hl
    exact unaryExact l hl
  have lower (l : ℕ) (hl : k ≤ l) : k * l + k - 1 ≤ offDiagonalRado k l := by
    by_cases h : 2 ≤ k
    · exact lowerForcing h hl (least l (hk.trans hl)).1
    · have he : k = 1 := by omega
      rw [unary he l (hk.trans hl), he]
      simp
  have productBound (l : ℕ) (hl : 1 ≤ l) : k * l ≤ offDiagonalRado k l := by
    by_cases h : k ≤ l
    · have := lower l h
      omega
    · exact lowerForcingProduct (by omega) hl (least l hl).1
  have reciprocalUnary : offDiagonalRado k 1 = k := by
    apply le_antisymm _ (by simpa using productBound 1 le_rfl)
    apply Nat.sInf_le
    change Forces k 1 k
    intro colour
    by_cases hBlue : ∃ x, InColour k colour false x
    · obtain ⟨x, hx⟩ := hBlue
      exact Or.inr ⟨[x], x, rfl, by simp, by simpa using hx, hx⟩
    · have red {x : ℕ} (hx : 0 < x) (hxn : x ≤ k) : InColour k colour true x := by
        refine ⟨hx, hxn, ?_⟩
        cases hc : colour x
        · exact (hBlue ⟨x, hx, hxn, hc⟩).elim
        · rfl
      refine Or.inl ⟨List.replicate k 1, k, by simp, by simp, ?_, red hk le_rfl⟩
      intro x hx
      obtain rfl := List.eq_of_mem_replicate hx
      exact red (by decide) hk
  refine ⟨lower, productBound, unary, reciprocalUnary, least, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨L, hL⟩ := (eventualFixedK k (q + 1)).2 ⟨hk, Or.inr (by omega)⟩
  refine ⟨max 1 L, fun l hl => ?_⟩
  have hl₁ := (le_max_left 1 L).trans hl
  have hLl := (le_max_right 1 L).trans hl
  have hpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlo : (k : ℝ) * l ≤ offDiagonalRado k l := by exact_mod_cast productBound l hl₁
  have hf : offDiagonalRado k l ≤ fixedKEndpoint k (q + 1) l :=
    (least l hl₁).2 (hL l hLl)
  have hfloor : (fixedKEndpoint k (q + 1) l : ℚ) ≤ ((k : ℚ) + 1 / (↑(q + 1) : ℚ)) * l :=
    Nat.floor_le (by positivity)
  have hhi : (offDiagonalRado k l : ℝ) ≤ ((k : ℝ) + 1 / (q + 1 : ℝ)) * l := by
    have hr : (fixedKEndpoint k (q + 1) l : ℝ) ≤ ((k : ℝ) + 1 / (q + 1 : ℝ)) * l := by
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
        Nat.cast_add, Nat.cast_one] using (Rat.cast_le (K := ℝ)).2 hfloor
    exact (by exact_mod_cast hf : (offDiagonalRado k l : ℝ) ≤ _).trans hr
  have hlower : (k : ℝ) ≤ (offDiagonalRado k l : ℝ) / l := (le_div_iff₀ hpos).2 hlo
  have hupper : (offDiagonalRado k l : ℝ) / l ≤ (k : ℝ) + 1 / (q + 1 : ℝ) :=
    (div_le_iff₀ hpos).2 hhi
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

end GaiserZavhorodko
