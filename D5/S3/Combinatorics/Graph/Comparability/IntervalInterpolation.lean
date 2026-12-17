/- GID: D5/S3/Combinatorics/Graph/Comparability/IntervalInterpolation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Comparability/IntervalInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Archimedean.Real.Basic, mathlib/module/Mathlib.Algebra.Order.Floor.Semiring, mathlib/module/Mathlib.Topology.LocallyFinite, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Bilinear interval counts give a feasible discrete recovery of each long maximal chain. -/

import D5.S3.Combinatorics.Graph.Comparability.RoundedCuts
import D5.S3.Analysis.IntervalDivision.EqualHeight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Ring

/-! Bilinear interpolation and rounding for long maximal chains. -/

namespace D5.S3.Combinatorics.Graph.Comparability

/-- The nonnegative natural rounding operations used by §6. For real coordinates,
`embed` is the natural-number cast and the two roundings are natural floor and ceiling. -/
structure NaturalRounding (R : Type) [LE R] where
  embed : Nat → R
  floor : R → Nat
  ceil : R → Nat
  embed_le_embed {m n : Nat} : embed m ≤ embed n ↔ m ≤ n
  le_floor {m : Nat} {x : R} : embed 0 ≤ x → (m ≤ floor x ↔ embed m ≤ x)
  ceil_le {m : Nat} {x : R} : ceil x ≤ m ↔ x ≤ embed m

variable {R : Type} [LE R]

namespace NaturalRounding

variable [Std.IsLinearOrder R] (ρ : NaturalRounding R)

private theorem floor_embed (m : Nat) : ρ.floor (ρ.embed m) = m := by
  have nonneg : ρ.embed 0 ≤ ρ.embed m := ρ.embed_le_embed.2 (Nat.zero_le _)
  exact Nat.le_antisymm (ρ.embed_le_embed.1 ((ρ.le_floor nonneg).1 (Nat.le_refl _)))
    ((ρ.le_floor nonneg).2 (Std.le_refl _))

private theorem ceil_embed (m : Nat) : ρ.ceil (ρ.embed m) = m :=
  Nat.le_antisymm (ρ.ceil_le.2 (Std.le_refl _))
    (ρ.embed_le_embed.1 (ρ.ceil_le.1 (Nat.le_refl _)))

omit [Std.IsLinearOrder R] in
private theorem not_succ_floor_le {x : R} (nonneg : ρ.embed 0 ≤ x) :
    ¬ ρ.embed (ρ.floor x + 1) ≤ x := by
  intro hx
  have impossible := (ρ.le_floor nonneg).2 hx
  omega

private theorem floor_ceil_bounds {x : R} {c : Nat}
    (nonneg : ρ.embed 0 ≤ x) (bounded : x ≤ ρ.embed c) :
    ρ.floor x ≤ ρ.ceil x ∧ ρ.ceil x ≤ ρ.floor x + 1 ∧ ρ.ceil x ≤ c := by
  have floorBelow : ρ.embed (ρ.floor x) ≤ x := (ρ.le_floor nonneg).1 (Nat.le_refl _)
  have ceilAbove : x ≤ ρ.embed (ρ.ceil x) := ρ.ceil_le.1 (Nat.le_refl _)
  refine ⟨ρ.embed_le_embed.1 (Std.le_trans floorBelow ceilAbove), ρ.ceil_le.2 ?_,
    ρ.ceil_le.2 bounded⟩
  exact (Std.le_total (a := x) (b := ρ.embed (ρ.floor x + 1))).resolve_right
    (ρ.not_succ_floor_le nonneg)

end NaturalRounding

/-- The ordered coordinates and common value of the §6 division after scaling from
`[0,1]` to `[0,c]`. The paper's continuity hypothesis is used to obtain these data. -/
structure EqualHeightDivision (ρ : NaturalRounding R) (c p : Nat)
    (f : R → R → R) (x : Nat → R) (t : R) : Prop where
  start : x 0 = ρ.embed 0
  finish : x p = ρ.embed c
  ordered : ∀ i < p, x i ≤ x (i + 1)
  equalHeight : ∀ i < p, f (x i) (x (i + 1)) = t

/-- The existential conclusion of Bourneuf et al. v1 §6, Lemma
`exists-k-division`, after applying it to `g(u,v) = f(c*u,c*v)`. -/
def ExistsEqualHeightDivision (ρ : NaturalRounding R) (c p : Nat)
    (f : R → R → R) : Prop :=
  ∃ x t, EqualHeightDivision ρ c p f x t

/-- The §6 bounds from interpolation and interval inclusion. The inner interval
is used once its rounded endpoints are ordered. The outer one always encloses
`[x,y]`, including when both real endpoints lie in one grid cell. -/
def IntervalCountInterpolationBounds (ρ : NaturalRounding R) (c : Nat)
    (μ : Nat → Nat → Nat) (f : R → R → R) : Prop :=
  ∀ ⦃x y : R⦄, ρ.embed 0 ≤ x → x ≤ y → y ≤ ρ.embed c →
    (ρ.ceil x ≤ ρ.floor y → ρ.embed (μ (ρ.ceil x) (ρ.floor y)) ≤ f x y) ∧
    f x y ≤ ρ.embed (μ (ρ.floor x) (ρ.ceil y))

variable [Std.IsLinearOrder R]

private theorem division_in_bounds {ρ : NaturalRounding R} {c p : Nat}
    {f : R → R → R} {x : Nat → R} {t : R}
    (division : EqualHeightDivision ρ c p f x t) {i : Nat} (hi : i ≤ p) :
    ρ.embed 0 ≤ x i ∧ x i ≤ ρ.embed c := by
  have orderedFrom (i j : Nat) (hij : i ≤ j) (hj : j ≤ p) : x i ≤ x j := by
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst i
      exact Std.le_refl _
    | succ j ih =>
      by_cases he : i = j + 1
      · rw [he]
        exact Std.le_refl _
      · exact Std.le_trans (ih (by omega) (by omega)) (division.ordered j (by omega))
  exact ⟨division.start ▸ orderedFrom 0 i (Nat.zero_le _) hi,
    division.finish ▸ orderedFrom i p hi (Nat.le_refl _)⟩

/-- The long-branch length bound forces at least one inner rounded interval to
have (r) strict interior indices. The first left endpoint is exactly integral. -/
private theorem exists_long_inner {a b : Nat → Nat} {p c r : Nat}
    (positive : 0 < p) (long : (r + 1) * p ≤ c)
    (start : b 0 = 0) (finish : a p = c)
    (width : ∀ i < p, b i ≤ a i + 1) :
    ∃ i < p, b i + r + 1 ≤ a (i + 1) := by
  apply Classical.byContradiction
  intro h
  have short (i : Nat) (hi : i < p) : a (i + 1) ≤ b i + r := by
    apply Classical.byContradiction
    intro hgap
    exact h ⟨i, hi, by omega⟩
  have accumulated (i : Nat) (hi : i < p) : a (i + 1) ≤ r + (r + 1) * i := by
    induction i with
    | zero => simpa [start] using short 0 positive
    | succ i ih =>
      rw [Nat.mul_succ]
      have previous := ih (by omega)
      have next := short (i + 1) hi
      have w := width (i + 1) hi
      omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [Nat.mul_succ] at long
  have hend : a (i + 1) = c := finish
  have last := accumulated i (Nat.lt_succ_self _)
  omega

/-- Round the §6 division and prove the hypotheses of the discrete path theorem.
Saturation and irreflexivity supply `shortEmpty`, and the chain supplies `chainCount`. -/
private theorem round_equalHeightDivision [LT R] [Std.LawfulOrderLT R] {ρ : NaturalRounding R} {c n p : Nat}
    {μ : Nat → Nat → Nat} {f : R → R → R} {x : Nat → R} {t : R}
    (positive : 0 < p) (long : (2 * p + 3) * p ≤ c)
    (division : EqualHeightDivision ρ c p f x t)
    (interpolation : IntervalCountInterpolationBounds ρ c μ f)
    (chainCount : ∀ ⦃i j⦄, i ≤ j → j ≤ c → j - i - 1 ≤ μ i j)
    (shortEmpty : ∀ ⦃i j⦄, i ≤ j → j ≤ i + 1 → j ≤ c → μ i j = 0)
    (properCount : ∀ ⦃i j⦄, i ≤ j → j ≤ c → μ i j < n) :
    let a := fun i => ρ.floor (x i)
    let b := fun i => ρ.ceil (x i)
    let h := ρ.ceil t
    a 0 = 0 ∧ b 0 = 0 ∧ a p = c ∧ b p = c ∧
    (∀ i ≤ p, a i ≤ b i ∧ b i ≤ a i + 1 ∧ b i ≤ c) ∧
    ρ.embed (2 * p + 2) ≤ t ∧
    (∀ i < p, ∃ m : Nat, x i < ρ.embed m ∧ ρ.embed m < x (i + 1)) ∧
    (∀ i < p, b i ≤ a (i + 1) ∧ μ (b i) (a (i + 1)) ≤ h ∧
      h ≤ μ (a i) (b (i + 1))) ∧
    2 * p + 2 ≤ h ∧ h < n := by
  let a := fun i => ρ.floor (x i)
  let b := fun i => ρ.ceil (x i)
  have a₀ : a 0 = 0 := by simp [a, division.start, ρ.floor_embed]
  have b₀ : b 0 = 0 := by simp [b, division.start, ρ.ceil_embed]
  have aₚ : a p = c := by simp [a, division.finish, ρ.floor_embed]
  have bₚ : b p = c := by simp [b, division.finish, ρ.ceil_embed]
  have valid (i : Nat) (hi : i ≤ p) : a i ≤ b i ∧ b i ≤ a i + 1 ∧ b i ≤ c :=
    let bounds := division_in_bounds division hi
    ρ.floor_ceil_bounds bounds.1 bounds.2
  have interpolated (i : Nat) (hi : i < p) :
      (b i ≤ a (i + 1) → ρ.embed (μ (b i) (a (i + 1))) ≤ t) ∧
      t ≤ ρ.embed (μ (a i) (b (i + 1))) := by
    rw [← division.equalHeight i hi]
    exact interpolation (division_in_bounds division (by omega : i ≤ p)).1
      (division.ordered i hi) (division_in_bounds division (by omega : i + 1 ≤ p)).2
  have outerOrder (i : Nat) (hi : i < p) : a i ≤ b (i + 1) := by
    have floorBelow : ρ.embed (a i) ≤ x i :=
      (ρ.le_floor (division_in_bounds division (by omega : i ≤ p)).1).1 (Nat.le_refl _)
    have ceilAbove : x (i + 1) ≤ ρ.embed (b (i + 1)) := ρ.ceil_le.1 (Nat.le_refl _)
    exact ρ.embed_le_embed.1 (Std.le_trans floorBelow
      (Std.le_trans (division.ordered i hi) ceilAbove))
  obtain ⟨j, hj, large⟩ := exists_long_inner (r := 2 * p + 2) positive long b₀ aₚ
    (fun i hi => (valid i (by omega)).2.1)
  have innerRight := valid (j + 1) (by omega)
  have largeCount := chainCount (show b j ≤ a (j + 1) by omega)
    (show a (j + 1) ≤ c by omega)
  have lower : ρ.embed (2 * p + 2) ≤ t :=
    Std.le_trans (ρ.embed_le_embed.2 (show 2 * p + 2 ≤ μ (b j) (a (j + 1)) by omega))
      ((interpolated j hj).1 (by omega))
  have nextInteger (i : Nat) (hi : i < p) :
      ¬ (ρ.embed (a i + 1) ≤ x i) ∧ ¬ (x (i + 1) ≤ ρ.embed (a i + 1)) := by
    refine ⟨ρ.not_succ_floor_le (division_in_bounds division (by omega : i ≤ p)).1, ?_⟩
    intro h
    have zero := shortEmpty (outerOrder i hi) (ρ.ceil_le.2 h)
      (valid (i + 1) (by omega)).2.2
    have upper := (interpolated i hi).2
    rw [zero] at upper
    have impossible := ρ.embed_le_embed.1 (Std.le_trans lower upper)
    omega
  have edge (i : Nat) (hi : i < p) :
      b i ≤ a (i + 1) ∧ μ (b i) (a (i + 1)) ≤ ρ.ceil t ∧
      ρ.ceil t ≤ μ (a i) (b (i + 1)) := by
    have hx : x i ≤ ρ.embed (a i + 1) :=
      Std.le_total.resolve_right (nextInteger i hi).1
    have hy : ρ.embed (a i + 1) ≤ x (i + 1) :=
      Std.le_total.resolve_left (nextInteger i hi).2
    have ordered : b i ≤ a (i + 1) := Nat.le_trans (ρ.ceil_le.2 hx)
      ((ρ.le_floor (division_in_bounds division (by omega : i + 1 ≤ p)).1).2 hy)
    have bounds := interpolated i hi
    exact ⟨ordered, ρ.embed_le_embed.1
      (Std.le_trans (bounds.1 ordered) (ρ.ceil_le.1 (Nat.le_refl _))), ρ.ceil_le.2 bounds.2⟩
  exact ⟨a₀, b₀, aₚ, bₚ, valid, lower,
    fun i hi => ⟨a i + 1, Std.not_le.1 (nextInteger i hi).1,
      Std.not_le.1 (nextInteger i hi).2⟩, edge,
    ρ.embed_le_embed.1 (Std.le_trans lower (ρ.ceil_le.1 (Nat.le_refl _))),
    Nat.lt_of_le_of_lt (edge 0 positive).2.2
      (properCount (outerOrder 0 positive) (valid 1 (by omega)).2.2)⟩

/-- Produce an accepted path at the paper's particular rounded height and
show that the height is in the discrete scan. -/
private theorem roundedPath_of_equalHeightDivision [LT R] [Std.LawfulOrderLT R] {ρ : NaturalRounding R} {c n p : Nat}
    {μ : Nat → Nat → Nat} {f : R → R → R} {x : Nat → R} {t : R}
    (positive : 0 < p) (long : (2 * p + 3) * p ≤ c)
    (division : EqualHeightDivision ρ c p f x t)
    (interpolation : IntervalCountInterpolationBounds ρ c μ f)
    (chainCount : ∀ ⦃i j⦄, i ≤ j → j ≤ c → j - i - 1 ≤ μ i j)
    (shortEmpty : ∀ ⦃i j⦄, i ≤ j → j ≤ i + 1 → j ≤ c → μ i j = 0)
    (properCount : ∀ ⦃i j⦄, i ≤ j → j ≤ c → μ i j < n) :
    ρ.ceil t ∈ heights p n ∧ ∃ path : List (Cut c), AcceptedPath μ (ρ.ceil t) p path := by
  obtain ⟨a₀, b₀, aₚ, bₚ, valid, _, _, edges, lo, hi⟩ :=
    round_equalHeightDivision positive long division interpolation chainCount shortEmpty properCount
  exact ⟨mem_heights.2 ⟨lo, hi⟩,
    accepted_of_rounded_endpoints μ _ _ a₀ b₀ aₚ bₚ valid edges⟩

end D5.S3.Combinatorics.Graph.Comparability

namespace D5.S3.Combinatorics.Graph.Comparability.FixedFamily

variable {α : Type}

/-- Maximality of the chain among the vertices in the poset's ranking. -/
def MaximalChainIn (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (c : Nat) : Prop :=
  ∀ v ∈ ranking,
    (∀ i ≤ c, v = chain i ∨ before v (chain i) = true ∨ before (chain i) v = true) →
    ∃ i ≤ c, v = chain i

private theorem adjacentInterval_empty_of_maximal {ranking : List α} {before : α → α → Bool}
    {chain : Nat → α} {c i : Nat} {v : α}
    (irrefl : ∀ u, before u u = false)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (maximal : MaximalChainIn ranking before chain c)
    (hi : i < c) (hv : v ∈ ranking) :
    inOpen before (chain i) (chain (i + 1)) v = false := by
  cases hx : inOpen before (chain i) (chain (i + 1)) v
  · rfl
  · exfalso
    simp only [inOpen, Bool.and_eq_true] at hx
    obtain ⟨left, right⟩ := hx
    have comparable (j : Nat) (hj : j ≤ c) :
        before (chain j) v = true ∨ before v (chain j) = true := by
      rcases Nat.lt_trichotomy j i with hj' | rfl | hj'
      · exact Or.inl (trans (chainOrder hj' (by omega)) left)
      · exact Or.inl left
      · rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with he | hp
        · exact Or.inr (he ▸ right)
        · exact Or.inr (trans right (chainOrder hp hj))
    obtain ⟨j, hj, rfl⟩ := maximal v hv (fun j hj => by
      rcases comparable j hj with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h))
    rcases comparable j hj with h | h <;> simp [irrefl] at h

/-- The three count facts used by the rounding proof for strict intervals in a
maximal chain. An interior chain vertex enters at each successive right endpoint. -/
private theorem intervalCount_rounding_bounds {ranking : List α} {before : α → α → Bool}
    {chain : Nat → α} {c : Nat}
    (ranked : ∀ i ≤ c, chain i ∈ ranking)
    (irrefl : ∀ u, before u u = false)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (maximal : MaximalChainIn ranking before chain c) :
    let μ := intervalCount ranking before chain
    (∀ ⦃i j⦄, i ≤ j → j ≤ c → j - i - 1 ≤ μ i j) ∧
    (∀ ⦃i j⦄, i ≤ j → j ≤ i + 1 → j ≤ c → μ i j = 0) ∧
    (∀ ⦃i j⦄, i ≤ j → j ≤ c → μ i j < ranking.length) := by
  have grows {i j : Nat} (hij : i < j) (hj : j + 1 ≤ c) :
      intervalCount ranking before chain i j < intervalCount ranking before chain i (j + 1) := by
    let inner := inOpen before (chain i) (chain j)
    let outer := inOpen before (chain i) (chain (j + 1))
    have filtered : (ranking.filter outer).filter inner = ranking.filter inner := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      cases he : inner v with
      | false => simp
      | true =>
        have ho : outer v = true := nested (before := before) (chain := chain)
          trans chainOrder (Nat.le_refl i) (Nat.le_of_lt hij) (Nat.le_succ j) hj he
        simp [ho]
    have enters : outer (chain j) = true := by
      simp only [outer, inOpen, Bool.and_eq_true]
      exact ⟨chainOrder hij (by omega), chainOrder (Nat.lt_succ_self j) hj⟩
    have excluded : ¬ inner (chain j) = true := by simp [inner, inOpen, irrefl]
    have strict := List.length_filter_lt_length_iff_exists.2
      ⟨chain j, List.mem_filter.2 ⟨ranked j (by omega), enters⟩, excluded⟩
    rw [filtered] at strict
    exact strict
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hgap : i < j
      · have lower := ih (by omega) (by omega)
        have grown := grows hgap hj
        omega
      · omega
  · intro i j hij hshort hj
    have empty : ∀ v ∈ ranking, ¬ inOpen before (chain i) (chain j) v = true := by
      intro v hv h
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · simp only [inOpen, Bool.and_eq_true] at h
        obtain ⟨left, right⟩ := h
        have loop := trans left right
        simp [irrefl] at loop
      · have he : j = i + 1 := by omega
        subst j
        have zero := adjacentInterval_empty_of_maximal (before := before)
          irrefl trans chainOrder maximal (show i < c by omega) hv
        rw [zero] at h
        contradiction
    unfold intervalCount
    rw [List.filter_eq_nil_iff.2 empty]
    rfl
  · intro i j hij hj
    apply List.length_filter_lt_length_iff_exists.2
    exact ⟨chain i, ranked i (Nat.le_trans hij hj), by simp [inOpen, irrefl]⟩

variable {R : Type} [LE R] [Std.IsLinearOrder R] [LT R] [Std.LawfulOrderLT R]

/-- The existing discrete procedure returns a containing union for a maximal
chain in the long branch once §6 supplies the analytic inputs. -/
private theorem recoverLongChain_of_equalHeightDivision {ρ : NaturalRounding R}
    {ranking : List α} {before : α → α → Bool} {chain : Nat → α} {c p : Nat}
    {f : R → R → R}
    (positive : 0 < p) (long : (2 * p + 3) * p ≤ c)
    (distinct : ranking.Nodup)
    (ranked : ∀ i ≤ c, chain i ∈ ranking)
    (irrefl : ∀ u, before u u = false)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (maximal : MaximalChainIn ranking before chain c)
    (interpolation : IntervalCountInterpolationBounds ρ c (intervalCount ranking before chain) f)
    (equalHeightDivision : ExistsEqualHeightDivision ρ c p f) :
    ∃ (h : Nat) (path : List (Cut c)) (members : List α),
      recoverLongChain ranking before chain c p = some (h, path, members) ∧
      2 * p + 2 ≤ h ∧ h < ranking.length ∧
      AcceptedPath (intervalCount ranking before chain) h p path ∧
      members = assemble ranking before chain h path ∧ ∀ j ≤ c, chain j ∈ members := by
  obtain ⟨x, t, division⟩ := equalHeightDivision
  obtain ⟨chainCount, shortEmpty, properCount⟩ :=
    intervalCount_rounding_bounds ranked irrefl trans chainOrder maximal
  obtain ⟨height, path, accepted⟩ :=
    roundedPath_of_equalHeightDivision positive long division interpolation
      chainCount shortEmpty (n := ranking.length) properCount
  have found := (scanHeights_iff c ranking.length p (intervalCount ranking before chain)).2
    ⟨ρ.ceil t, path, (mem_heights.1 height).1, (mem_heights.1 height).2, accepted⟩
  cases scan : scanHeights c ranking.length p (intervalCount ranking before chain) with
  | none => simp [scan] at found
  | some pair =>
    obtain ⟨h, cuts⟩ := pair
    have returned : recoverLongChain ranking before chain c p =
        some (h, cuts, assemble ranking before chain h cuts) := by
      simp [recoverLongChain, scan]
    exact ⟨h, cuts, _, returned,
      recoverLongChain_sound distinct ranked trans chainOrder returned⟩

end D5.S3.Combinatorics.Graph.Comparability.FixedFamily

namespace D5.S3.Combinatorics.Graph.Comparability

/-- Natural floor and ceiling agree with the paper's grid indices on `[0,c]`. -/
noncomputable def realNaturalRounding : NaturalRounding ℝ where
  embed n := (n : ℝ)
  floor := Nat.floor
  ceil := Nat.ceil
  embed_le_embed := Nat.cast_le
  le_floor hx := Nat.le_floor_iff (by simpa using hx)
  ceil_le := Nat.ceil_le

/-- Below the diagonal use the negated count with the endpoints swapped. For the
paper’s strict interval counts the diagonal entries of `μ` are zero. -/
def signedIntervalCount (μ : Nat → Nat → Nat) (i j : Nat) : ℝ :=
  if i ≤ j then (μ i j : ℝ) else -(μ j i : ℝ)

private def lerp (s a b : ℝ) : ℝ := (1 - s) * a + s * b

private theorem lerp_self (s a : ℝ) : lerp s a a = a := by
  unfold lerp
  ring

private theorem lerp_mono {s a b A B : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : a ≤ A) (hb : b ≤ B) : lerp s a b ≤ lerp s A B :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs'))
    (mul_le_mul_of_nonneg_left hb hs)

/-- The four-corner interpolation in §6, with degenerate grid edges allowed. -/
noncomputable def bilinearIntervalCount (μ : Nat → Nat → Nat) (x y : ℝ) : ℝ :=
  let a := Nat.floor x
  let b := Nat.ceil x
  let d := Nat.floor y
  let e := Nat.ceil y
  let s := x - (a : ℝ)
  let t := y - (d : ℝ)
  lerp t (lerp s (signedIntervalCount μ a d) (signedIntervalCount μ b d))
    (lerp s (signedIntervalCount μ a e) (signedIntervalCount μ b e))

/-- The outer rounded count dominates every signed corner. If the inner
rounded endpoints are ordered, their count is below every corner. -/
private theorem bilinearIntervalCount_bounds {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) :
    IntervalCountInterpolationBounds realNaturalRounding c μ (bilinearIntervalCount μ) := by
  intro x y hx hxy hy
  have hx0 : (0 : ℝ) ≤ x := by simpa only [realNaturalRounding, Nat.cast_zero] using hx
  change y ≤ (c : ℝ) at hy
  let a := Nat.floor x
  let b := Nat.ceil x
  let d := Nat.floor y
  let e := Nat.ceil y
  let s := x - (a : ℝ)
  let t := y - (d : ℝ)
  change (b ≤ d →
      (μ b d : ℝ) ≤ lerp t (lerp s (signedIntervalCount μ a d) (signedIntervalCount μ b d))
        (lerp s (signedIntervalCount μ a e) (signedIntervalCount μ b e))) ∧
      lerp t (lerp s (signedIntervalCount μ a d) (signedIntervalCount μ b d))
        (lerp s (signedIntervalCount μ a e) (signedIntervalCount μ b e)) ≤ (μ a e : ℝ)
  have hab : a ≤ b := Nat.floor_le_ceil x
  have hde : d ≤ e := Nat.floor_le_ceil y
  have hec : e ≤ c := Nat.ceil_le.mpr hy
  have hs : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hx0)
  have hs' : s ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one x).le
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (hx0.trans hxy))
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one y).le
  constructor
  · intro hbd
    have inner_le_corner {i j : Nat} (hib : i ≤ b) (hdj : d ≤ j) (hje : j ≤ e) :
        (μ b d : ℝ) ≤ signedIntervalCount μ i j := by
      rw [signedIntervalCount, ite_eq_left (hib.trans (hbd.trans hdj))]
      exact Nat.cast_le.mpr (counts hib hbd hdj (hje.trans hec))
    have first := lerp_mono hs hs' (inner_le_corner hab le_rfl hde)
      (inner_le_corner le_rfl le_rfl hde)
    have second := lerp_mono hs hs' (inner_le_corner hab hde le_rfl)
      (inner_le_corner le_rfl hde le_rfl)
    simpa only [lerp_self] using lerp_mono ht ht' first second
  · have corner_le_outer {i j : Nat} (hai : a ≤ i) (hje : j ≤ e) :
        signedIntervalCount μ i j ≤ (μ a e : ℝ) := by
      by_cases hij : i ≤ j
      · rw [signedIntervalCount, ite_eq_left hij]
        exact Nat.cast_le.mpr (counts hai hij hje hec)
      · rw [signedIntervalCount, ite_eq_right hij]
        exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    have first := lerp_mono hs hs' (corner_le_outer le_rfl hde)
      (corner_le_outer hab hde)
    have second := lerp_mono hs hs' (corner_le_outer le_rfl le_rfl)
      (corner_le_outer hab le_rfl)
    simpa only [lerp_self] using lerp_mono ht ht' first second

end D5.S3.Combinatorics.Graph.Comparability

#check D5.S3.Combinatorics.Graph.Comparability.realNaturalRounding
#check D5.S3.Combinatorics.Graph.Comparability.signedIntervalCount
#check D5.S3.Combinatorics.Graph.Comparability.bilinearIntervalCount
#check D5.S3.Combinatorics.Graph.Comparability.bilinearIntervalCount_bounds
#print axioms D5.S3.Combinatorics.Graph.Comparability.realNaturalRounding
#print axioms D5.S3.Combinatorics.Graph.Comparability.signedIntervalCount
#print axioms D5.S3.Combinatorics.Graph.Comparability.bilinearIntervalCount
#print axioms D5.S3.Combinatorics.Graph.Comparability.bilinearIntervalCount_bounds

open Set

namespace D5.S3.Combinatorics.Graph.Comparability

private def blend (w a b : ℝ) : ℝ := (1 - w) * a + w * b

private noncomputable def gridInterpolate (g : ℕ → ℝ) (x : ℝ) : ℝ :=
  blend (x - (Nat.floor x : ℝ)) (g (Nat.floor x)) (g (Nat.ceil x))

private theorem gridInterpolate_onCell (g : ℕ → ℝ) {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    gridInterpolate g x = blend (x - (i : ℝ)) (g i) (g (i + 1)) := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hx0 := hi0.trans hx.1
  rcases hx.2.eq_or_lt with hright | hright
  · have hcast : x = ((i + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hright
    have hfloor : Nat.floor x = i + 1 := hcast ▸ Nat.floor_natCast _
    have hw : x - (((i + 1 : ℕ) : ℝ)) = 0 := sub_eq_zero.mpr hcast
    have hw' : x - (i : ℝ) = 1 := by linarith only [hright]
    simp only [gridInterpolate, hfloor, hw, hw', blend, sub_zero, sub_self,
      one_mul, zero_mul, add_zero, zero_add]
  · have hf : Nat.floor x = i := (Nat.floor_eq_iff hx0).2 ⟨hx.1, hright⟩
    rcases hx.1.eq_or_lt with hleft | hleft
    · simp [gridInterpolate, ← hleft, blend]
    · have hc : Nat.ceil x = i + 1 :=
        le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hx.2))
          (Nat.succ_le_of_lt (Nat.lt_ceil.mpr hleft))
      simp only [gridInterpolate, hf, hc]

private theorem blend_le_blend {w a b A B : ℝ} (hw : 0 ≤ w) (hW : w ≤ 1)
    (ha : a ≤ A) (hb : b ≤ B) : blend w a b ≤ blend w A B :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hW))
    (mul_le_mul_of_nonneg_left hb hw)

private theorem blend_self (w a : ℝ) : blend w a a = a := by
  unfold blend
  ring

private theorem gridWeight_mem {x : ℝ} (hx : 0 ≤ x) :
    x - (Nat.floor x : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hx),
    sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one x).le⟩

private theorem gridInterpolate_le {g h : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hfloor : g (Nat.floor x) ≤ h (Nat.floor x))
    (hceil : g (Nat.ceil x) ≤ h (Nat.ceil x)) :
    gridInterpolate g x ≤ gridInterpolate h x :=
  blend_le_blend (gridWeight_mem hx).1 (gridWeight_mem hx).2 hfloor hceil

private theorem gridInterpolate_monotoneOn {g : ℕ → ℝ} {c : ℕ}
    (hg : MonotoneOn g (Iic c)) :
    MonotoneOn (gridInterpolate g) (Icc (0 : ℝ) (c : ℝ)) := by
  intro x hx y hy hxy
  have hfx := Nat.floor_le hx.1
  have hfy := Nat.floor_le hy.1
  have hcx : Nat.ceil x ≤ c := Nat.ceil_le.mpr hx.2
  have hcy : Nat.ceil y ≤ c := Nat.ceil_le.mpr hy.2
  have hfy' : Nat.floor y ≤ c := (Nat.floor_le_ceil y).trans hcy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases (Nat.floor_mono hxy.le).eq_or_lt with hsame | hdiff
  · let i := Nat.floor x
    have hi : i < c := by
      exact_mod_cast hfx.trans_lt (hxy.trans_le hy.2)
    have hi' : (i : ℝ) ≤ y := by
      simpa only [i, hsame] using hfy
    have hy' : y ≤ (i : ℝ) + 1 := by
      simpa only [i, hsame] using (Nat.lt_floor_add_one y).le
    rw [gridInterpolate_onCell g ⟨hfx, (Nat.lt_floor_add_one x).le⟩,
      gridInterpolate_onCell g ⟨hi', hy'⟩]
    have hg' := hg hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)
    unfold blend
    have hmul := mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hg')
    nlinarith only [hmul]
  · have hcross : Nat.ceil x ≤ Nat.floor y :=
      (Nat.ceil_le_floor_add_one x).trans (Nat.succ_le_of_lt hdiff)
    have hleft : gridInterpolate g x ≤ g (Nat.ceil x) := by
      simpa only [gridInterpolate, blend_self] using
        blend_le_blend (gridWeight_mem hx.1).1 (gridWeight_mem hx.1).2
          (hg ((Nat.floor_le_ceil x).trans hcx) hcx (Nat.floor_le_ceil x)) (le_refl (g (Nat.ceil x)))
    have hright : g (Nat.floor y) ≤ gridInterpolate g y := by
      simpa only [gridInterpolate, blend_self] using
        blend_le_blend (gridWeight_mem hy.1).1 (gridWeight_mem hy.1).2
          (le_refl (g (Nat.floor y))) (hg hfy' hcy (Nat.floor_le_ceil y))
    exact hleft.trans ((hg hcx hfy' hcross).trans hright)

private theorem gridInterpolate_continuousOn (g : ℕ → ℝ) (c : ℕ) :
    ContinuousOn (gridInterpolate g) (Icc (0 : ℝ) (c : ℝ)) := by
  let cell (i : Fin (c + 1)) : Set ℝ := Icc (i.val : ℝ) ((i.val : ℝ) + 1)
  apply ((locallyFinite_of_finite cell).continuousOn_iUnion (fun _ => isClosed_Icc) ?_).mono
  · intro x hx
    have hfx : Nat.floor x ≤ c := (Nat.floor_le_ceil x).trans (Nat.ceil_le.mpr hx.2)
    exact mem_iUnion.mpr ⟨⟨Nat.floor x, Nat.lt_succ_of_le hfx⟩,
      Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
  · intro i
    have hweight : Continuous (fun x : ℝ => x - (i.val : ℝ)) :=
      continuous_id.sub continuous_const
    exact (((continuous_const.sub hweight).mul continuous_const).add
      (hweight.mul continuous_const)).continuousOn.congr
      (fun _ hx => gridInterpolate_onCell g hx)

private theorem bilinear_eq_gridInterpolate (μ : ℕ → ℕ → ℕ) (x y : ℝ) :
    bilinearIntervalCount μ x y =
      gridInterpolate (fun j => gridInterpolate (fun i => signedIntervalCount μ i j) x) y :=
  rfl

/-- The port's floor/ceiling formula agrees with continuous polynomials on the
closed grid cells, including the integer boundary of each cell. -/
private theorem bilinearIntervalCount_continuousOnSquare (μ : ℕ → ℕ → ℕ) (c : ℕ) :
    D5.S3.Analysis.IntervalDivision.EqualHeight.ContinuousOnSquare (c : ℝ) (bilinearIntervalCount μ) := by
  let interval : Set ℝ := Icc (0 : ℝ) (c : ℝ)
  let cell (j : Fin (c + 1)) : Set (ℝ × ℝ) :=
    interval ×ˢ Icc (j.val : ℝ) ((j.val : ℝ) + 1)
  apply ((locallyFinite_of_finite cell).continuousOn_iUnion
    (fun _ => isClosed_Icc.prod isClosed_Icc) ?_).mono
  · intro ⟨x, y⟩ hxy
    have hfy : Nat.floor y ≤ c := (Nat.floor_le_ceil y).trans (Nat.ceil_le.mpr hxy.2.2)
    exact mem_iUnion.mpr ⟨⟨Nat.floor y, Nat.lt_succ_of_le hfy⟩, hxy.1,
      Nat.floor_le hxy.2.1, (Nat.lt_floor_add_one y).le⟩
  · intro j
    let row (k : ℕ) := gridInterpolate (fun i => signedIntervalCount μ i k)
    have hrow (k : ℕ) : ContinuousOn (fun z : ℝ × ℝ => row k z.1) (cell j) :=
      (gridInterpolate_continuousOn _ c).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hw : ContinuousOn (fun z : ℝ × ℝ => z.2 - (j.val : ℝ)) (cell j) :=
      (continuous_snd.sub continuous_const).continuousOn
    have hone : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) (cell j) := continuousOn_const
    apply (((hone.sub hw).mul (hrow j.val)).add (hw.mul (hrow (j.val + 1)))).congr
    intro z hz
    change bilinearIntervalCount μ z.1 z.2 =
      blend (z.2 - (j.val : ℝ)) (row j.val z.1) (row (j.val + 1) z.1)
    rw [bilinear_eq_gridInterpolate, gridInterpolate_onCell _ hz.2]

private theorem signedIntervalCount_antisymm {c : ℕ} {μ : ℕ → ℕ → ℕ}
    (diag : ∀ i ≤ c, μ i i = 0) {i j : ℕ} (hi : i ≤ c) (hj : j ≤ c) :
    signedIntervalCount μ i j = -signedIntervalCount μ j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [signedIntervalCount, hij.le, not_le.mpr hij]
  · simp [signedIntervalCount, diag i hi]
  · simp [signedIntervalCount, hji.le, not_le.mpr hji]

/-- The diagonal hypothesis makes the signed extension antisymmetric on the square. -/
private theorem bilinearIntervalCount_antisymm {c : ℕ} {μ : ℕ → ℕ → ℕ}
    (diag : ∀ i ≤ c, μ i i = 0) (x y : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ)) :
    bilinearIntervalCount μ x y = -bilinearIntervalCount μ y x := by
  let a := Nat.floor (x : ℝ)
  let b := Nat.ceil (x : ℝ)
  let d := Nat.floor (y : ℝ)
  let e := Nat.ceil (y : ℝ)
  let w := (x : ℝ) - (a : ℝ)
  let v := (y : ℝ) - (d : ℝ)
  let m := signedIntervalCount μ
  have hb : b ≤ c := Nat.ceil_le.mpr x.property.2
  have he : e ≤ c := Nat.ceil_le.mpr y.property.2
  have ha : a ≤ c := (Nat.floor_le_ceil _).trans hb
  have hd : d ≤ c := (Nat.floor_le_ceil _).trans he
  change blend v (blend w (m a d) (m b d)) (blend w (m a e) (m b e)) =
    -blend w (blend v (m d a) (m e a)) (blend v (m d b) (m e b))
  have hanti {i j : ℕ} (hi : i ≤ c) (hj : j ≤ c) : m i j = -m j i :=
    signedIntervalCount_antisymm diag hi hj
  rw [hanti ha hd, hanti hb hd, hanti ha he, hanti hb he]
  unfold blend
  ring

private theorem signedIntervalCount_monotoneOn {c : ℕ} {μ : ℕ → ℕ → ℕ}
    (counts : IntervalCounts c μ) {i : ℕ} (hi : i ≤ c) :
    MonotoneOn (signedIntervalCount μ i) (Iic c) := by
  intro j _ k hk hjk
  by_cases hij : i ≤ j
  · rw [signedIntervalCount, ite_eq_left hij,
      signedIntervalCount, ite_eq_left (hij.trans hjk)]
    exact Nat.cast_le.mpr (counts le_rfl hij hjk hk)
  · by_cases hik : i ≤ k
    · rw [signedIntervalCount, ite_eq_right hij, signedIntervalCount, ite_eq_left hik]
      exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · rw [signedIntervalCount, ite_eq_right hij, signedIntervalCount, ite_eq_right hik]
      exact neg_le_neg (Nat.cast_le.mpr (counts hjk (le_of_not_ge hik) le_rfl hi))

private theorem bilinearIntervalCount_monotoneOn_right {c : ℕ} {μ : ℕ → ℕ → ℕ}
    (counts : IntervalCounts c μ) (x : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ)) :
    MonotoneOn (bilinearIntervalCount μ x) (Icc (0 : ℝ) (c : ℝ)) := by
  have hb := Nat.ceil_le.mpr x.property.2
  have ha := (Nat.floor_le_ceil (x : ℝ)).trans hb
  have hrows : MonotoneOn (fun j => gridInterpolate (fun i => signedIntervalCount μ i j) x)
      (Iic c) := by
    intro j hj k hk hjk
    exact gridInterpolate_le x.property.1
      (signedIntervalCount_monotoneOn counts ha hj hk hjk)
      (signedIntervalCount_monotoneOn counts hb hj hk hjk)
  exact gridInterpolate_monotoneOn hrows

/-- The same bilinear function used by rounding is monotone under interval inclusion. -/
private theorem bilinearIntervalCount_intervalMono {c : ℕ} {μ : ℕ → ℕ → ℕ}
    (counts : IntervalCounts c μ) (diag : ∀ i ≤ c, μ i i = 0) :
    D5.S3.Analysis.IntervalDivision.EqualHeight.IntervalMono (c : ℝ) (bilinearIntervalCount μ) := by
  intro a b d e ha hab hbd hde he
  let A : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ) := ⟨a, ha, hab.trans (hbd.trans (hde.trans he))⟩
  let B : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ) := ⟨b, ha.trans hab, hbd.trans (hde.trans he)⟩
  let D : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ) := ⟨d, (ha.trans hab).trans hbd, hde.trans he⟩
  let E : D5.S3.Analysis.IntervalDivision.EqualHeight.Segment (c : ℝ) := ⟨e, ((ha.trans hab).trans hbd).trans hde, he⟩
  have hleft := neg_le_neg (bilinearIntervalCount_monotoneOn_right counts D A.property B.property hab)
  have hbd_ad : bilinearIntervalCount μ b d ≤ bilinearIntervalCount μ a d := by
    simpa only [← bilinearIntervalCount_antisymm diag B D,
      ← bilinearIntervalCount_antisymm diag A D] using hleft
  exact hbd_ad.trans (bilinearIntervalCount_monotoneOn_right counts A D.property E.property hde)

/-- Discharge the equal-height hypothesis in the ported rounding statement. -/
private theorem bilinearIntervalCount_existsEqualHeightDivision {c p : ℕ} {μ : ℕ → ℕ → ℕ}
    (positive : 0 < p) (counts : IntervalCounts c μ) (diag : ∀ i ≤ c, μ i i = 0) :
    ExistsEqualHeightDivision realNaturalRounding c p (bilinearIntervalCount μ) := by
  obtain ⟨x, start, finish, ordered, equal⟩ := D5.S3.Analysis.IntervalDivision.EqualHeight.exists_division_of_intervalFunction
    positive (Nat.cast_nonneg c) (bilinearIntervalCount_continuousOnSquare μ c)
    (bilinearIntervalCount_antisymm diag) (bilinearIntervalCount_intervalMono counts diag)
  exact ⟨fun i => (x i : ℝ), bilinearIntervalCount μ (x 0) (x 1),
    ⟨by simpa only [realNaturalRounding, Nat.cast_zero] using start, finish, ordered, equal⟩⟩

end D5.S3.Combinatorics.Graph.Comparability

namespace D5.S3.Combinatorics.Graph.Comparability.FixedFamily

/-- The long-branch recovery theorem for the canonical interval counts of a
maximal chain, with both analytic premises supplied by bilinear interpolation. -/
theorem recoverLongChain_of_bilinear {α : Type} {ranking : List α}
    {before : α → α → Bool} {chain : ℕ → α} {c p : ℕ}
    (positive : 0 < p) (long : (2 * p + 3) * p ≤ c)
    (distinct : ranking.Nodup)
    (ranked : ∀ i ≤ c, chain i ∈ ranking)
    (irrefl : ∀ u, before u u = false)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (maximal : MaximalChainIn ranking before chain c) :
    ∃ (h : ℕ) (path : List (Cut c)) (members : List α),
      recoverLongChain ranking before chain c p = some (h, path, members) ∧
      2 * p + 2 ≤ h ∧ h < ranking.length ∧
      AcceptedPath (intervalCount ranking before chain) h p path ∧
      members = assemble ranking before chain h path ∧ ∀ j ≤ c, chain j ∈ members := by
  have counts : IntervalCounts c (intervalCount ranking before chain) :=
    intervalCount_counts ranking (before := before) (chain := chain) (c := c)
      (fun hab hbc => trans hab hbc) (fun hij hj => chainOrder hij hj)
  have diag (i : ℕ) (hi : i ≤ c) : intervalCount ranking before chain i i = 0 :=
    (intervalCount_rounding_bounds ranked irrefl trans chainOrder maximal).2.1
      le_rfl (Nat.le_succ i) hi
  exact recoverLongChain_of_equalHeightDivision positive long distinct ranked irrefl trans
    chainOrder maximal (bilinearIntervalCount_bounds counts)
    (bilinearIntervalCount_existsEqualHeightDivision positive counts diag)

end D5.S3.Combinatorics.Graph.Comparability.FixedFamily
