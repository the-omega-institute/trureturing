/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/ResidualPrivateColors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Private colors on the uncut native edges and exact endpoint omissions. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.SelectedRowCuts

namespace OddDirectProductFactors

open SimpleGraph

variable {r n : ℕ} [NeZero r] [NeZero n] [Fact (1 < n)]

private theorem succ_val {N : ℕ} [NeZero N] (hN : 2 < N) (k : Fin N) :
    (k + 1).val = if k.val + 1 < N then k.val + 1 else 0 := by
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hk := k.isLt
  split <;> split <;> omega

private def Alternates {N : ℕ} [NeZero N] (cut : Fin N → Prop) (color : Fin N → Bool) : Prop :=
  ∀ k, (cut k → ¬ cut (k + 1) ∧ color (k + 1) = true) ∧
    (cut (k + 1) → ¬ cut k ∧ color k = false) ∧
    (¬ cut k → ¬ cut (k + 1) → color k ≠ color (k + 1))

private theorem alternates_one {N : ℕ} [NeZero N] (hN : 2 < N) (ho : N % 2 = 1) (a : Fin N) :
    ∃ color, Alternates (· = a) color := by
  refine ⟨fun k => decide (k.val % 2 = if a.val < k.val then (a.val + 1) % 2 else a.val % 2), ?_⟩
  intro k
  have hk := k.isLt
  have ha := a.isLt
  simp only [Fin.ext_iff, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, decide_eq_decide,
    succ_val hN]
  split <;> split <;> split <;> omega

private theorem alternates_three {N : ℕ} [NeZero N] (hN : 2 < N) {a b : ℕ}
    (ha : 2 < a) (hab : a + 2 < b) (hb : b + 2 < N)
    (hp : a % 2 = 1) (hq : b % 2 = 0) (hN' : N % 2 = 1) :
    ∃ color, Alternates (fun k : Fin N => k.val = a ∨ k.val = b ∨ k.val = 0) color := by
  refine ⟨fun k => decide (k.val % 2 = if a < k.val ∧ k.val < b then 0 else 1), ?_⟩
  intro k
  have hk := k.isLt
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, decide_eq_decide, succ_val hN]
  split <;> split <;> split <;> omega

private theorem native_adj {V : Type*} {N : ℕ} [NeZero N] {G : SimpleGraph V}
    (hN : 2 < N) (f : cycleGraph N ≃g G) (x y : Fin N) :
    G.Adj (f x) (f y) ↔ y = x + 1 ∨ x = y + 1 := by
  have h1 : (1 : Fin N).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [f.map_rel_iff, cycleGraph_adj', ← h1, Fin.val_inj, Fin.val_inj,
    sub_eq_iff_eq_add, sub_eq_iff_eq_add, or_comm, add_comm (1 : Fin N) x, add_comm (1 : Fin N) y]

private theorem native_edges {V : Type*} {N : ℕ} [NeZero N] {G : SimpleGraph V}
    (hN : 2 < N) (f : cycleGraph N ≃g G) (e : Sym2 V) :
    e ∈ G.edgeSet ↔ ∃ k, e = s(f k, f (k + 1)) := by
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨j, rfl⟩ := f.surjective x
    obtain ⟨k, rfl⟩ := f.surjective y
    change G.Adj (f j) (f k) ↔ _
    rw [native_adj hN f]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨j, rfl⟩
      · exact ⟨k, Sym2.eq_swap⟩
    · rintro ⟨l, hl⟩
      rcases Sym2.eq_iff.mp hl with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · exact Or.inl ((f.injective hk).trans (congrArg (· + 1) (f.injective hj).symm))
      · exact Or.inr ((f.injective hj).trans (congrArg (· + 1) (f.injective hk).symm))

private theorem cyclicEdge_injective {V : Type*} {N : ℕ} [NeZero N] {G : SimpleGraph V}
    (hN : 2 < N) (f : cycleGraph N ≃g G) :
    Function.Injective (fun k => s(f k, f (k + 1))) := by
  intro k a heq
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, h'⟩
  · exact f.injective h
  · have h₁ := congrArg Fin.val (f.injective h)
    have h₂ := congrArg Fin.val (f.injective h')
    have hk := k.isLt
    have ha := a.isLt
    rw [succ_val hN] at h₁ h₂
    split at h₁ <;> split at h₂ <;> omega

private theorem index_alternates (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) :
    let f := residualCycleIso ho (columnWitness hn ho) i d
    ∃ color, Alternates (fun k => s(f k, f (k + 1)) ∈ (cutMatching hn ho i).edgeSet) color := by
  dsimp only
  let m := 2 * r + 1
  let N := n * m
  let f := residualCycleIso ho (columnWitness hn ho) i d
  have hr := NeZero.pos r
  have hm : Odd m := ⟨r, rfl⟩
  have hN : 2 < N := by
    have h := Nat.le_mul_of_pos_right n (by dsimp [m]; omega : 0 < m)
    omega
  have hN' : N % 2 = 1 := Nat.odd_iff.mp (ho.mul hm)
  by_cases hd : d = halfOffset hn ho
  · subst d
    let a := (n - 2) * m
    let b := (n - 1) * m
    have hsmall : 2 < m := by dsimp [m]; omega
    have ha : 2 < a := by
      have h : m ≤ (n - 2) * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hab : b = a + m := by
      dsimp only [a, b]
      rw [show n - 1 = n - 2 + 1 by omega, Nat.add_mul, one_mul]
    have hb : N = b + m := by
      dsimp only [N, b]
      conv_lhs => rw [← (show n - 1 + 1 = n by omega), Nat.add_mul, one_mul]
    have hp : a % 2 = 1 := Nat.odd_iff.mp ((Nat.Odd.sub_even (by omega) ho (by decide : Even 2)).mul hm)
    have hq : b % 2 = 0 := by
      have he : Even (n - 1) := Nat.Odd.sub_odd ho odd_one
      exact Nat.even_iff.mp (he.mul_right m)
    obtain ⟨color, hc⟩ := alternates_three hN ha (by omega : a + 2 < b)
      (by omega : b + 2 < N) hp hq hN'
    refine ⟨color, ?_⟩
    intro k
    simpa only [half_cut_cycle_iff hn ho i] using hc k
  · obtain ⟨e, he, hu⟩ := ordinary_cut_existsUnique hn ho i d hd
    obtain ⟨a, rfl⟩ := (native_edges hN f e).mp he.2
    have hcut (k : Fin N) : s(f k, f (k + 1)) ∈ (cutMatching hn ho i).edgeSet ↔ k = a := by
      constructor
      · intro hk
        exact cyclicEdge_injective hN f (hu _ ⟨hk, (native_edges hN f _).mpr ⟨k, rfl⟩⟩)
      · rintro rfl
        exact he.1
    obtain ⟨color, hc⟩ := alternates_one hN hN' a
    refine ⟨color, ?_⟩
    change Alternates (fun k => s(f k, f (k + 1)) ∈ (cutMatching hn ho i).edgeSet) color
    intro k
    simpa only [hcut] using hc k

private theorem cut_orientation (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (k : Fin (n * (2 * r + 1))) :
    let f := residualCycleIso ho (columnWitness hn ho) i d
    s(f k, f (k + 1)) ∈ (cutMatching hn ho i).edgeSet →
      ∃ c, f k = (row i 0, c) ∧ f (k + 1) = (row i 1, cutTarget ho c) := by
  obtain ⟨⟨t, p⟩, rfl⟩ := finProdFinEquiv.surjective k
  dsimp only
  intro h
  have hs := residualCycleIso_step ho (columnWitness hn ho) i d t p
  dsimp only at hs
  have hcut := h
  rw [hs] at hcut
  have hp := ((cutMatching_lap_iff hn ho i d (ZMod.finEquiv n t) p).mp hcut).1
  subst p
  let f := residualCycleIso ho (columnWitness hn ho) i d
  let k := finProdFinEquiv (t, (0 : Position r))
  have hx : (f k).1 = row i 0 := by
    change (lapVertices (columnWitness hn ho) i d
      (ZMod.finEquiv n (finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)).1 = _
    simp only [k, Equiv.symm_apply_apply, lapVertices_apply]
  change (cutMatching hn ho i).Adj (f k) (f (k + 1)) at h
  rcases h with ⟨_, hy, hc⟩ | ⟨_, hy, _⟩
  · exact ⟨(f k).2, Prod.ext hx rfl, Prod.ext hy hc⟩
  · have he := congrArg Fin.val ((row i).injective (hx.symm.trans hy))
    have hr := NeZero.pos r
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by omega)] at he
    omega

/-- Removing the native cut matching from one residual factor leaves these edges. -/
noncomputable def uncutEdges (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) : Set (Sym2 (Vertex r n)) :=
  (factorGraph ho (columnWitness hn ho) (some (i, d))).edgeSet \ (cutMatching hn ho i).edgeSet

/-- The endpoint of a native cut in this factor at which the indicated private color is omitted.
True uses the source row and false uses the target row. -/
def privateOmitted (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (x : Vertex r n) (b : Bool) : Prop :=
  ∃ c, cutEdge ho i c ∈ (factorGraph ho (columnWitness hn ho) (some (i, d))).edgeSet ∧
    x = if b then (row i 0, c) else (row i 1, cutTarget ho c)

private theorem local_missing {p q : Prop} {a b color : Bool}
    (hafter : p → ¬ q ∧ b = true) (hbefore : q → ¬ p ∧ a = false)
    (hdiff : ¬ p → ¬ q → a ≠ b) :
    (¬ (¬ p ∧ a = color ∨ ¬ q ∧ b = color)) ↔ if color then q else p := by
  cases a <;> cases b <;> cases color <;> simp_all <;> tauto

/-- On the uncut edges of each residual factor there are two private colors.
At each vertex a private color occurs at most once, and it is absent exactly
at the corresponding endpoint of a native cut of this factor. -/
theorem residual_private_colors (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) :
    ∃ color : Sym2 (Vertex r n) → Bool,
      (∀ x y z b, s(x,y) ∈ uncutEdges hn ho i d → s(x,z) ∈ uncutEdges hn ho i d →
        color s(x,y) = b → color s(x,z) = b → y = z) ∧
      ∀ x b, (¬ ∃ y, s(x,y) ∈ uncutEdges hn ho i d ∧ color s(x,y) = b) ↔
        privateOmitted hn ho i d x b := by
  classical
  let N := n * (2 * r + 1)
  let f := residualCycleIso ho (columnWitness hn ho) i d
  let E : Fin N → Sym2 (Vertex r n) := fun k => s(f k, f (k + 1))
  let cut : Fin N → Prop := fun k => E k ∈ (cutMatching hn ho i).edgeSet
  obtain ⟨colors, hc⟩ : ∃ colors, Alternates cut colors := index_alternates hn ho i d
  have hN : 2 < N := by
    have h := Nat.le_mul_of_pos_right n (by omega : 0 < 2 * r + 1)
    omega
  let color (e : Sym2 (Vertex r n)) : Bool :=
    if h : ∃ k, e = E k then colors h.choose else false
  have hcolor (k) : color (E k) = colors k := by
    unfold color
    have he : ∃ j, E k = E j := ⟨k, rfl⟩
    rw [dite_eq_left he]
    have hs : E k = E he.choose := he.choose_spec
    exact congrArg colors ((cyclicEdge_injective hN f hs).symm)
  have hrep (x : Vertex r n) : ∃ k : Fin N, f (k + 1) = x := by
    obtain ⟨j, rfl⟩ := f.surjective x
    exact ⟨j - 1, congrArg f (sub_add_cancel j 1)⟩
  have hinc (k : Fin N) (y : Vertex r n) (b : Bool) :
      s(f (k + 1), y) ∈ uncutEdges hn ho i d ∧ color s(f (k + 1), y) = b ↔
        (y = f k ∧ ¬ cut k ∧ colors k = b) ∨
        (y = f (k + 1 + 1) ∧ ¬ cut (k + 1) ∧ colors (k + 1) = b) := by
    have next : s(f (k + 1), f (k + 1 + 1)) ∈ uncutEdges hn ho i d ∧
        color s(f (k + 1), f (k + 1 + 1)) = b ↔ ¬ cut (k + 1) ∧ colors (k + 1) = b := by
      change E (k + 1) ∈ uncutEdges hn ho i d ∧ color (E (k + 1)) = b ↔ _
      rw [hcolor]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
        ⟨⟨(native_edges hN f _).mpr ⟨k + 1, rfl⟩, h.1⟩, h.2⟩⟩
    have prev : s(f (k + 1), f k) ∈ uncutEdges hn ho i d ∧
        color s(f (k + 1), f k) = b ↔ ¬ cut k ∧ colors k = b := by
      rw [Sym2.eq_swap (a := f (k + 1)) (b := f k)]
      change E k ∈ uncutEdges hn ho i d ∧ color (E k) = b ↔ _
      rw [hcolor]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h =>
        ⟨⟨(native_edges hN f _).mpr ⟨k, rfl⟩, h.1⟩, h.2⟩⟩
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := f.surjective y
      have ha : (factorGraph ho (columnWitness hn ho) (some (i, d))).Adj
          (f (k + 1)) (f j) := h.1.1
      rcases (native_adj hN f _ _).mp ha with rfl | hj
      · exact Or.inr ⟨rfl, next.mp h⟩
      · have he : j = k := (add_right_cancel hj).symm
        subst j
        exact Or.inl ⟨rfl, prev.mp h⟩
    · rintro (⟨rfl, hp⟩ | ⟨rfl, hp⟩)
      · exact prev.mpr hp
      · exact next.mpr hp
  have hendpoint (x : Vertex r n) (b : Bool) :
      privateOmitted hn ho i d x b ↔ ∃ j, cut j ∧ x = if b then f j else f (j + 1) := by
    constructor
    · rintro ⟨c, he, hx⟩
      obtain ⟨j, hj⟩ := (native_edges hN f _).mp he
      have hcut : cut j := by
        change s(f j, f (j + 1)) ∈ (cutMatching hn ho i).edgeSet
        rw [← hj]
        exact (cutMatching_mem_iff hn ho i _).mpr ⟨c, rfl⟩
      obtain ⟨c', h₀, h₁⟩ := cut_orientation hn ho i d j hcut
      change cutEdge ho i c = s(f j, f (j + 1)) at hj
      rw [h₀, h₁] at hj
      have hcc := cutEdge_injective ho i hj
      subst c'
      refine ⟨j, hcut, ?_⟩
      change f j = (row i 0, c) at h₀
      change f (j + 1) = (row i 1, cutTarget ho c) at h₁
      rwa [h₀, h₁]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨c, h₀, h₁⟩ := cut_orientation hn ho i d j hj
      have he := (native_edges hN f _).mpr ⟨j, rfl⟩
      rw [h₀, h₁] at he
      exact ⟨c, he, by rw [h₀, h₁]⟩
  refine ⟨color, ?_, ?_⟩
  · intro x y z b hy hz hby hbz
    obtain ⟨k, rfl⟩ := hrep x
    rcases (hinc k y b).mp ⟨hy, hby⟩ with ⟨rfl, hc₁, hb₁⟩ | ⟨rfl, hc₁, hb₁⟩ <;>
      rcases (hinc k z b).mp ⟨hz, hbz⟩ with ⟨rfl, hc₂, hb₂⟩ | ⟨rfl, hc₂, hb₂⟩
    · rfl
    · exact ((hc k).2.2 hc₁ hc₂ (hb₁.trans hb₂.symm)).elim
    · exact ((hc k).2.2 hc₂ hc₁ (hb₂.trans hb₁.symm)).elim
    · rfl
  · intro x b
    obtain ⟨k, rfl⟩ := hrep x
    simp only [hinc, hendpoint, exists_or, exists_eq_left]
    rw [local_missing (hc k).1 (hc k).2.1 (hc k).2.2]
    cases b
    · simp only [Bool.false_eq_true, ite_false, f.injective.eq_iff, add_right_cancel_iff,
        exists_eq_right']
    · simp only [if_true, f.injective.eq_iff, exists_eq_right']

end OddDirectProductFactors
