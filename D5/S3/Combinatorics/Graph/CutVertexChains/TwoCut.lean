/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/TwoCut
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Minimum and equality classification for two cut vertices. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.OneCut

/-! # Minimum and equality classification for two cut vertices -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open Finset SimpleGraph
open UnicyclicMinimization
open scoped Sym2

universe u

namespace Implementation

private theorem two_cut_chain_score {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (connectedSetCount (chain p 1 q) : ℚ) =
      3 + 3 * (triangular p + triangular q) + triangular p * triangular q -
        penalty p - penalty q := by
  have h := (chain_parameters hp hq 1).2.2.2
  norm_num at h
  exact h

private theorem two_cut_chain_step {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hm : 5 ≤ p + q) :
    connectedSetCount (chain (p - 1) 1 (q + 1)) < connectedSetCount (chain p 1 q) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [two_cut_chain_score (by omega) (by omega), two_cut_chain_score (by omega) (by omega)]
  apply sub_pos.mp
  have hdiff :
      (3 + 3 * (triangular (p : ℚ) + triangular (q : ℚ)) +
        triangular (p : ℚ) * triangular (q : ℚ) - penalty p - penalty q) -
      (3 + 3 * (triangular ((p - 1 : ℕ) : ℚ) + triangular ((q + 1 : ℕ) : ℚ)) +
        triangular ((p - 1 : ℕ) : ℚ) * triangular ((q + 1 : ℕ) : ℚ) -
        penalty (p - 1) - penalty (q + 1)) =
      ((q : ℚ) - p + 1) * ((p : ℚ) * (q + 1) / 2 - 3) -
        penalty p + penalty (p - 1) := by
    simp only [penalty, ite_eq_right (show q ≠ 2 by omega),
      ite_eq_right (show q + 1 ≠ 2 by omega), sub_zero,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_add, triangular]
    ring
  rw [hdiff]
  have hprod : (2 : ℚ) ≤ ((q : ℚ) - p + 1) * ((p : ℚ) * (q + 1) / 2 - 3) := by
    by_cases hp2 : p = 2
    · subst p
      norm_num
      have h := mul_le_mul (show (2 : ℚ) ≤ (q : ℚ) - 2 + 1 by linarith)
        (show (1 : ℚ) ≤ 2 * ((q : ℚ) + 1) / 2 - 3 by linarith) (by norm_num) (by linarith)
      linarith only [h]
    · have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have h := mul_le_mul hp3 (show (4 : ℚ) ≤ (q : ℚ) + 1 by linarith)
        (by norm_num) (by linarith)
      have h' := mul_le_mul (show (1 : ℚ) ≤ (q : ℚ) - p + 1 by linarith)
        (show (3 : ℚ) ≤ (p : ℚ) * (q + 1) / 2 - 3 by linarith) (by norm_num) (by linarith)
      linarith only [h']
  linarith only [hprod, (penalty_bounds p).2, (penalty_bounds (p - 1)).1]

private theorem two_cut_chain_tadpole {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hm : 5 ≤ p + q) :
    connectedSetCount (chain 1 1 (p + q - 1)) ≤ connectedSetCount (chain p 1 q) ∧
      (1 < p → connectedSetCount (chain 1 1 (p + q - 1)) < connectedSetCount (chain p 1 q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases h : p = 0
    · subst p
      rw [show 0 + 1 + q - 1 = q by omega]
      simp
    · have hle := (ih (q := q + 1) (by omega) (by omega) (by omega)).1
      have he : p + (q + 1) - 1 = p + 1 + q - 1 := by omega
      rw [he] at hle
      have hs := two_cut_chain_step (p := p + 1) (q := q) (by omega) hpq hm
      rw [Nat.add_sub_cancel] at hs
      exact ⟨(hle.trans_lt hs).le, fun _ => hle.trans_lt hs⟩

/-- The unique ordered chain minimum for two cuts, including orders four through six. -/
private theorem two_cut_ordered_chain_minimum {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let n := p + q + 1
    let a := oneCutLeft n
    let b := oneCutRight n
    connectedSetCount (chain a 1 b) ≤ connectedSetCount (chain p 1 q) ∧
      (connectedSetCount (chain p 1 q) = connectedSetCount (chain a 1 b) ↔ p = a ∧ q = b) := by
  dsimp only
  by_cases hm : 5 ≤ p + q
  · have ha : oneCutLeft (p + q + 1) = 1 := by
      simp [oneCutLeft, show p + q + 1 ≠ 5 by omega]
    have hb : oneCutRight (p + q + 1) = p + q - 1 := by simp [oneCutRight, ha]
    rw [ha, hb]
    have h := two_cut_chain_tadpole hp hpq hm
    refine ⟨h.1, ⟨fun he => ?_, fun ⟨he, he'⟩ => ?_⟩⟩
    · have hpa : p = 1 := by
        by_contra hn
        exact (h.2 (by omega)).ne' he
      exact ⟨hpa, by omega⟩
    · have hmass : p + q - 1 = q := by omega
      rw [hmass, he]
  · have hs : (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨
        (p = 2 ∧ q = 2) := by omega
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show oneCutLeft (1 + 1 + 1) = 1 by decide,
        show oneCutRight (1 + 1 + 1) = 1 by decide]
      simp
    · rw [show oneCutLeft (1 + 2 + 1) = 1 by decide,
        show oneCutRight (1 + 2 + 1) = 2 by decide]
      simp
    · rw [show oneCutLeft (1 + 3 + 1) = 2 by decide,
        show oneCutRight (1 + 3 + 1) = 2 by decide]
      have h₁ := two_cut_chain_score (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
      have h₂ := two_cut_chain_score (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      have h : connectedSetCount (chain 2 1 2) < connectedSetCount (chain 1 1 3) := by
        apply (Nat.cast_lt (α := ℚ)).mp
        rw [h₁, h₂]
        norm_num [triangular, penalty]
      exact ⟨h.le, iff_of_false h.ne' (by decide)⟩
    · rw [show oneCutLeft (2 + 2 + 1) = 2 by decide,
        show oneCutRight (2 + 2 + 1) = 2 by decide]
      simp

/-- The two-mark expansion with the root-avoiding and rooted counts of each flower. -/
private def twoFlowerScore (A A₁ A₂ A₁₂ s₁ h₁ s₂ h₂ : ℚ) : ℚ :=
  s₁ + s₂ + A + (h₁ - 1) * A₁ + (h₂ - 1) * A₂ + (h₁ - 1) * (h₂ - 1) * A₁₂

/-- At two marked cuts the flowers can be normalized in succession. The
two conditional equality tests use their actual coefficients. -/
private theorem two_cut_normalize_flowers {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {u v : V} (hu : InTwoBags D.bag u) (hv : InTwoBags D.bag v)
    (hLu : ∃ i, D.IsLeafAt u i) (hLv : ∃ i, D.IsLeafAt v i)
    {A A₁ A₂ A₁₂ : ℚ} (hA₁ : 2 ≤ A₁) (hA₂ : 2 ≤ A₂) (hA₁₂ : 1 ≤ A₁₂)
    (hHv : 2 ≤ rootedCount (G.induce (D.flower v)) ⟨v, Set.mem_insert _ _⟩) :
    let p := flowerMass D u
    let q := flowerMass D v
    let U := (⟨u, Set.mem_insert _ _⟩ : D.flower u)
    let V' := (⟨v, Set.mem_insert _ _⟩ : D.flower v)
    let s₁ : ℚ := connectedSetsCard (G.induce (D.flower u)) (fun S => U ∉ S)
    let h₁ : ℚ := rootedCount (G.induce (D.flower u)) U
    let s₂ : ℚ := connectedSetsCard (G.induce (D.flower v)) (fun S => V' ∉ S)
    let h₂ : ℚ := rootedCount (G.induce (D.flower v)) V'
    let R₁ := A₁ + (h₂ - 1) * A₁₂
    let R₂ := A₂ + (armRooted 0 p - 1) * A₁₂
    let target := twoFlowerScore A A₁ A₂ A₁₂
      (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q)
    let original := twoFlowerScore A A₁ A₂ A₁₂ s₁ h₁ s₂ h₂
    target ≤ original ∧ (original = target ↔
      flowerScore D u R₁ = armAvoiding 0 p + R₁ * armRooted 0 p ∧
      flowerScore D v R₂ = armAvoiding 0 q + R₂ * armRooted 0 q) := by
  classical
  dsimp only
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt u i}
  let := Fintype.ofFinite {i // D.IsLeafAt v i}
  let p := flowerMass D u
  let q := flowerMass D v
  let U : D.flower u := ⟨u, Set.mem_insert _ _⟩
  let V' : D.flower v := ⟨v, Set.mem_insert _ _⟩
  let h₂ : ℚ := rootedCount (G.induce (D.flower v)) V'
  let R₁ := A₁ + (h₂ - 1) * A₁₂
  let R₂ := A₂ + (armRooted 0 p - 1) * A₁₂
  have hp : (1 : ℚ) ≤ p := by
    obtain ⟨i, hi⟩ := hLu
    exact_mod_cast flowerMass_pos_of_leaf D hi
  have hv' : (2 : ℚ) ≤ h₂ := by
    change (2 : ℚ) ≤ (rootedCount (G.induce (D.flower v)) V' : ℚ)
    exact_mod_cast hHv
  have hR₁ : 3 ≤ R₁ := by
    have h := mul_le_mul (show (1 : ℚ) ≤ h₂ - 1 by linarith) hA₁₂
      (by norm_num) (by linarith)
    dsimp [R₁]
    linarith only [h, hA₁]
  have hR₂ : 3 ≤ R₂ := by
    have hT : 1 ≤ triangular (p : ℚ) := hp.trans (mass_le_triangular p)
    have h := mul_le_mul hT hA₁₂ (by norm_num) (by linarith)
    simp only [R₂, armRooted, Nat.cast_zero, zero_add, add_sub_cancel_left]
    linarith only [h, hA₂]
  have hL := (induced_flower_score D hu hLu hR₁).1
  have hR := (induced_flower_score D hv hLv hR₂).1
  change armAvoiding 0 p + R₁ * armRooted 0 p ≤ flowerScore D u R₁ at hL
  change armAvoiding 0 q + R₂ * armRooted 0 q ≤ flowerScore D v R₂ at hR
  have hdiff :
      twoFlowerScore A A₁ A₂ A₁₂
          (connectedSetsCard (G.induce (D.flower u)) (fun S => U ∉ S))
          (rootedCount (G.induce (D.flower u)) U)
          (connectedSetsCard (G.induce (D.flower v)) (fun S => V' ∉ S)) h₂ -
        twoFlowerScore A A₁ A₂ A₁₂
          (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) =
        (flowerScore D u R₁ - (armAvoiding 0 p + R₁ * armRooted 0 p)) +
        (flowerScore D v R₂ - (armAvoiding 0 q + R₂ * armRooted 0 q)) := by
    simp only [twoFlowerScore, flowerScore, U, V', R₁, R₂, h₂]
    ring
  refine ⟨sub_nonneg.mp ?_, ?_⟩
  · rw [hdiff]
    exact add_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)
  · change _ = _ ↔
      flowerScore D u R₁ = armAvoiding 0 p + R₁ * armRooted 0 p ∧
      flowerScore D v R₂ = armAvoiding 0 q + R₂ * armRooted 0 q
    rw [← sub_eq_zero, hdiff]
    constructor
    · intro he
      have h₁ := (le_add_of_nonneg_right (a := flowerScore D u R₁ -
        (armAvoiding 0 p + R₁ * armRooted 0 p)) (sub_nonneg.mpr hR)).trans_eq he
      have h₂ := (le_add_of_nonneg_left (a := flowerScore D v R₂ -
        (armAvoiding 0 q + R₂ * armRooted 0 q)) (sub_nonneg.mpr hL)).trans_eq he
      exact ⟨le_antisymm (sub_nonpos.mp h₁) hL, le_antisymm (sub_nonpos.mp h₂) hR⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂, sub_self, sub_self, add_zero]

private theorem two_cut_bridge_gadget_score {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    twoFlowerScore 3 2 2 1 (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) =
      (connectedSetCount (chain p 1 q) : ℚ) := by
  rw [two_cut_chain_score hp hq]
  simp only [twoFlowerScore, armAvoiding, armRooted, Nat.cast_zero, zero_add]
  unfold triangular
  ring

/-- Moving the noncut vertices of a larger central block into the smaller
end gadget strictly improves the normalized two-flower lower bound. -/
private theorem two_cut_large_block_comparison {p q t : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (ht : 1 ≤ t) {A A₁ A₂ A₁₂ : ℚ}
    (hA : 1 + 2 * triangular ((t : ℚ) + 1) ≤ A)
    (hA₁ : 1 + triangular ((t : ℚ) + 1) ≤ A₁)
    (hA₂ : 1 + triangular ((t : ℚ) + 1) ≤ A₂)
    (hA₁₂ : (twoMarkBound (1 + t) : ℚ) ≤ A₁₂) :
    (connectedSetCount (chain (p + t) 1 q) : ℚ) <
      twoFlowerScore A A₁ A₂ A₁₂
        (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) := by
  let R := armRooted 0 q
  let Q : ℚ := twoMarkBound (1 + t)
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hp.trans hpq
  have hTq := mass_le_triangular q
  have hR : 2 ≤ R := by
    simp only [R, armRooted, Nat.cast_zero, zero_add]
    linarith only [hq', hTq]
  have hTpq : triangular (p : ℚ) ≤ triangular (q : ℚ) := by
    have h : (p : ℚ) ≤ q := by exact_mod_cast hpq
    unfold triangular
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (q : ℚ) + p + 1 by linarith)]
  have hQ : ([(0, p)] : List Arm).length + (t : ℚ) ≤ Q := by
    have h := (Nat.cast_le (α := ℚ)).mpr (le_twoMarkBound (1 + t))
    push_cast at h ⊢
    exact h
  have hh := block_comparison (t := t) (R := R) (Q := Q) [(0, p)]
    (by simp) (by simp; omega) hQ hR (by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      refine ⟨hp, ?_⟩
      simp only [R, armRooted, Nat.cast_zero, zero_add, add_sub_cancel_left]
      exact hTpq)
  have hscore :
      blockReplacement 1 t R [(0, p)] + armAvoiding 0 q =
        (connectedSetCount (chain (p + t) 1 q) : ℚ) := by
    rw [two_cut_chain_score (by omega) (hp.trans hpq)]
    simp only [blockReplacement, totalMass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_comm t p, R]
    norm_num [total, armLength, armMass, armRooted, armAvoiding, triangular]
    ring
  have hbound :
      blockLower 1 t R Q [(0, p)] + armAvoiding 0 q ≤
        twoFlowerScore A A₁ A₂ A₁₂
          (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q) := by
    let x := triangular (p : ℚ)
    let y := triangular (q : ℚ)
    have hx : 0 ≤ x := by linarith only [hp', mass_le_triangular p]
    have hy : 0 ≤ y := by linarith only [hq', hTq]
    have h₁ := mul_le_mul_of_nonneg_left hA₁ hx
    have h₂ := mul_le_mul_of_nonneg_left hA₂ hy
    have h₁₂ := mul_le_mul_of_nonneg_left hA₁₂ (mul_nonneg hx hy)
    norm_num [blockLower, total, pairs, higher, subsets, R, armRooted, twoFlowerScore,
      armExcess, armTriangle, armMass, armLength, Q] at ⊢
    dsimp [x, y] at h₁ h₂ h₁₂
    nlinarith only [hA, h₁, h₂, h₁₂]
  rw [← hscore]
  exact (add_lt_add_of_lt_of_le hh le_rfl).trans_le hbound

/-- The exact score of successive one-point attachments at the two marks. -/
private theorem two_cut_gluing_count
    {B F K X Y : Type*} [Finite B] [Finite F] [Finite K] [Finite X] [Finite Y]
    (H : SimpleGraph B) (L : SimpleGraph F) (R : SimpleGraph K)
    (p : OnePoint B F X) (q : OnePoint X K Y) (v : B) (hv : q.a = p.left v) :
    (connectedSetCount (q.graph (p.graph H L) R) : ℚ) =
      twoFlowerScore (connectedSetCount H) (rootedCount H p.a) (rootedCount H v)
        (connectedSetsCard H (fun S => v ∈ S ∧ p.a ∈ S))
        (connectedSetsCard L (fun S => p.b ∉ S)) (rootedCount L p.b)
        (connectedSetsCard R (fun S => q.b ∉ S)) (rootedCount R q.b) := by
  have hsplit := connectedSetsCard_partition H (fun S => v ∈ S) (fun S => p.a ∈ S)
  change rootedCount H v = _ at hsplit
  have hroot := p.rootedCount_left H L v
  have hfirst := p.connectedSetCount_attach H L
  have hsecond := q.connectedSetCount_attach (p.graph H L) R
  rw [hv, hroot, hfirst] at hsecond
  have hl : 1 ≤ rootedCount L p.b := rootedCount_pos L p.b
  have hr : 1 ≤ rootedCount R q.b := rootedCount_pos R q.b
  have he := congrArg (fun n : ℕ => (n : ℚ)) hsecond
  have hs := congrArg (fun n : ℕ => (n : ℚ)) hsplit
  push_cast [Nat.cast_sub hl, Nat.cast_sub hr] at he
  push_cast at hs
  rw [he, twoFlowerScore, hs]
  ring

/-- With a pendant edge opposite a three-vertex flower mass, the tied
flower value gives 30. The balanced chain of the same order has score 28. -/
private theorem two_cut_order_six_flower_tie {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {r : V} (hr : InTwoBags D.bag r)
    (hleaf : ∃ i, D.IsLeafAt r i) (hm : flowerMass D r = 3) :
    (28 : ℚ) = connectedSetCount (chain 2 1 2) ∧
      (30 : ℚ) = connectedSetCount (chain 1 1 3) ∧ 30 ≤ 3 + flowerScore D r 3 ∧
      (3 + flowerScore D r 3 = 30 ↔ flowerScore D r 3 = 27) := by
  classical
  let : Finite D.Index := D.finiteIndex
  let := Fintype.ofFinite {i // D.IsLeafAt r i}
  have h := (induced_flower_score D hr hleaf (by norm_num : (3 : ℚ) ≤ 3)).1
  change armAvoiding 0 (flowerMass D r) + 3 * armRooted 0 (flowerMass D r) ≤
    flowerScore D r 3 at h
  rw [hm] at h
  norm_num [armAvoiding, armRooted, penalty, triangular] at h
  have hbalanced := two_cut_chain_score (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
  have hcycle := two_cut_chain_score (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)
  norm_num [triangular, penalty] at hbalanced hcycle
  exact ⟨hbalanced.symm, hcycle.symm, by linarith only [h],
    ⟨fun he => by linarith only [he], fun he => by linarith only [he]⟩⟩

/-- The incidence core of a graph with two cuts has just one inner block.
Each cut has a leaf block, and the flowers can be ordered by mass. -/
private theorem two_cut_core {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hc : cutCount G = 2) :
    ∃ (a b : actualCuts D) (i : D.Index), a.val ≠ b.val ∧
      (∀ v : actualCuts D, v = a ∨ v = b) ∧
      a.val ∈ D.bag i ∧ b.val ∈ D.bag i ∧
      (∀ j, D.IsInnerBlock j ↔ j = i) ∧
      (∃ j, D.IsLeafAt a.val j) ∧ (∃ j, D.IsLeafAt b.val j) ∧
      flowerMass D a.val ≤ flowerMass D b.val := by
  let e : actualCuts D ≃ {v : V // Score.IsCut G v} :=
    Equiv.subtypeEquivRight fun v => (D.cut_iff v).symm
  have hcard : Nat.card (actualCuts D) = 2 := (Nat.card_congr e).trans hc
  obtain ⟨a, b, hab, hall⟩ := Nat.card_eq_two_iff.mp hcard
  have cuts (v : actualCuts D) : v = a ∨ v = b := by
    have hv : v ∈ ({a, b} : Set (actualCuts D)) := hall.symm ▸ Set.mem_univ v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
  have both (j : D.Index) (hj : D.IsInnerBlock j) : a.val ∈ D.bag j ∧ b.val ∈ D.bag j := by
    obtain ⟨v, w, hvw, hv, hw, hvc, hwc⟩ := hj
    rcases cuts ⟨v, hvc⟩ with h | h <;> rcases cuts ⟨w, hwc⟩ with h' | h'
    · exact (hvw ((congrArg Subtype.val h).trans (congrArg Subtype.val h').symm)).elim
    · exact ⟨congrArg Subtype.val h ▸ hv, congrArg Subtype.val h' ▸ hw⟩
    · exact ⟨congrArg Subtype.val h' ▸ hw, congrArg Subtype.val h ▸ hv⟩
    · exact (hvw ((congrArg Subtype.val h).trans (congrArg Subtype.val h').symm)).elim
  obtain ⟨i, _, hi⟩ := (core_flowers D a.property hc.ge).1 a.val a.property
  obtain ⟨ha, hb⟩ := both i hi
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have unique (j : D.Index) : D.IsInnerBlock j ↔ j = i :=
    ⟨fun hj => D.eq_index_of_mem_pair hne (both j hj).1 (both j hj).2 ha hb,
      fun h => h.symm ▸ hi⟩
  have leaf (v : actualCuts D) : ∃ j, D.IsLeafAt v.val j := by
    obtain ⟨j, k, hjk, hvj, hvk⟩ := v.property
    by_cases hj : D.IsInnerBlock j
    · exact ⟨k, hvk, fun hk => hjk (((unique j).mp hj).trans ((unique k).mp hk).symm)⟩
    · exact ⟨j, hvj, hj⟩
  by_cases hle : flowerMass D a.val ≤ flowerMass D b.val
  · exact ⟨a, b, i, hne, cuts, ha, hb, unique, leaf a, leaf b, hle⟩
  · exact ⟨b, a, i, hne.symm, fun v => (cuts v).symm, hb, ha, unique, leaf b, leaf a,
      Nat.le_of_lt (Nat.lt_of_not_ge hle)⟩

/-- The unique inner block and the two endpoint flowers give the exact
order and connected-set count by two one-point gluings. -/
private theorem two_cut_decomposition {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) {a b : actualCuts D} {i : D.Index}
    (hab : a.val ≠ b.val) (hcuts : ∀ v : actualCuts D, v = a ∨ v = b)
    (ha : a.val ∈ D.bag i) (hb : b.val ∈ D.bag i)
    (hinner : ∀ j, D.IsInnerBlock j ↔ j = i)
    (hla : ∃ j, D.IsLeafAt a.val j) (hlb : ∃ j, D.IsLeafAt b.val j) :
    let B := D.bag i
    let L := D.flower a.val
    let R := D.flower b.val
    let x : B := ⟨a.val, ha⟩
    let y : B := ⟨b.val, hb⟩
    let l : L := ⟨a.val, Set.mem_insert _ _⟩
    let r : R := ⟨b.val, Set.mem_insert _ _⟩
    (G.induce L).Connected ∧ (G.induce R).Connected ∧
      Nat.card V = Nat.card B + flowerMass D a.val + flowerMass D b.val ∧
      (connectedSetCount G : ℚ) =
        twoFlowerScore (connectedSetCount (G.induce B)) (rootedCount (G.induce B) x)
          (rootedCount (G.induce B) y)
          (connectedSetsCard (G.induce B) (fun S => y ∈ S ∧ x ∈ S))
          (connectedSetsCard (G.induce L) (fun S => l ∉ S)) (rootedCount (G.induce L) l)
          (connectedSetsCard (G.induce R) (fun S => r ∉ S)) (rootedCount (G.induce R) r) := by
  let B := D.bag i
  let L := D.flower a.val
  let R := D.flower b.val
  let X := D.flowerOutside b.val
  have hi := (hinner i).mpr rfl
  let leftSep := D.flowerSeparation hG a.property ⟨i, ha, hi⟩ hla
  let rightSep := D.flowerSeparation hG b.property ⟨i, hb, hi⟩ hlb
  have blockSeam (c : actualCuts D) {v : V} (hvB : v ∈ B) (hvF : v ∈ D.flower c.val) :
      v = c.val := by
    by_contra hne
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvF).resolve_left hne
    exact flower_mem_not_cut D c.property hvF hne
      ⟨i, j, fun e => hj.2 (e ▸ hi), hvB, hvj⟩
  have hdis : Disjoint L R := by
    rw [Set.disjoint_left]
    intro v hvL hvR
    have hna : v ≠ a.val := fun e =>
      flower_mem_not_cut D b.property hvR (e.trans_ne hab) (e.symm ▸ a.property)
    have hnb : v ≠ b.val := fun e =>
      flower_mem_not_cut D a.property hvL (e.trans_ne hab.symm) (e.symm ▸ b.property)
    obtain ⟨j, hj, hvj⟩ := (Set.mem_insert_iff.mp hvL).resolve_left hna
    obtain ⟨k, hk, hvk⟩ := (Set.mem_insert_iff.mp hvR).resolve_left hnb
    have he : j = k := by
      by_contra h
      exact flower_mem_not_cut D a.property hvL hna ⟨j, k, h, hvj, hvk⟩
    exact hj.2 ⟨a.val, b.val, hab, hj.1, he ▸ hk.1, a.property, b.property⟩
  have Bsub : B ⊆ X := by
    intro v hv
    by_cases h : v ∈ R
    · exact Set.mem_insert_iff.mpr (Or.inl (blockSeam b hv h))
    · exact Set.mem_insert_of_mem _ h
  have Lsub : L ⊆ X := fun _ hv => Set.mem_insert_of_mem _ (Set.disjoint_left.mp hdis hv)
  have edge_cover {v w : V} (h : G.Adj v w) :
      (v ∈ B ∧ w ∈ B) ∨ (v ∈ L ∧ w ∈ L) ∨ (v ∈ R ∧ w ∈ R) := by
    obtain ⟨j, hv, hw⟩ := D.cover_edge h
    by_cases hj : j = i
    · subst j
      exact Or.inl ⟨hv, hw⟩
    · obtain ⟨c, hc⟩ := block_contains_cut D hG a j
      have hleaf : D.IsLeafAt c.val j := ⟨hc, fun h => hj ((hinner j).mp h)⟩
      have hsub : D.bag j ⊆ D.flower c.val :=
        fun _ hz => Set.mem_insert_of_mem _ ⟨j, hleaf, hz⟩
      rcases hcuts c with rfl | rfl
      · exact Or.inr (Or.inl ⟨hsub hv, hsub hw⟩)
      · exact Or.inr (Or.inr ⟨hsub hv, hsub hw⟩)
  have outsideSeam {v : V} (hvX : v ∈ X) (hvR : v ∈ R) : v = b.val :=
    (Set.mem_insert_iff.mp hvX).resolve_right (not_not_intro hvR)
  have edge_X {v w : X} (h : (G.induce X).Adj v w) :
      (v.val ∈ B ∧ w.val ∈ B) ∨ (v.val ∈ L ∧ w.val ∈ L) := by
    rcases edge_cover h with hB | hL | hR
    · exact Or.inl hB
    · exact Or.inr hL
    · exact (h.ne (Subtype.ext ((outsideSeam v.property hR.1).trans
        (outsideSeam w.property hR.2).symm))).elim
  let p : OnePoint B L X :=
    { left := ⟨Set.inclusion Bsub, Set.inclusion_injective Bsub⟩
      right := ⟨Set.inclusion Lsub, Set.inclusion_injective Lsub⟩
      a := ⟨a.val, ha⟩
      b := ⟨a.val, Set.mem_insert _ _⟩
      identify := by
        intro x l
        constructor
        · intro h
          have hx : x.val = l.val := congrArg Subtype.val h
          have he := blockSeam a x.property (hx.symm ▸ l.property)
          exact ⟨Subtype.ext he, Subtype.ext (hx.symm.trans he)⟩
        · rintro ⟨rfl, rfl⟩
          exact Subtype.ext rfl
      cover := by
        intro v
        let : Nontrivial V := ⟨⟨a.val, b.val, hab⟩⟩
        obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v.val
        rcases edge_cover hw with hB | hL | hR
        · exact Or.inl ⟨⟨v.val, hB.1⟩, Subtype.ext rfl⟩
        · exact Or.inr ⟨⟨v.val, hL.1⟩, Subtype.ext rfl⟩
        · have he := outsideSeam v.property hR.1
          exact Or.inl ⟨⟨v.val, he.symm ▸ hb⟩, Subtype.ext rfl⟩ }
  have first_graph : G.induce X = p.graph (G.induce B) (G.induce L) := by
    ext v w
    change G.Adj v.val w.val ↔ ((G.induce B).map p.left).Adj v w ∨
      ((G.induce L).map p.right).Adj v w
    rw [SimpleGraph.map_adj, SimpleGraph.map_adj]
    constructor
    · intro h
      rcases edge_X h with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact Or.inl ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, Subtype.ext rfl, Subtype.ext rfl⟩
      · exact Or.inr ⟨⟨v.val, hv⟩, ⟨w.val, hw⟩, h, Subtype.ext rfl, Subtype.ext rfl⟩
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩) <;> exact h
  let q := rightSep.onePoint
  let y : B := ⟨b.val, hb⟩
  have hy : q.a = p.left y := Subtype.ext rightSep.root
  have hr : q.b = ⟨b.val, Set.mem_insert _ _⟩ := Subtype.ext rightSep.flowerRoot
  have hL := flowerMass_pos_of_leaf D hla.choose_spec
  have hR := flowerMass_pos_of_leaf D hlb.choose_spec
  refine ⟨leftSep.flower_connected, rightSep.flower_connected, ?_, ?_⟩
  · have h₁ := onePoint_card p
    have h₂ := onePoint_card q
    change Nat.card V + 1 = Nat.card X + Nat.card R at h₂
    change 1 ≤ Nat.card L - 1 at hL
    change 1 ≤ Nat.card R - 1 at hR
    change Nat.card V = Nat.card B + (Nat.card L - 1) + (Nat.card R - 1)
    omega
  · have hg := rightSep.graph_eq
    change G = q.graph (G.induce X) (G.induce R) at hg
    rw [congrArg connectedSetCount hg, first_graph, two_cut_gluing_count _ _ _ p q y hy, hr]

/-- A two-cut core whose unique inner block is an edge has no bad core node. -/
private theorem two_cut_no_bad {V : Type*} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) {a b : actualCuts D} {i : D.Index}
    (hcuts : ∀ v : actualCuts D, v = a ∨ v = b)
    (ha : a.val ∈ D.bag i) (hb : b.val ∈ D.bag i)
    (hinner : ∀ j, D.IsInnerBlock j ↔ j = i)
    (hcard : Nat.card (D.bag i) = 2) :
    ∀ x, ¬ badCoreNode D x := by
  have hi := (hinner i).mpr rfl
  have degree (c : actualCuts D) :
      OneJoinedPathTrees.degree (coreGraph D) (coreCut D c.val c.property) = 1 := by
    have hci : c.val ∈ D.bag i := by
      rcases hcuts c with rfl | rfl
      · exact ha
      · exact hb
    refine Set.ncard_eq_one.mpr ⟨⟨.inr i, hi⟩, ?_⟩
    ext x
    rw [Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases x with ⟨v | j, hj⟩
      · exact hx.elim
      · exact Subtype.ext (congrArg Sum.inr ((hinner j).mp hj))
    · rintro rfl
      exact hci
  rintro ⟨v | j, hj⟩
  · change ¬ (3 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hj) ∨
      (2 ≤ OneJoinedPathTrees.degree (coreGraph D) (coreCut D v hj) ∧ _))
    rw [degree ⟨v, hj⟩]
    omega
  · change ¬ 3 ≤ Nat.card (D.bag j)
    rw [(hinner j).mp hj, hcard]
    omega

private theorem two_cut_canonical_chain_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let n := p + q + 1
    connectedSetCount (chain (oneCutLeft n) 1 (oneCutRight n)) ≤
      connectedSetCount (chain p 1 q) := by
  by_cases h : p ≤ q
  · exact (two_cut_ordered_chain_minimum hp h).1
  · dsimp only
    have he : connectedSetCount (chain p 1 q) = connectedSetCount (chain q 1 p) := by
      apply (Nat.cast_inj (R := ℚ)).mp
      rw [two_cut_chain_score hp hq, two_cut_chain_score hq hp]
      ring
    rw [he, Nat.add_comm p q]
    exact (two_cut_ordered_chain_minimum hq (by omega : q ≤ p)).1

/-- Theorem 25 of Alghafri–Dossou-Olory (arXiv:2612.00029v1).
At exactly two cuts, the minimum is attained by the unique ordered chain
with the prescribed optimal masses, and every equality case is that chain. -/
private theorem two_cut_classification {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : BlockIncidence G) (hG : G.Connected) (hc : cutCount G = 2) :
    let n := Nat.card V - 1
    let p₀ := oneCutLeft n
    let q₀ := oneCutRight n
    1 ≤ p₀ ∧ p₀ ≤ q₀ ∧ p₀ + q₀ + 2 = Nat.card V ∧
      connectedSetCount (chain p₀ 1 q₀) ≤ connectedSetCount G ∧
      (connectedSetCount G = connectedSetCount (chain p₀ 1 q₀) ↔
        Nonempty (G ≃g chain p₀ 1 q₀)) := by
  classical
  dsimp only
  obtain ⟨a, b, i, hab, hcuts, ha, hb, hinner, hla, hlb, hle⟩ := two_cut_core D hc
  let B := D.bag i
  let H := G.induce B
  let x : B := ⟨a.val, ha⟩
  let y : B := ⟨b.val, hb⟩
  let L := D.flower a.val
  let R := D.flower b.val
  let l : L := ⟨a.val, Set.mem_insert _ _⟩
  let r : R := ⟨b.val, Set.mem_insert _ _⟩
  let p := flowerMass D a.val
  let q := flowerMass D b.val
  let n := Nat.card V - 1
  let p₀ := oneCutLeft n
  let q₀ := oneCutRight n
  let A : ℚ := connectedSetCount H
  let Ax : ℚ := rootedCount H x
  let Ay : ℚ := rootedCount H y
  let Axy : ℚ := connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S)
  let target := twoFlowerScore A Ax Ay Axy
    (armAvoiding 0 p) (armRooted 0 p) (armAvoiding 0 q) (armRooted 0 q)
  obtain ⟨hLc, hRc, horder, hscore⟩ := two_cut_decomposition D hG hab hcuts ha hb hinner hla hlb
  have hbcard : 2 ≤ Nat.card B := (D.block i).card
  have hB := (D.block i).connected
  have hp : 1 ≤ p := flowerMass_pos_of_leaf D hla.choose_spec
  have hq : 1 ≤ q := flowerMass_pos_of_leaf D hlb.choose_spec
  have hpq : p ≤ q := hle
  change Nat.card V = Nat.card B + p + q at horder
  have hn : 3 ≤ n := by dsimp only [n]; omega
  have hp₀ : 1 ≤ p₀ := by dsimp [p₀, oneCutLeft]; split <;> omega
  have h₀ : p₀ ≤ q₀ ∧ p₀ + q₀ + 2 = Nat.card V := by
    simp only [q₀, p₀, oneCutRight, oneCutLeft]
    split <;> dsimp only [n] at * <;> omega
  have hA : 3 ≤ A := by
    have ht := connectedSetCount_lower hB
    have hcard : (2 : ℚ) ≤ Nat.card B := by exact_mod_cast hbcard
    have hprod := mul_nonneg (sub_nonneg.mpr hcard)
      (show (0 : ℚ) ≤ (Nat.card B : ℚ) + 3 by linarith)
    change triangular (Nat.card B : ℚ) ≤ A at ht
    unfold triangular at ht
    nlinarith only [ht, hprod]
  have hAx : 2 ≤ Ax := by
    change (2 : ℚ) ≤ (rootedCount H x : ℚ)
    exact_mod_cast hbcard.trans (rootedCount_ge_card hB x)
  have hAy : 2 ≤ Ay := by
    change (2 : ℚ) ≤ (rootedCount H y : ℚ)
    exact_mod_cast hbcard.trans (rootedCount_ge_card hB y)
  have hAxy : 1 ≤ Axy := by
    have : Nonempty (ConnectedSets H (fun S => y ∈ S ∧ x ∈ S)) :=
      ⟨⟨Set.univ, H.induceUnivIso.connected_iff.mpr hB, Set.mem_univ _, Set.mem_univ _⟩⟩
    change (1 : ℚ) ≤ (connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S) : ℚ)
    exact_mod_cast (show 1 ≤ connectedSetsCard H (fun S => y ∈ S ∧ x ∈ S) from Nat.card_pos)
  have hRcount : q + 1 ≤ rootedCount (G.induce R) r := by
    have h := rootedCount_ge_card hRc r
    change Nat.card R ≤ rootedCount (G.induce R) r at h
    change 1 ≤ Nat.card R - 1 at hq
    change Nat.card R - 1 + 1 ≤ _
    omega
  have hnorm := two_cut_normalize_flowers D a.property b.property hla hlb (A := A) hAx hAy hAxy
    ((show 2 ≤ q + 1 by omega).trans hRcount)
  have htarget : target ≤ connectedSetCount G := hnorm.1.trans_eq hscore.symm
  refine ⟨hp₀, h₀.1, h₀.2, ?_⟩
  by_cases hcard : Nat.card B = 2
  · have hbnd : (connectedSetCount (chain p 1 q) : ℚ) ≤ target := by
      rw [← two_cut_bridge_gadget_score hp hq]
      have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
      have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
      have hx : 0 ≤ triangular (p : ℚ) := by linarith only [hp', mass_le_triangular p]
      have hy : 0 ≤ triangular (q : ℚ) := by linarith only [hq', mass_le_triangular q]
      have hl := mul_le_mul_of_nonneg_left hAx hx
      have hr := mul_le_mul_of_nonneg_left hAy hy
      have hlr := mul_le_mul_of_nonneg_left hAxy (mul_nonneg hx hy)
      norm_num [target, twoFlowerScore, armRooted]
      linarith only [hA, hl, hr, hlr]
    have hn' : p + q + 1 = n := by dsimp only [n]; omega
    have hmin := two_cut_ordered_chain_minimum hp hpq
    dsimp only at hmin
    rw [hn'] at hmin
    have hchain : connectedSetCount (chain p 1 q) ≤ connectedSetCount G := by
      exact_mod_cast hbnd.trans htarget
    refine ⟨hmin.1.trans hchain, ⟨?_, fun ⟨e⟩ => connectedSetCount_iso e⟩⟩
    intro he
    have hcEq : connectedSetCount (chain p 1 q) = connectedSetCount (chain p₀ 1 q₀) :=
      le_antisymm (hchain.trans_eq he) hmin.1
    have hparam := hmin.2.mp hcEq
    have hnoException : ¬ (p = 1 ∧ q = 3) := by
      rintro ⟨hp1, hq3⟩
      have h5 : n = 5 := by omega
      have h2 : p₀ = 2 := by simp [p₀, oneCutLeft, h5]
      omega
    have hCT : (connectedSetCount G : ℚ) = connectedSetCount (chain p 1 q) := by
      exact_mod_cast he.trans hcEq.symm
    have htEq : (connectedSetCount G : ℚ) = target :=
      le_antisymm (hCT.le.trans hbnd) htarget
    obtain ⟨hEqL, hEqR⟩ := hnorm.2.mp (hscore.symm.trans htEq)
    let R₁ := Ax + ((rootedCount (G.induce R) r : ℚ) - 1) * Axy
    let R₂ := Ay + (armRooted 0 p - 1) * Axy
    have hR₁ : 2 + (q : ℚ) ≤ R₁ := by
      have hq' : (q : ℚ) + 1 ≤ rootedCount (G.induce R) r := by exact_mod_cast hRcount
      have hle' : (q : ℚ) ≤ (rootedCount (G.induce R) r : ℚ) - 1 := by linarith
      have ht := mul_le_mul hle' hAxy (by norm_num) ((Nat.cast_nonneg q).trans hle')
      dsimp only [R₁]
      linarith only [ht, hAx]
    have hR₂ : 2 + (p : ℚ) ≤ R₂ := by
      have hpT := mass_le_triangular p
      have hT : (p : ℚ) ≤ armRooted 0 p - 1 := by simpa [armRooted] using hpT
      have ht := mul_le_mul hT hAxy (by norm_num) ((Nat.cast_nonneg p).trans hT)
      dsimp only [R₂]
      linarith only [ht, hAy]
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
    have hLiso := flower_iso_gadget_of_equality D a.property hLc hla
      (show 3 ≤ R₁ by linarith only [hq', hR₁])
      (by
        rintro ⟨hR, hm⟩
        change p = 3 at hm
        have hq' : (q : ℚ) ≤ 1 := by linarith only [hR, hR₁]
        have : q ≤ 1 := by exact_mod_cast hq'
        omega) hEqL
    have hRiso := flower_iso_gadget_of_equality D b.property hRc hlb
      (show 3 ≤ R₂ by linarith only [hp', hR₂])
      (by
        rintro ⟨hR, hm⟩
        change q = 3 at hm
        have hp' : (p : ℚ) ≤ 1 := by linarith only [hR, hR₂]
        have : p ≤ 1 := by exact_mod_cast hp'
        exact hnoException ⟨by omega, hm⟩) hEqR
    have hgood := two_cut_no_bad D hcuts ha hb hinner hcard
    have hflowers (c : actualCuts D) : ∃ f : G.induce (D.flower c.val) ≃g
        gadget (flowerMass D c.val),
        f ⟨c.val, Set.mem_insert _ _⟩ = gadgetRoot (flowerMass D c.val) := by
      rcases hcuts c with rfl | rfl
      · exact hLiso
      · exact hRiso
    obtain ⟨e⟩ := actualCut_path_of_no_bad D a hgood
    have hcover := no_bad_endpoint_cover D hG hc.ge hgood e
    have extract (c : ℕ) (h₂ : 2 ≤ c)
        (e' : SimpleGraph.pathGraph c ≃g G.induce (actualCuts D))
        (hcover' : EndpointFlowerCover D (e' ⟨0, by omega⟩) (e' ⟨c - 1, by omega⟩)) :
        ∃ j k, 1 ≤ j ∧ j ≤ k ∧ Nonempty (G ≃g chain j (c - 1) k) := by
      cases c with
      | zero => omega
      | succ d =>
        simpa only [Nat.succ_sub_one] using
          ordered_chain_of_endpoint_cover D e' hcover' hflowers
    obtain ⟨j, k, hj, hjk, ⟨f⟩⟩ := extract (cutCount G) hc.ge e hcover
    have f' : G ≃g chain j 1 k := (show cutCount G - 1 = 1 by omega) ▸ f
    have hcard' := (Nat.card_congr f'.toEquiv).trans (chain_parameters hj (hj.trans hjk) 1).2.1
    have hn'' : j + k + 1 = n := by dsimp only [n]; omega
    have hmin' := two_cut_ordered_chain_minimum hj hjk
    dsimp only at hmin'
    rw [hn''] at hmin'
    obtain ⟨hj', hk'⟩ := hmin'.2.mp ((connectedSetCount_iso f').symm.trans he)
    exact ⟨hj' ▸ hk' ▸ f'⟩
  · let t := Nat.card B - 2
    have ht : 1 ≤ t := by dsimp only [t]; omega
    have hsize : Nat.card B = 1 + t + 1 := by dsimp only [t]; omega
    obtain ⟨hzero, hone, htwo⟩ := block_bounds H (1 + t) (by omega) hsize hB
      (D.block i).delete_connected
    have hxy : withMarks H Set.Nonempty [y, x] = Axy := by
      unfold withMarks Axy
      congr 1
      apply connectedSetsCard_congr
      intro S
      refine ⟨fun hs => ⟨hs.2 y (by simp), hs.2 x (by simp)⟩, ?_⟩
      intro hs
      refine ⟨⟨y, hs.1⟩, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hs.1
      · exact hs.2
    have hstrict := two_cut_large_block_comparison (A := A) (A₁ := Ax) (A₂ := Ay)
      (A₁₂ := Axy) hp hpq ht
      (by rw [withMarks_empty] at hzero; push_cast at hzero; simpa only [add_comm] using hzero)
      (by have hx := hone x; rw [withMarks_singleton] at hx; push_cast at hx
          simpa only [add_comm] using hx)
      (by have hy := hone y; rw [withMarks_singleton] at hy; push_cast at hy
          simpa only [add_comm] using hy)
      (by rw [← hxy]; exact htwo y x (fun h => hab (congrArg Subtype.val h).symm))
    have hn' : p + t + q + 1 = n := by dsimp only [n]; omega
    have hle' := two_cut_canonical_chain_le (p := p + t) (by omega) hq
    dsimp only at hle'
    rw [hn'] at hle'
    have hlt := hle'.trans_lt (show connectedSetCount (chain (p + t) 1 q) <
      connectedSetCount G by exact_mod_cast hstrict.trans_le htarget)
    exact ⟨hlt.le, ⟨fun he => (hlt.ne he.symm).elim, fun ⟨e⟩ => connectedSetCount_iso e⟩⟩

/-- A global minimizer with exactly two cuts is an admissible ordered chain. -/
theorem minimizer_chain_of_two_cuts {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hc : cutCount G = 2)
    (hmin : ∀ (W : Type u) [Finite W] (H : SimpleGraph W), H.Connected →
      Nat.card W = Nat.card V → cutCount H = cutCount G →
      connectedSetCount G ≤ connectedSetCount H) :
    ∃ p q, 1 ≤ p ∧ p ≤ q ∧ p + q + cutCount G = Nat.card V ∧
      cutCount (chain p (cutCount G - 1) q) = cutCount G ∧
      Nonempty (G ≃g chain p (cutCount G - 1) q) := by
  have horder : cutCount G ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨D⟩ := BlockIncidence.exists_blockIncidence hG (by omega : 2 ≤ Nat.card V)
  have h := two_cut_classification D hG hc
  dsimp only at h
  obtain ⟨hp, hpq, hn, hle, heq⟩ := h
  let p := oneCutLeft (Nat.card V - 1)
  let q := oneCutRight (Nat.card V - 1)
  obtain ⟨hconn, hcard, hcuts, _⟩ := chain_parameters hp (hp.trans hpq) 1
  let e := SimpleGraph.Iso.comap (Equiv.ulift : ULift.{u} (ChainVertex p 1 q) ≃ _)
    (chain p 1 q)
  have hcard' : Nat.card (ULift.{u} (ChainVertex p 1 q)) = Nat.card V := by
    rw [Nat.card_congr e.toEquiv, hcard]
    change p + q + 2 = Nat.card V at hn
    omega
  have hcuts' : cutCount _ = cutCount G := (Score.cutCount_iso e).trans (hcuts.trans hc.symm)
  have hle' := hmin _ _ (e.connected_iff.mpr hconn) hcard' hcuts'
  rw [connectedSetCount_iso e] at hle'
  obtain ⟨f⟩ := heq.mp (le_antisymm hle' hle)
  have hl : cutCount G - 1 = 1 := by omega
  refine ⟨p, q, hp, hpq, by rw [hc]; exact hn, ?_, ?_⟩
  · rw [hl]
    exact hcuts.trans hc.symm
  · rw [hl]
    exact ⟨f⟩

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
