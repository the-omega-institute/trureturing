/- GID: D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized cycle polynomial counts path colorings with distinct endpoints. -/

import D5.S3.Combinatorics.Graph.Coloring.SimpleChromaticPolynomial
import D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace D5.S3.Combinatorics.Graph.Coloring.CycleChromaticPolynomial

open Polynomial SimpleGraph SimpleChromaticPolynomial ZhangDongCycleFactors Classical
open D5.S3.Combinatorics.Graph.Domination

noncomputable section

private abbrev Path (α : Type*) (n : ℕ) (c : α) :=
  { f : Fin (n + 1) → α // f 0 = c ∧ ∀ i : Fin n, f i.castSucc ≠ f i.succ }

private def lastColor {α : Type*} {n : ℕ} {c : α} (p : Path α n c) : α :=
  p.val (Fin.last n)

private def pathZero {α : Type*} (c : α) : Path α 0 c ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => c, rfl, Fin.elim0⟩
  left_inv f := Subtype.ext (funext (fun i => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    rw [hi]
    exact f.property.1.symm))
  right_inv _ := rfl

private theorem subtype_heq {α : Type*} {p q : α → Prop}
    (h : p = q) {a : Subtype p} {b : Subtype q} (he : a.val = b.val) : HEq a b := by
  subst q
  exact heq_of_eq (Subtype.ext he)

private def pathStep {α : Type*} (n : ℕ) (c : α) :
    Path α (n + 1) c ≃ Σ p : Path α n c, { d : α // d ≠ lastColor p } where
  toFun f := ⟨⟨Fin.init f.val, by simpa [Fin.init] using f.property.1, fun i => by
    simpa [Fin.init] using f.property.2 i.castSucc⟩,
    ⟨f.val (Fin.last (n + 1)), by
      simpa [lastColor, Fin.init] using (f.property.2 (Fin.last n)).symm⟩⟩
  invFun s := ⟨Fin.snoc s.1.val s.2.val, by
    simpa using s.1.property.1, fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [lastColor] using s.2.property.symm
      · simpa [← Fin.castSucc_succ] using s.1.property.2 i⟩
  left_inv f := Subtype.ext (Fin.snoc_init_self f.val)
  right_inv s := by
    rcases s with ⟨p, d⟩
    let snoc := @Fin.snoc (n + 1) (fun _ => α) p.val d.val
    have h₁ : Fin.init snoc = p.val := Fin.init_snoc _ _
    have hp : (⟨Fin.init snoc, by rw [h₁]; exact p.property⟩ : Path α n c) = p :=
      Subtype.ext h₁
    refine Sigma.ext hp (subtype_heq ?_ ?_)
    · exact congrArg (fun p : Path α n c => fun x => x ≠ lastColor p) hp
    · change snoc (Fin.last (n + 1)) = d.val
      exact Fin.snoc_last _ _


private def stepFixed {α : Type*} (n : ℕ) (c d : α) :
    {f : Path α (n + 1) c // lastColor f = d} ≃ {p : Path α n c // lastColor p ≠ d} := by
  refine ((pathStep n c).subtypeEquiv (q := fun s => s.2.val = d) (fun f => ?_)).trans ?_
  · rfl
  · exact {
      toFun := fun s => ⟨s.val.1, fun h => s.val.2.property (s.property.trans h.symm)⟩
      invFun := fun p => ⟨⟨p.val, d, p.property.symm⟩, rfl⟩
      left_inv := fun ⟨⟨p, d', hn⟩, he⟩ => by
        change d' = d at he
        subst d'
        rfl
      right_inv := fun _ => rfl }

private theorem total_paths {k : ℕ} (c : Fin k) (n : ℕ) :
    Fintype.card (Path (Fin k) n c) = (k - 1) ^ n := by
  induction n with
  | zero => simpa using Fintype.card_congr (pathZero c)
  | succ n ih =>
    rw [Fintype.card_congr (pathStep n c), Fintype.card_sigma]
    have h (a : Fin k) : Fintype.card { d : Fin k // d ≠ a } = k - 1 := by
      simp [Fintype.card_subtype_compl (fun d : Fin k => d = a)]
    simp [h, ih, pow_succ]

private theorem fixed_paths {k : ℕ} {c d : Fin k} (hc : c ≠ d) (n : ℕ) :
    (Fintype.card {p : Path (Fin k) n c // lastColor p = d} : ℝ) =
      (cycleFactor n).eval ((k : ℝ) - 1) := by
  have hk : 1 ≤ k := by have := c.isLt; omega
  induction n with
  | zero =>
    have : IsEmpty {p : Path (Fin k) 0 c // lastColor p = d} := ⟨fun p =>
      hc (p.val.property.1.symm.trans p.property)⟩
    simp [cycleFactor]
  | succ n ih =>
    rw [Fintype.card_congr (stepFixed n c d)]
    have h := Fintype.card_subtype_compl (fun p : Path (Fin k) n c => lastColor p = d)
    have hc' : Fintype.card {p : Path (Fin k) n c // lastColor p = d} ≤
        Fintype.card (Path (Fin k) n c) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [h, Nat.cast_sub hc', total_paths, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one, ih]
    simp [cycleFactor]

private theorem cycle_sub_val {n : ℕ} (hn : 1 ≤ n) (v w : Fin (n + 1)) :
    (v - w).val = 1 ↔ v.val = w.val + 1 ∨ (v.val = 0 ∧ w.val = n) := by
  rw [Fin.val_sub]
  have hv := v.isLt
  have hw := w.isLt
  by_cases h : w.val ≤ v.val
  · have he : n + 1 - w.val + v.val = (v.val - w.val) + (n + 1) := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cycle_constraint {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (f : Fin (n + 1) → α) :
    (∀ ⦃v w⦄, (cycleGraph (n + 1)).Adj v w → f v ≠ f w) ↔
      (∀ i : Fin n, f i.castSucc ≠ f i.succ) ∧ f 0 ≠ f (Fin.last n) := by
  constructor
  · intro h
    refine ⟨fun i => h ?_, h ?_⟩
    · exact cycleGraph_adj'.2 (Or.inr ((cycle_sub_val hn _ _).2 (Or.inl rfl)))
    · exact cycleGraph_adj'.2 (Or.inl ((cycle_sub_val hn _ _).2 (Or.inr ⟨rfl, rfl⟩)))
  · rintro ⟨hstep, hend⟩ v w hw
    have hforward (v w : Fin (n + 1)) (h : (v - w).val = 1) : f w ≠ f v := by
      rcases (cycle_sub_val hn v w).1 h with he | ⟨hv, hw⟩
      · let i : Fin n := ⟨w.val, by have := v.isLt; omega⟩
        have hw' : i.castSucc = w := Fin.ext rfl
        have hv' : i.succ = v := Fin.ext he.symm
        simpa only [hw', hv'] using hstep i
      · have hv' : v = 0 := Fin.ext hv
        have hw' : w = Fin.last n := Fin.ext hw
        simpa only [hv', hw'] using hend.symm
    exact (cycleGraph_adj'.1 hw).elim (fun h => (hforward v w h).symm) (hforward w v)

private def cycleColorEquiv {n : ℕ} (hn : 1 ≤ n) (α : Type*) :
    (cycleGraph (n + 1)).Coloring α ≃
      Σ c : α, Σ d : { d : α // c ≠ d }, {p : Path α n c // lastColor p = d.val} where
  toFun f :=
    let h := (cycle_constraint hn f).mp (fun _ _ h => f.valid h)
    ⟨f 0, ⟨f (Fin.last n), h.2⟩, ⟨⟨f, rfl, h.1⟩, rfl⟩⟩
  invFun s := SimpleGraph.Coloring.mk s.2.2.val.val (fun {v w} h =>
    (cycle_constraint hn s.2.2.val.val).mpr ⟨s.2.2.val.property.2, by
      rw [s.2.2.val.property.1]
      change s.1 ≠ lastColor s.2.2.val
      rw [s.2.2.property]
      exact s.2.1.property⟩ (v := v) (w := w) h)
  left_inv f := by ext; rfl
  right_inv s := by
    rcases s with ⟨c, d, p, hp⟩
    apply Sigma.ext p.property.1
    rcases p with ⟨f, hf, hs⟩
    change f 0 = c at hf
    subst c
    rcases d with ⟨d, hd⟩
    change f (Fin.last n) = d at hp
    subst d
    rfl

/-- The chromatic polynomial of an actual cycle in terms of its normalized
edge-attachment factor, translated back from the shifted variable. -/
theorem chromaticPolynomial_cycle {n : ℕ} (hn : 1 ≤ n) :
    chromaticPolynomial (cycleGraph (n + 1)) =
      X * (X - 1) * (cycleFactor n).comp (X - 1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial (cycleGraph (n+1))).eval (k : ℝ) =
    (X * (X - 1) * (cycleFactor n).comp (X - 1)).eval (k : ℝ)
  rw [eval_chromaticPolynomial_nat, Nat.card_congr (cycleColorEquiv hn (Fin k))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum,
    eval_mul, eval_X, eval_sub, eval_one, eval_comp]
  have h (c : Fin k) :
      ∑ d : {d : Fin k // c ≠ d},
        (Fintype.card {p : Path (Fin k) n c // lastColor p = d.val} : ℝ) =
      ((k : ℝ) - 1) * (cycleFactor n).eval ((k : ℝ) - 1) := by
    have hk : 1 ≤ k := by have := c.isLt; omega
    have hcard : Fintype.card {d : Fin k // c ≠ d} = k - 1 := by
      simp [Fintype.card_subtype_compl (fun d : Fin k => c = d)]
    have hfixed (d : {d : Fin k // c ≠ d}) := fixed_paths d.property n
    simp [hfixed, hcard, Nat.cast_sub hk]
  simp [h, mul_assoc]

private theorem cycle_cliqueNum {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph (n + 1)).cliqueNum = 2 := by
  let G := cycleGraph (n + 1)
  have hsub (u v : Fin (n + 1)) := cycle_sub_val (by omega : 1 ≤ n) u v
  have hfree : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    simp only [G, cycleGraph_adj', hsub] at hab hac hbc
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    omega
  have hle : G.cliqueNum ≤ 2 := by
    by_contra h
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact (hfree.mono (by omega)) s hs
  let b : Fin (n + 1) := ⟨1, by omega⟩
  have hab : G.Adj 0 b := cycleGraph_adj'.mpr (Or.inr ((hsub b 0).mpr (Or.inl rfl)))
  have hcl : G.IsClique (↑({0, b} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    simpa [hab.ne] using hab
  exact le_antisymm hle (by simpa [hab.ne] using hcl.card_le_cliqueNum)

/-- Start with one edge and attach each cycle along an existing edge. Each
index in the list is one less than the length of its cycle. -/
inductive EdgeCycleAssembly : {V : Type} → [Finite V] → SimpleGraph V → List ℕ → Prop
  | edge : EdgeCycleAssembly (cycleGraph 2) []
  | attach {V : Type} [Finite V] {G : SimpleGraph V} {pieces : List ℕ}
      (previous : EdgeCycleAssembly G pieces) {a : ℕ} (ha : 3 ≤ a)
      (A : Fin 2 ↪ V) (B : Fin 2 ↪ Fin (a + 1))
      (hA : G.IsClique (Set.range A)) (hB : (cycleGraph (a + 1)).IsClique (Set.range B)) :
      EdgeCycleAssembly (AlikhaniGhanbariHenningCliqueGluing.glue
        G (cycleGraph (a + 1)) A B) (a :: pieces)

private theorem edge_factor_cons (a : ℕ) (pieces : List ℕ) :
    edgeCyclePolynomial (a :: pieces) = edgeCyclePolynomial pieces * (cycleFactor a).comp (X - 1) := by
  change ((X + 1) * X * (cycleFactor a * (pieces.map cycleFactor).prod)).comp (X - 1) =
    ((X + 1) * X * (pieces.map cycleFactor).prod).comp (X - 1) * (cycleFactor a).comp (X - 1)
  rw [← mul_comp]
  ac_rfl

private theorem edge_factor_nil : edgeCyclePolynomial [] = X * (X - 1) := by
  change (((X : ℝ[X]) + 1) * X * 1).comp (X - 1) = _
  simp

private theorem assembly_correspondence {V : Type} [Finite V] {G : SimpleGraph V}
    {pieces : List ℕ} (h : EdgeCycleAssembly G pieces) :
    (∀ a ∈ pieces, 3 ≤ a) ∧ G.cliqueNum = 2 ∧ chromaticPolynomial G = edgeCyclePolynomial pieces := by
  induction h with
  | edge =>
    refine ⟨by simp, ?_, ?_⟩
    · simp [cycleGraph_two_eq_top, cliqueNum_top, Nat.card_eq_fintype_card]
    · rw [chromaticPolynomial_cycle (n := 1) (by omega), edge_factor_nil]
      simp [cycleFactor]
  | @attach V _ G pieces previous a ha A B hA hB ih =>
    have hd : descPochhammer ℝ 2 = X * (X - 1) := by
      rw [show 2 = 1 + 1 by rfl, descPochhammer_succ_right]
      simp
    have hp := chromaticPolynomial_glue G (cycleGraph (a + 1)) A B hA hB
    rw [hd, chromaticPolynomial_cycle (by omega : 1 ≤ a), ih.2.2] at hp
    refine ⟨?_, ?_, ?_⟩
    · simpa [ha] using ih.1
    · rw [cliqueNum_glue G (cycleGraph (a + 1)) A B hA hB, ih.2.1, cycle_cliqueNum ha]
      simp
    · rw [edge_factor_cons]
      apply mul_right_cancel₀ (show (X : ℝ[X]) * (X - 1) ≠ 0 from
        mul_ne_zero X_ne_zero (by exact X_sub_C_ne_zero 1))
      rw [hp]
      ring

/-- For a graph constructed by gluing cycles along edges, the exact
classification applies to its ordinary chromatic polynomial at its clique threshold. -/
theorem edge_glued_cycle_classification {V : Type} [Finite V] {G : SimpleGraph V}
    {pieces : List ℕ} (h : EdgeCycleAssembly G pieces) :
    G.cliqueNum = 2 ∧
    ((∀ x : ℝ, (G.cliqueNum : ℝ) ≤ x → 0 ≤ midpointDeficit (chromaticPolynomial G) x) ↔
      Odd (oddPieceCount pieces) ∨ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2)) := by
  obtain ⟨hs, hc, hp⟩ := assembly_correspondence h
  refine ⟨hc, ?_⟩
  simpa [hc, hp] using edge_cycle_classification pieces hs

/-- The ordinary chromatic polynomial of each even simple cycle of length at
least six has negative midpoint deficit at the same real center. -/
theorem even_cycle_chromatic_obstruction {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    midpointDeficit (chromaticPolynomial (cycleGraph (n + 1))) (9 / 4) < 0 := by
  rw [chromaticPolynomial_cycle (by omega : 1 ≤ n)]
  apply sub_neg.mpr
  simp only [eval_mul, eval_X, eval_sub, eval_one, eval_comp]
  have h := cycleFactor_long_even_obstruction hn ho
  norm_num at ⊢
  ring_nf at h ⊢
  linarith

/-- The exact equality and failure ranges also apply to the ordinary chromatic
polynomial of each edge-glued cycle assembly. -/
theorem edge_glued_cycle_boundaries {V : Type} [Finite V] {G : SimpleGraph V}
    {pieces : List ℕ} (h : EdgeCycleAssembly G pieces) :
    midpointDeficit (chromaticPolynomial G) 2 =
      (if oddPieceCount pieces = 0 then 4 else 0) ∧
    (Odd (oddPieceCount pieces) → ∀ x : ℝ, 2 ≤ x →
      (midpointDeficit (chromaticPolynomial G) x = 0 ↔ x = 2)) ∧
    (((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2) → ∀ x : ℝ, 2 ≤ x →
      0 < midpointDeficit (chromaticPolynomial G) x) ∧
    (Even (oddPieceCount pieces) → oddPieceCount pieces ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 2 < x → x < 2 + ε →
        midpointDeficit (chromaticPolynomial G) x < 0) ∧
    (oddPieceCount pieces = 0 → ¬ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2) →
      midpointDeficit (chromaticPolynomial G) (9 / 4) < 0) := by
  obtain ⟨hs, _, hp⟩ := assembly_correspondence h
  rw [hp]
  exact edge_cycle_boundaries pieces hs

/-- Start at a vertex and glue on complete graphs along proper nonempty cliques
or cycles of length at least four along vertices or edges. -/
inductive CycleCliqueAssembly : {V : Type} → [Finite V] → SimpleGraph V → Prop
  | vertex : CycleCliqueAssembly (⊤ : SimpleGraph (Fin 1))
  | clique {V : Type} [Finite V] {G : SimpleGraph V} (previous : CycleCliqueAssembly G)
      {r m : ℕ} (hr : 0 < r) (hm : r < m) (A : Fin r ↪ V) (B : Fin r ↪ Fin m)
      (hA : G.IsClique (Set.range A)) :
      CycleCliqueAssembly (AlikhaniGhanbariHenningCliqueGluing.glue
        G (⊤ : SimpleGraph (Fin m)) A B)
  | cycle {V : Type} [Finite V] {G : SimpleGraph V} (previous : CycleCliqueAssembly G)
      {r a : ℕ} (hr : r = 1 ∨ r = 2) (ha : 3 ≤ a) (A : Fin r ↪ V) (B : Fin r ↪ Fin (a + 1))
      (hA : G.IsClique (Set.range A)) (hB : (cycleGraph (a + 1)).IsClique (Set.range B)) :
      CycleCliqueAssembly (AlikhaniGhanbariHenningCliqueGluing.glue
        G (cycleGraph (a + 1)) A B)

private def completeColorEquiv (m k : ℕ) :
    (⊤ : SimpleGraph (Fin m)).Coloring (Fin k) ≃ (Fin m ↪ Fin k) where
  toFun c := ⟨c, fun _ _ h => by_contra fun hn => c.valid (by simpa using hn) h⟩
  invFun c := SimpleGraph.Coloring.mk c (fun h => c.injective.ne (by simpa using h))
  left_inv c := by ext; rfl
  right_inv c := by ext; rfl

private theorem complete_chromatic (m : ℕ) :
    chromaticPolynomial (⊤ : SimpleGraph (Fin m)) = descPochhammer ℝ m := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial (⊤ : SimpleGraph (Fin m))).eval (k : ℝ) =
    (descPochhammer ℝ m).eval (k : ℝ)
  rw [eval_chromaticPolynomial_nat, Nat.card_congr (completeColorEquiv m k),
    descPochhammer_eval_eq_descFactorial, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

private def offsetsPolynomial (offsets : List ℕ) : ℝ[X] :=
  (offsets.map fun j : ℕ => X - C (j : ℝ)).prod

private theorem desc_split (r n : ℕ) :
    descPochhammer ℝ (r + n) =
      descPochhammer ℝ r * offsetsPolynomial ((List.range n).map (r + ·)) := by
  induction n with
  | zero => simp [offsetsPolynomial]
  | succ n ih =>
    rw [Nat.add_succ, descPochhammer_succ_right, ih, List.range_succ]
    simp [offsetsPolynomial, mul_assoc]

private def mixedPolynomial (pieces offsets : List ℕ) (vertices : ℕ) : ℝ[X] :=
  X * (X - 1) ^ vertices * offsetsPolynomial offsets *
    ((pieces.map cycleFactor).prod.comp (X - 1))

private theorem mixed_correspondence {V : Type} [Finite V] {G : SimpleGraph V}
    (h : CycleCliqueAssembly G) :
    ∃ (pieces offsets : List ℕ) (vertices : ℕ),
      (∀ a ∈ pieces, 3 ≤ a) ∧ (∀ j ∈ offsets, j < G.cliqueNum) ∧
      chromaticPolynomial G = mixedPolynomial pieces offsets vertices := by
  induction h with
  | vertex =>
    refine ⟨[], [], 0, by simp, by simp, ?_⟩
    rw [complete_chromatic]
    simp [mixedPolynomial, offsetsPolynomial, descPochhammer_succ_right]
  | @clique V _ G prev r m hr hm A B hA ih =>
    obtain ⟨pieces, offsets, vertices, hpieces, hoffsets, hpoly⟩ := ih
    let next := (List.range (m - r)).map (r + ·)
    have hnext : ∀ j ∈ next, j < m := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have := List.mem_range.mp hi
      omega
    have hB : (⊤ : SimpleGraph (Fin m)).IsClique (Set.range B) := SimpleGraph.IsClique.top _
    have hclique := cliqueNum_glue G (⊤ : SimpleGraph (Fin m)) A B hA hB
    rw [cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin] at hclique
    have hg := chromaticPolynomial_glue G (⊤ : SimpleGraph (Fin m)) A B hA hB
    have hd : descPochhammer ℝ m = descPochhammer ℝ r * offsetsPolynomial next := by
      rw [← desc_split, Nat.add_sub_of_le hm.le]
    rw [hpoly, complete_chromatic, hd] at hg
    refine ⟨pieces, offsets ++ next, vertices, hpieces, ?_, ?_⟩
    · intro j hj
      rw [hclique]
      exact (List.mem_append.mp hj).elim
        (fun hj => (hoffsets j hj).trans_le (le_max_left _ _))
        (fun hj => (hnext j hj).trans_le (le_max_right _ _))
    · apply mul_right_cancel₀ ((monic_descPochhammer ℝ r).ne_zero)
      rw [hg]
      simp only [mixedPolynomial, offsetsPolynomial, List.map_append, List.prod_append]
      ring
  | @cycle V _ G prev r a hr ha A B hA hB ih =>
    obtain ⟨pieces, offsets, vertices, hpieces, hoffsets, hpoly⟩ := ih
    have hclique := cliqueNum_glue G (cycleGraph (a + 1)) A B hA hB
    refine ⟨a :: pieces, offsets, vertices + (2 - r), ?_, ?_, ?_⟩
    · simpa [ha] using hpieces
    · intro j hj
      rw [hclique]
      exact (hoffsets j hj).trans_le (le_max_left _ _)
    · have hg := chromaticPolynomial_glue G (cycleGraph (a + 1)) A B hA hB
      rw [hpoly, chromaticPolynomial_cycle (by omega : 1 ≤ a)] at hg
      apply mul_right_cancel₀ ((monic_descPochhammer ℝ r).ne_zero)
      rw [hg]
      rcases hr with h | h <;> subst r <;>
        simp [mixedPolynomial, mul_comp, descPochhammer_succ_right, pow_succ] <;> ring

/-- Mixed clique and cycle assemblies have a strict deficit on the real
clique-threshold interval whenever their clique number is at least three. -/
theorem mixed_cycle_clique_chromatic_midpoint {V : Type} [Finite V] {G : SimpleGraph V}
    (h : CycleCliqueAssembly G) (hc : 3 ≤ G.cliqueNum)
    {x : ℝ} (hx : (G.cliqueNum : ℝ) ≤ x) :
    0 < midpointDeficit (chromaticPolynomial G) x := by
  obtain ⟨pieces, offsets, vertices, hp, hoffsets, hpoly⟩ := mixed_correspondence h
  rw [hpoly]
  apply mixed_cycle_clique_midpoint pieces offsets vertices hp
    ((by exact_mod_cast hc : (3 : ℝ) ≤ G.cliqueNum).trans hx)
  intro j hj
  have hj' : j + 1 ≤ G.cliqueNum := hoffsets j hj
  exact (by exact_mod_cast hj' : (j : ℝ) + 1 ≤ G.cliqueNum).trans hx

end

end D5.S3.Combinatorics.Graph.Coloring.CycleChromaticPolynomial
