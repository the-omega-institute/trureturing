/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite, mathlib/module/Mathlib.Data.Fintype.Powerset, mathlib/module/Mathlib.Analysis.SpecificLimits.Normed, mathlib/module/Mathlib.Algebra.BigOperators.Field]
   utility: none
   digest: The exceptional fraction of labeled four-clique graphs tends to zero. -/

import D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field

/-! # Counting distinct labeled graphs partitionable into four cliques -/

open SimpleGraph Filter Topology
open scoped BigOperators

namespace ClowZaguia

section CrossEdges

variable {V : Type*} {k : ℕ}

/-- A cross edge is an unordered pair in two different prescribed parts. -/
def crosses (part : V → Fin k) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => part u ≠ part v, fun _ _ => propext ne_comm⟩

@[simp] private theorem crosses_mk (part : V → Fin k) (u v : V) :
    crosses part s(u, v) ↔ part u ≠ part v := Iff.rfl

abbrev CrossEdge (part : V → Fin k) := {e // crosses part e}
abbrev EdgeChoice (part : V → Fin k) := CrossEdge part → Bool

/-- The graph completing each part and using the supplied cross edges. -/
def graph (part : V → Fin k) (bits : EdgeChoice part) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∀ h : crosses part e, bits ⟨e, h⟩ = true}

private theorem graph_adj_cross {part : V → Fin k} (bits : EdgeChoice part) {u v : V}
    (h : part u ≠ part v) :
    (graph part bits).Adj u v ↔ bits ⟨s(u, v), (crosses_mk part u v).2 h⟩ = true := by
  rw [graph, fromEdgeSet_adj]
  exact ⟨fun hh => hh.1 _, fun hb => ⟨fun _ => hb, fun huv => h (congrArg part huv)⟩⟩

private theorem cliques_graph (part : V → Fin k) (bits : EdgeChoice part) :
    CopExtension.CliqueClasses (graph part bits) part := by
  intro u v huv
  by_cases h : u = v
  · exact Or.inl h
  · exact Or.inr ((fromEdgeSet_adj _).2 ⟨fun he => ((crosses_mk _ _ _).1 he huv).elim, h⟩)

noncomputable def graphEquiv (part : V → Fin k) :
    EdgeChoice part ≃ {G : SimpleGraph V // CopExtension.CliqueClasses G part} := by
  classical
  let read : SimpleGraph V → EdgeChoice part := fun G e => decide (e.1 ∈ G.edgeSet)
  refine
    { toFun := fun bits => ⟨graph part bits, cliques_graph part bits⟩
      invFun := fun G => read G.1
      left_inv := ?_
      right_inv := ?_ }
  · intro bits
    funext e
    obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.val
    change s(u, v) = e.val at he
    have huv : part u ≠ part v := (crosses_mk _ _ _).1 (he.symm ▸ e.prop)
    have he' : (⟨s(u, v), (crosses_mk _ _ _).2 huv⟩ : CrossEdge part) = e :=
      Subtype.ext he
    apply Bool.eq_iff_iff.mpr
    change (decide (e.val ∈ (graph part bits).edgeSet) = true) ↔ bits e = true
    rw [decide_eq_true_eq, ← he, mem_edgeSet, graph_adj_cross bits huv, he']
  · intro G
    apply Subtype.ext
    ext u v
    by_cases h : part u = part v
    · by_cases huv : u = v
      · subst v
        simp
      · exact ⟨fun _ => (G.prop u v h).resolve_left huv,
          fun _ => (cliques_graph part (read G.val) u v h).resolve_left huv⟩
    · rw [graph_adj_cross _ h]
      simp [read]

private theorem card_edgeChoice (part : V → Fin k) [Finite V] :
    Nat.card (EdgeChoice part) = 2 ^ Nat.card (CrossEdge part) := by
  rw [Nat.card_fun]
  simp

end CrossEdges

/-- The fraction of a finite type satisfying a predicate, with zero for the empty type. -/
noncomputable def fraction (X : Type*) (P : X → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Nat.card X

private theorem fraction_nonneg (X : Type*) (P : X → Prop) : 0 ≤ fraction X P := by
  unfold fraction
  positivity

private theorem fraction_equiv {X Y : Type*} {P : X → Prop} {Q : Y → Prop}
    (e : X ≃ Y) (h : ∀ x, P x ↔ Q (e x)) : fraction X P = fraction Y Q := by
  unfold fraction
  rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv h)]

private theorem fraction_mono {X : Type*} [Finite X] {P Q : X → Prop}
    (h : ∀ x, P x → Q x) : fraction X P ≤ fraction X Q := by
  unfold fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun x : {x // P x} => (⟨x.val, h x.val x.prop⟩ : {x // Q x}))
    (fun _ _ hxy => Subtype.ext (congrArg (fun z : {x // Q x} => z.val) hxy))

private theorem fraction_exists {X I : Type*} [Finite X] [Fintype I] (P : I → X → Prop) :
    fraction X (fun x => ∃ i, P i x) ≤ ∑ i, fraction X (P i) := by
  classical
  unfold fraction
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← Nat.cast_sum]
  exact_mod_cast (calc
    Nat.card {x // ∃ i, P i x} ≤ Nat.card (Σ i, {x // P i x}) :=
      Nat.card_le_card_of_surjective
        (fun z : Σ i, {x // P i x} => ⟨z.2.val, ⟨z.1, z.2.prop⟩⟩)
        (by
          intro ⟨x, i, hi⟩
          exact ⟨⟨i, x, hi⟩, rfl⟩)
    _ = ∑ i, Nat.card {x // P i x} := Nat.card_sigma)

private theorem fraction_compl {X : Type*} [Finite X] [Nonempty X] (P : X → Prop) :
    fraction X (fun x => ¬ P x) = 1 - fraction X P := by
  classical
  have hc := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at hc
  have hp : (0 : ℝ) < Nat.card X := by exact_mod_cast (Nat.card_pos (α := X))
  have hc' : (Nat.card {x // P x} : ℝ) + Nat.card {x // ¬ P x} = Nat.card X := by
    exact_mod_cast hc
  unfold fraction
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, hc', div_self hp.ne']

/-- Restricting uniform binary choices to any injective set of coordinates preserves the
uniform fraction. The complement coordinates are free in every fiber. -/
private theorem fraction_restrict {I E : Type*} [Finite I] [Finite E]
    (e : I ↪ E) (P : (I → Bool) → Prop) :
    fraction (E → Bool) (fun bits => P (bits ∘ e)) = fraction (I → Bool) P := by
  classical
  let R := Set.range e
  let er : I ≃ R := Equiv.ofInjective e e.injective
  let split : (E → Bool) ≃ (I → Bool) × ((Rᶜ : Set E) → Bool) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.piCongrLeft (fun _ => Bool) er.symm) (Equiv.refl _))
  have hsplit (bits : E → Bool) : (split bits).1 = bits ∘ e := by
    funext i
    simp [split, er, Equiv.piCongrLeft_apply]
    rfl
  rw [fraction_equiv split (Q := fun z => P z.1) (fun bits => by rw [hsplit])]
  let U := ((Rᶜ : Set E) → Bool)
  let lifts : {z : (I → Bool) × U // P z.1} ≃ {x // P x} × U :=
    { toFun := fun z => (⟨z.val.1, z.prop⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.prop⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  change (Nat.card {z : (I → Bool) × U // P z.1} : ℝ) / Nat.card ((I → Bool) × U) = _
  have hU : (0 : ℝ) < Nat.card U := by exact_mod_cast (Nat.card_pos (α := U))
  unfold fraction
  rw [Nat.card_congr lifts, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hU.ne']

/-- In each independent row there is one specified pattern. This is the exact fraction
in which every row misses that pattern. -/
private theorem fraction_all_rows_miss {S W : Type*} [Finite S] [Finite W] (pattern : W → Bool) :
    fraction (S × W → Bool) (fun bits => ∀ s, (fun w => bits (s, w)) ≠ pattern) =
      (1 - (2 : ℝ)⁻¹ ^ Nat.card W) ^ Nat.card S := by
  classical
  let := Fintype.ofFinite S
  rw [fraction_equiv (Equiv.curry S W Bool)
    (P := fun bits => ∀ s, (fun w => bits (s, w)) ≠ pattern)
    (Q := fun rows => ∀ s, rows s ≠ pattern) (fun _ => Iff.rfl)]
  unfold fraction
  change (Nat.card {rows : S → W → Bool // ∀ s, rows s ≠ pattern} : ℝ) /
    Nat.card (S → W → Bool) = _
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : S) x => x ≠ pattern)),
    Nat.card_fun, Nat.card_fun, Nat.cast_pow,
    Nat.cast_pow, ← div_pow]
  congr 1
  change fraction (W → Bool) (fun x => ¬ x = pattern) = _
  rw [fraction_compl]
  congr 1
  unfold fraction
  have hc : Nat.card {x : W → Bool // x = pattern} = 1 := by
    let := Fintype.ofFinite (W → Bool)
    simp [Nat.card_eq_fintype_card]
  have hW : Nat.card (W → Bool) = 2 ^ Nat.card W := by rw [Nat.card_fun]; simp
  rw [hc, hW, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, one_div, inv_pow]

/-- A bound that holds in every fiber also holds in the disjoint union of the fibers. -/
private theorem fraction_sigma_le {I : Type*} [Fintype I] {X : I → Type*} [∀ i, Finite (X i)]
    (P : (Σ i, X i) → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, fraction (X i) (fun x => P ⟨i, x⟩) ≤ b) :
    fraction (Σ i, X i) P ≤ b := by
  classical
  let e : {x : (Σ i, X i) // P x} ≃ Σ i, {x : X i // P ⟨i, x⟩} :=
    { toFun := fun x => ⟨x.val.1, x.val.2, x.prop⟩
      invFun := fun x => ⟨⟨x.1, x.2.val⟩, x.2.prop⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  unfold fraction
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_sigma, Nat.cast_sum, Nat.cast_sum]
  apply div_le_of_le_mul₀
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact hb
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    unfold fraction at hi
    by_cases hcard : Nat.card (X i) = 0
    · have : IsEmpty (X i) := by
        by_contra! hn
        exact (Nat.card_pos (α := X i)).ne' hcard
      simp
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hcard)).1 hi

section Probes

variable {V : Type*} {k : ℕ}

abbrev Part (part : V → Fin k) (target : Fin k) := {v // part v = target}

private abbrev Candidate (part : V → Fin k) (target : Fin k) (r : V) :=
  {v // part v = target ∧ v ≠ r}

private abbrev Tested (part : V → Fin k) (target : Fin k) (r : V)
    {m : ℕ} (cops : Fin m → V) :=
  {v // part v ≠ target ∧ (v = r ∨ v ∈ Set.range cops)}

private def testedEdges (part : V → Fin k) (target : Fin k) (r : V)
    {m : ℕ} (cops : Fin m → V) :
    (Candidate part target r × Tested part target r cops) ↪ CrossEdge part where
  toFun sw :=
    ⟨s(sw.1.val, sw.2.val), (crosses_mk _ _ _).2 (fun h => sw.2.prop.1 (h.symm.trans sw.1.prop.1))⟩
  inj' := by
    intro a b hab
    have h := Sym2.eq_iff.mp (congrArg (fun e : CrossEdge part => e.val) hab)
    rcases h with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact (b.2.prop.1 (h.1 ▸ a.1.prop.1)).elim

private theorem card_tested_le (part : V → Fin k) (target : Fin k) (r : V)
    {m : ℕ} (cops : Fin m → V) :
    Nat.card (Tested part target r cops) ≤ m + 1 := by
  classical
  let f : Option (Fin m) → V := fun i => i.elim r cops
  have h : ∀ w : Tested part target r cops, w.val ∈ Set.range f := by
    intro w
    rcases w.prop.2 with h | ⟨i, hi⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some i, hi⟩
  let g : Tested part target r cops → Set.range f := fun w => ⟨w.val, h w⟩
  let _ : Finite (Set.range f) := Finite.of_surjective _ (Set.rangeFactorization_surjective (f := f))
  calc
    _ ≤ Nat.card (Set.range f) :=
      Nat.card_le_card_of_injective g (fun _ _ he => Subtype.ext (congrArg (fun x : Set.range f => x.val) he))
    _ ≤ Nat.card (Option (Fin m)) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem card_part_le (part : V → Fin k) (target : Fin k) (r : V) [Finite V] :
    Nat.card (Part part target) ≤ Nat.card (Candidate part target r) + 1 := by
  classical
  let e := Equiv.sumCompl (fun v : Part part target => v.val ≠ r)
  have h := Nat.card_congr e
  rw [Nat.card_sum] at h
  let first : {v : Part part target // v.val ≠ r} ≃ Candidate part target r :=
    { toFun := fun v => ⟨v.val.val, v.val.prop, v.prop⟩
      invFun := fun v => ⟨⟨v.val, v.prop.1⟩, v.prop.2⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  rw [Nat.card_congr first] at h
  have hlast : Nat.card {v : Part part target // ¬ v.val ≠ r} ≤ Nat.card Unit :=
    Nat.card_le_card_of_injective (fun _ => ())
      (by
        intro a b _
        exact Subtype.ext (Subtype.ext ((not_ne_iff.mp a.prop).trans (not_ne_iff.mp b.prop).symm)))
  have hunit : Nat.card Unit = 1 := by simp
  rw [hunit] at hlast
  omega

/-- The formal game only requires a legal move. The counted event enforces the source's
strict move to a different vertex and all the required nonadjacencies. -/
private theorem singleProbeFailure_le [Finite V] (part : V → Fin k) (target : Fin k) (r : V)
    {m : ℕ} (cops : Fin m → V) (hm : m < k)
    (hout : ∀ i, part (cops i) ≠ target) (hne : ∀ i, cops i ≠ r) :
    fraction (EdgeChoice part) (fun bits =>
      ¬ ∃ s, part s = target ∧ CopExtension.Step (graph part bits) r s ∧
        CopExtension.Safe (graph part bits) cops s) ≤
      (1 - (2 : ℝ)⁻¹ ^ k) ^ (Nat.card (Part part target) - 1) := by
  classical
  let e := testedEdges part target r cops
  let pattern : Tested part target r cops → Bool := fun w => decide (w.val = r)
  have match_gives_move (bits : EdgeChoice part) (s : Candidate part target r)
      (h : (fun w => bits (e (s, w))) = pattern) :
      ∃ v, part v = target ∧ CopExtension.Step (graph part bits) r v ∧
        CopExtension.Safe (graph part bits) cops v := by
    have hpart : part s.val = target := s.prop.1
    have hsne : s.val ≠ r := s.prop.2
    refine ⟨s.val, hpart, Or.inr (Adj.symm ?_), ?_⟩
    · by_cases hr : part r = target
      · exact (cliques_graph part bits s.val r (hpart.trans hr.symm)).resolve_left hsne
      · let w : Tested part target r cops := ⟨r, hr, Or.inl rfl⟩
        apply (graph_adj_cross bits (fun he => hr (he.symm.trans hpart))).2
        change bits (e (s, w)) = true
        simpa [pattern, w] using congrFun h w
    · intro i hi
      have hclasses : part s.val ≠ part (cops i) := fun he => hout i (he.symm.trans hpart)
      rcases hi with heq | hadj
      · exact hclasses (congrArg part heq.symm)
      · let w : Tested part target r cops := ⟨cops i, hout i, Or.inr ⟨i, rfl⟩⟩
        have hb := (graph_adj_cross bits hclasses).1 hadj.symm
        have hfalse : bits (e (s, w)) = false := by
          simpa [pattern, w, hne i] using congrFun h w
        change bits (e (s, w)) = true at hb
        simp [hfalse] at hb
  calc
    _ ≤ fraction (EdgeChoice part) (fun bits => ∀ s, (fun w => bits (e (s, w))) ≠ pattern) :=
      fraction_mono (fun bits h s hs => h (match_gives_move bits s hs))
    _ = (1 - (2 : ℝ)⁻¹ ^ Nat.card (Tested part target r cops)) ^
        Nat.card (Candidate part target r) := by
      rw [← fraction_all_rows_miss pattern, ← fraction_restrict e]
      rfl
    _ ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ Nat.card (Candidate part target r) := by
      have hcard := card_tested_le part target r cops
      apply pow_le_pow_left₀
      · have hp := pow_le_one₀ (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          (n := Nat.card (Tested part target r cops))
        linarith
      · exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (show Nat.card (Tested part target r cops) ≤ k by omega)) _
    _ ≤ _ := by
      have hp := pow_le_one₀ (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (n := k)
      apply pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity))
      have := card_part_le part target r
      omega

private abbrev Probe (n : ℕ) := Σ m : Fin 4, (Fin m.val → Fin n) × Fin n × Fin 4

private def probeFails {n : ℕ} (part : Fin n → Fin 4) (q : Probe n) (bits : EdgeChoice part) : Prop :=
  (∀ i, part (q.2.1 i) ≠ q.2.2.2) ∧ (∀ i, q.2.1 i ≠ q.2.2.1) ∧
    ¬ ∃ s, part s = q.2.2.2 ∧ CopExtension.Step (graph part bits) q.2.2.1 s ∧
      CopExtension.Safe (graph part bits) q.2.1 s

private theorem card_probes_le (n : ℕ) : Nat.card (Probe n) ≤ 16 * (n + 1) ^ 4 := by
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin 4, (4 * (n + 1)^4) := by
      apply Finset.sum_le_sum
      intro m _
      have hp : n ^ m.val ≤ (n + 1)^3 :=
        (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
          (pow_le_pow_right₀ (by omega) (show m.val ≤ 3 by omega))
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      rw [pow_succ]
      calc
        n ^ m.val * (n * 4) ≤ (n + 1)^3 * ((n + 1) * 4) := by
          gcongr
          exact Nat.le_succ n
        _ = _ := by ring
    _ = _ := by simp [Finset.sum_const]; ring

/-- Uniform edge choices within any labelled four-clique partition of minimum size a
have at most this fraction of robber extension failures. -/
private theorem fourPartFailure_le {n a : ℕ} (part : Fin n → Fin 4)
    (hsize : ∀ j, a ≤ Nat.card (Part part j)) :
    fraction (EdgeChoice part) (fun bits => ¬ CopExtension.EscapeInUnoccupiedClass
      (graph part bits) part) ≤ (16 * ((n : ℝ) + 1)^4) * (15 / 16 : ℝ) ^ (a - 1) := by
  classical
  let b := (15 / 16 : ℝ) ^ (a - 1)
  have many (bits : EdgeChoice part) :
      (¬ CopExtension.EscapeInUnoccupiedClass (graph part bits) part) →
        ∃ q, probeFails part q bits := by
    unfold CopExtension.EscapeInUnoccupiedClass
    push Not
    rintro ⟨m, hm, cops, r, j, hout, hne, hfail⟩
    exact ⟨⟨⟨m, hm⟩, cops, r, j⟩, hout, hne, by
      rintro ⟨s, hs, hstep, hsafe⟩
      exact hfail s hs hstep hsafe⟩
  have each (q : Probe n) : fraction (EdgeChoice part) (probeFails part q) ≤ b := by
    by_cases hout : ∀ i, part (q.2.1 i) ≠ q.2.2.2
    · by_cases hne : ∀ i, q.2.1 i ≠ q.2.2.1
      · have hp : probeFails part q = fun bits =>
            ¬ ∃ s, part s = q.2.2.2 ∧ CopExtension.Step (graph part bits) q.2.2.1 s ∧
              CopExtension.Safe (graph part bits) q.2.1 s := by
          funext bits
          simp [probeFails, hout, hne]
        rw [hp]
        refine (singleProbeFailure_le part q.2.2.2 q.2.2.1 q.2.1 q.1.isLt hout hne).trans ?_
        norm_num only [inv_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          show (1 : ℝ) - 16⁻¹ = 15 / 16 by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.sub_le_sub_right (hsize _) 1)
      · have heq : probeFails part q = fun _ => False := by
          funext bits
          simp [probeFails, hne]
        rw [heq]
        have hz : Nat.card {x : EdgeChoice part // False} = 0 := by simp
        simp only [fraction, hz, Nat.cast_zero, zero_div]
        positivity
    · have heq : probeFails part q = fun _ => False := by
        funext bits
        simp [probeFails, hout]
      rw [heq]
      have hz : Nat.card {x : EdgeChoice part // False} = 0 := by simp
      simp only [fraction, hz, Nat.cast_zero, zero_div]
      positivity
  calc
    _ ≤ fraction (EdgeChoice part) (fun bits => ∃ q, probeFails part q bits) := fraction_mono many
    _ ≤ ∑ q, fraction (EdgeChoice part) (probeFails part q) := fraction_exists _
    _ ≤ ∑ _ : Probe n, b := Finset.sum_le_sum (fun q _ => each q)
    _ = (Nat.card (Probe n) : ℝ) * b := by
      simp [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_probes_le n

end Probes

/-- Graphs on the fixed vertex set that admit a partition into at most four cliques. -/
def FourClique {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ part : Fin n → Fin 4, CopExtension.CliqueClasses G part

def StrictlyFewerCops {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ m < G.indepNum, CopExtension.CanForceCapture G m

/-- Either disconnection or a winning cop team smaller than the independence number. -/
def BadFour {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ G.Connected ∨ StrictlyFewerCops G

private theorem indepNum_le_of_cliqueClasses {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {part : V → Fin k} (h : CopExtension.CliqueClasses G part) :
    G.indepNum ≤ k := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hinj : Function.Injective (fun v : (s : Set V) => part v.val) := by
    intro a b heq
    apply Subtype.ext
    by_contra hne
    exact hs.isIndepSet a.prop b.prop hne ((h _ _ heq).resolve_left hne)
  have hcard := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card, hs.card_eq] using hcard

private theorem badFour_of_escape_failure {n : ℕ} {part : Fin n → Fin 4}
    (hpart : Function.Surjective part) (bits : EdgeChoice part) :
    BadFour (graph part bits) →
      ¬ CopExtension.EscapeInUnoccupiedClass (graph part bits) part := by
  intro hbad hext
  obtain ⟨hconn, hnot⟩ :=
    CopExtension.connected_and_no_small_capture _ (by decide : 0 < 4) hpart (cliques_graph part bits) hext
  rcases hbad with hbad | ⟨m, hm, hwin⟩
  · exact hbad hconn
  · exact hnot m (hm.trans_le (indepNum_le_of_cliqueClasses (cliques_graph part bits))) hwin

abbrev Assign (n : ℕ) := Fin n → Fin 4
abbrev Balanced (part : Assign n) := ∀ j, n / 8 ≤ Nat.card (Part part j)
abbrev AnchorMap (n t : ℕ) := Fin 4 → Fin t → Fin n

noncomputable def anchors {n t : ℕ} (part : Assign n)
    (h : ∀ j, t ≤ Nat.card (Part part j)) (j : Fin 4) : Fin t ↪ Part part j := by
  let e := Fintype.equivFin (Part part j)
  exact (Fin.castLEEmb (by simpa [Nat.card_eq_fintype_card] using h j)).trans e.symm.toEmbedding

section Anchors

variable {n t : ℕ} {part : Assign n}
    (anchor : ∀ j, Fin t ↪ Part part j)

abbrev Outsider := {v : Fin n // ∀ j a, v ≠ (anchor j a).val}

abbrev AnchorRow := {vj : Outsider anchor × Fin 4 // part vj.1.val ≠ vj.2}

private def anchorEdges : AnchorRow anchor × Fin t ↪ CrossEdge part where
  toFun x :=
    ⟨s(x.1.val.1.val, (anchor x.1.val.2 x.2).val), (crosses_mk _ _ _).2
      (fun he => x.1.prop (he.trans (anchor _ _).prop))⟩
  inj' := by
    intro x y h
    obtain ⟨hx, hy⟩ | ⟨hx, _⟩ :=
      Sym2.eq_iff.mp (congrArg (fun e : CrossEdge part => e.val) h)
    · have hpart : x.1.val.2 = y.1.val.2 :=
        (anchor _ _).prop.symm.trans ((congrArg part hy).trans (anchor _ _).prop)
      apply Prod.ext
      · exact Subtype.ext (Prod.ext (Subtype.ext hx) hpart)
      · have hy' : (anchor x.1.val.2 x.2).val = (anchor x.1.val.2 y.2).val := by
          exact hy.trans (congrArg (fun j => (anchor j y.2).val) hpart.symm)
        exact (anchor x.1.val.2).injective (Subtype.ext hy')
    · exact (x.1.val.1.prop _ _ hx).elim

def AnchorCertified (bits : EdgeChoice part) : Prop :=
  ∀ v : Outsider anchor, ∀ j, part v.val ≠ j →
    ∃ a, ¬ (graph part bits).Adj v.val (anchor j a).val

set_option maxHeartbeats 700000 in
private theorem anchorFraction :
    (1 - (2 : ℝ)⁻¹ ^ t) ^ (4 * n) ≤
      fraction (EdgeChoice part) (AnchorCertified anchor) := by
  classical
  let e := anchorEdges anchor
  let allTrue : Fin t → Bool := fun _ => true
  have hP (bits : EdgeChoice part) : AnchorCertified anchor bits ↔
      ∀ r, (fun a => bits (e (r, a))) ≠ allTrue := by
    constructor
    · intro h r hr
      obtain ⟨a, ha⟩ := h r.val.1 r.val.2 r.prop
      apply ha
      apply (graph_adj_cross bits (fun he => r.prop (he.trans (anchor _ _).prop))).2
      exact congrFun hr a
    · intro h v j hj
      by_contra hn
      push Not at hn
      apply h ⟨(v, j), hj⟩
      funext a
      exact (graph_adj_cross bits (fun he => hj (he.trans (anchor _ _).prop))).1 (hn a)
  have heq : fraction (EdgeChoice part) (AnchorCertified anchor) =
      (1 - (2 : ℝ)⁻¹ ^ t) ^ Nat.card (AnchorRow anchor) := by
    calc
      _ = fraction (EdgeChoice part) (fun bits => ∀ r,
          (fun a => bits (e (r, a))) ≠ allTrue) :=
        fraction_equiv (Equiv.refl _) hP
      _ = fraction (AnchorRow anchor × Fin t → Bool)
          (fun bits => ∀ r, (fun a => bits (r, a)) ≠ allTrue) :=
        fraction_restrict e (fun bits => ∀ r, (fun a => bits (r, a)) ≠ allTrue)
      _ = _ := by rw [fraction_all_rows_miss allTrue, Nat.card_fin]
  rw [heq]
  have hp : (2 : ℝ)⁻¹ ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply pow_le_pow_of_le_one (by linarith) (sub_le_self _ (by positivity))
  have hcard := Nat.card_le_card_of_injective
    (fun r : AnchorRow anchor => (r.val.1.val, r.val.2))
    (by
      intro a b h
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z : Fin n × Fin 4 => z.1) h)) (congrArg (fun z : Fin n × Fin 4 => z.2) h)))
  simpa [Nat.card_prod, Nat.mul_comm] using hcard

/-- A certificate pins down the assignment from its graph and its labelled anchors. -/
private theorem anchors_determine_part {other : Assign n} (bits : EdgeChoice part)
    (hcert : AnchorCertified anchor bits) (hclique : CopExtension.CliqueClasses (graph part bits) other)
    (hagree : ∀ j a, other (anchor j a).val = j) : other = part := by
  funext v
  by_cases hout : ∀ j a, v ≠ (anchor j a).val
  · by_contra hneq
    obtain ⟨a, hna⟩ := hcert ⟨v, hout⟩ (other v) (Ne.symm hneq)
    exact hna ((hclique v _ (hagree _ _).symm).resolve_left (hout _ _))
  · push Not at hout
    obtain ⟨j, a, rfl⟩ := hout
    exact (hagree j a).trans (anchor j a).prop.symm

end Anchors

private noncomputable def flip (part : Fin n → Fin 4) :
    {uv : Fin n × Fin n // part uv.1 ≠ part uv.2} ≃ CrossEdge part × Bool := by
  classical
  let directed := {uv : Fin n × Fin n // part uv.1 ≠ part uv.2}
  let f : directed → CrossEdge part × Bool := fun uv =>
    (⟨s(uv.val.1, uv.val.2), (crosses_mk _ _ _).2 uv.prop⟩, decide (part uv.val.1 < part uv.val.2))
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have hb := congrArg Prod.snd h
    have hm : s(a.val.1, a.val.2) = s(b.val.1, b.val.2) :=
      congrArg (fun z : CrossEdge part × Bool => z.1.val) h
    rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · change decide (part a.val.1 < part a.val.2) = decide (part b.val.1 < part b.val.2) at hb
      rw [h1, h2] at hb
      obtain hlt | hgt := lt_or_gt_of_ne b.prop
      · simp [hlt, hlt.not_gt] at hb
      · simp [hgt, hgt.not_gt] at hb
  · rintro ⟨e, b⟩
    obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.val
    change s(u, v) = e.val at he
    have hne := (crosses_mk part u v).1 (he.symm ▸ e.prop)
    have heuv : (⟨s(u, v), (crosses_mk part u v).2 hne⟩ : CrossEdge part) = e :=
      Subtype.ext he
    have hevu : (⟨s(v, u), (crosses_mk part v u).2 hne.symm⟩ : CrossEdge part) = e :=
      Subtype.ext ((Sym2.eq_swap).trans he)
    obtain huv | hvu := lt_or_gt_of_ne hne
    · cases b
      · exact ⟨⟨(v, u), hne.symm⟩, Prod.ext hevu (by simp [f, huv.not_gt])⟩
      · exact ⟨⟨(u, v), hne⟩, Prod.ext heuv (by simp [f, huv])⟩
    · cases b
      · exact ⟨⟨(u, v), hne⟩, Prod.ext heuv (by simp [f, hvu.not_gt])⟩
      · exact ⟨⟨(v, u), hne.symm⟩, Prod.ext hevu (by simp [f, hvu])⟩

private theorem cross_count_identity (part : Fin n → Fin 4) :
    Nat.card (CrossEdge part) * 2 + ∑ j, (Nat.card (Part part j))^2 = n^2 := by
  classical
  let equal : Fin n × Fin n → Prop := fun uv => part uv.1 = part uv.2
  let eqPairs : (Σ j, Part part j × Part part j) ≃ {uv // equal uv} :=
    { toFun := fun x => ⟨(x.2.1.val, x.2.2.val), x.2.1.prop.trans x.2.2.prop.symm⟩
      invFun := fun x => ⟨part x.val.1, ⟨x.val.1, rfl⟩, ⟨x.val.2, x.prop.symm⟩⟩
      left_inv := by
        rintro ⟨j, ⟨u, hu⟩, ⟨v, hv⟩⟩
        dsimp
        subst j
        rfl
      right_inv := by intro x; rfl }
  have e := (Equiv.sumCompl (fun uv : Fin n × Fin n => ¬ equal uv))
  have h := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_congr (flip part),
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => not_not)),
    ← Nat.card_congr eqPairs, Nat.card_sigma, Nat.card_prod, Nat.card_prod] at h
  simpa [Nat.card_eq_fintype_card, pow_two, Fintype.card_prod] using h

private theorem sum_part_sizes (part : Fin n → Fin 4) : ∑ j, Nat.card (Part part j) = n := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv part), Nat.card_fin]

private def referencePart (n : ℕ) (v : Fin n) : Fin 4 :=
  ⟨v.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem referenceSize_le (n : ℕ) (j : Fin 4) :
    Nat.card (Part (referencePart n) j) ≤ n / 4 + 1 := by
  let f : Part (referencePart n) j → Fin (n / 4 + 1) := fun v =>
    ⟨v.val.val / 4, by have := v.val.isLt; omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have hdiv : a.val.val / 4 = b.val.val / 4 := congrArg Fin.val h
    have ha : a.val.val % 4 = j.val := congrArg Fin.val a.prop
    have hb : b.val.val % 4 = j.val := congrArg Fin.val b.prop
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

private theorem unbalanced_gap (n : ℕ) (hn : 1024 ≤ n) (part : Fin n → Fin 4)
    (hsmall : ∃ j, Nat.card (Part part j) < n / 8) :
    Nat.card (CrossEdge part) + 4*n ≤ Nat.card (CrossEdge (referencePart n)) := by
  obtain ⟨j, hj⟩ := hsmall
  have hp := cross_count_identity part
  have hr := cross_count_identity (referencePart n)
  have hs := sum_part_sizes part
  have hsR := sum_part_sizes (referencePart n)
  have hs' : (∑ i, (Nat.card (Part part i) : ℝ)) = n := by exact_mod_cast hs
  have p' : (Nat.card (CrossEdge part) : ℝ) * 2 +
      ∑ i, (Nat.card (Part part i) : ℝ)^2 = (n : ℝ)^2 := by exact_mod_cast hp
  have r' : (Nat.card (CrossEdge (referencePart n)) : ℝ) * 2 +
      ∑ i, (Nat.card (Part (referencePart n) i) : ℝ)^2 = (n : ℝ)^2 := by exact_mod_cast hr
  have npos : 0 ≤ (n : ℝ) := by positivity
  have hsmall' : (Nat.card (Part part j) : ℝ) ≤ n / 8 := by
    have hm : 8 * Nat.card (Part part j) ≤ n := by omega
    have hm' : (8 : ℝ) * Nat.card (Part part j) ≤ n := by exact_mod_cast hm
    linarith
  have hdev : (n : ℝ)^2 / 64 ≤ ∑ i, ((Nat.card (Part part i) : ℝ) - n / 4)^2 := by
    calc
      _ ≤ ((Nat.card (Part part j) : ℝ) - n / 4)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)/8 - Nat.card (Part part j) by linarith)
          (show 0 ≤ (3*(n : ℝ))/8 - Nat.card (Part part j) by linarith)]
      _ ≤ _ := Finset.single_le_sum (f := fun i => ((Nat.card (Part part i) : ℝ) - n / 4)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hsum :
      (∑ i, ((Nat.card (Part part i) : ℝ) - n / 4)^2) =
        (∑ i, (Nat.card (Part part i) : ℝ)^2) - (n : ℝ)^2 / 4 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hs']
    ring
  rw [hsum] at hdev
  have href : (∑ i, (Nat.card (Part (referencePart n) i) : ℝ)^2) ≤ (n : ℝ)^2 / 4 + n := by
    have hR (i : Fin 4) : (Nat.card (Part (referencePart n) i) : ℝ) ≤ n / 4 + 1 := by
      have hm : 4 * Nat.card (Part (referencePart n) i) ≤ n + 4 := by
        have := referenceSize_le n i
        omega
      have hm' : (4 : ℝ) * Nat.card (Part (referencePart n) i) ≤ n + 4 := by exact_mod_cast hm
      linarith
    calc
      _ ≤ ∑ i, (Nat.card (Part (referencePart n) i) : ℝ) * (n / 4 + 1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (hR i) (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, show (∑ i, (Nat.card (Part (referencePart n) i) : ℝ)) = n by
          exact_mod_cast hsR]
        ring
  have hn' : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hnprod := mul_nonneg npos (show 0 ≤ (n : ℝ) - 1024 by linarith)
  exact_mod_cast (show (Nat.card (CrossEdge part) : ℝ) + 4 * n ≤
    Nat.card (CrossEdge (referencePart n)) by nlinarith)

-- A graph may be represented by several partition and edge-choice pairs.
abbrev PartitionPairs (n : ℕ) := Σ part : Fin n → Fin 4, EdgeChoice part

private theorem unbalanced_pairs_bound (n : ℕ) (hn : 1024 ≤ n) :
    fraction (PartitionPairs n) (fun p => ∃ j, Nat.card (Part p.1 j) < n / 8) ≤
      (1 / 4 : ℝ)^n := by
  classical
  let Q : PartitionPairs n → Prop := fun p => ∃ j, Nat.card (Part p.1 j) < n / 8
  let U := {part : Fin n → Fin 4 // ∃ j, Nat.card (Part part j) < n / 8}
  let e : {p : PartitionPairs n // Q p} ≃ Σ part : U, EdgeChoice part.val :=
    { toFun := fun p => ⟨⟨p.val.1, p.prop⟩, p.val.2⟩
      invFun := fun p => ⟨⟨p.1.val, p.2⟩, p.1.prop⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  let M := Nat.card (CrossEdge (referencePart n))
  have hU : Nat.card U ≤ 4^n := by
    simpa only [Nat.card_fun, Nat.card_fin] using (Nat.card_le_card_of_injective
      (Subtype.val : U → Fin n → Fin 4) Subtype.val_injective)
  have href : 2^M ≤ Nat.card (PartitionPairs n) := by
    rw [← card_edgeChoice (referencePart n)]
    exact Nat.card_le_card_of_injective (Sigma.mk (referencePart n)) (by
      intro a b he
      cases he
      rfl)
  have hcnt : Nat.card {p : PartitionPairs n // Q p} * 2^(4*n) ≤ 4^n * 2^M := by
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
    calc
      _ ≤ ∑ _ : U, (2^M : ℕ) := by
        apply Finset.sum_le_sum
        intro p _
        rw [card_edgeChoice, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (unbalanced_gap n hn p.val p.prop)
      _ = Nat.card U * 2^M := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hU
  have hcnt' : (Nat.card {p : PartitionPairs n // Q p} : ℝ) * (2:ℝ)^(4*n) ≤
      (4:ℝ)^n * (2:ℝ)^M := by exact_mod_cast hcnt
  have href' : (2:ℝ)^M ≤ Nat.card (PartitionPairs n) := by exact_mod_cast href
  change fraction (PartitionPairs n) Q ≤ _
  unfold fraction
  have hpos : (0:ℝ) < Nat.card (PartitionPairs n) := (by positivity : 0 < (2:ℝ)^M).trans_le href'
  apply (div_le_iff₀ hpos).2
  have hpow : (2 : ℝ) ^ (4*n) * (1 / 4 : ℝ)^n = 4^n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  apply le_of_mul_le_mul_left (a := (2:ℝ)^(4*n)) _ (by positivity)
  calc
    _ ≤ (4:ℝ)^n * (2:ℝ)^M := by simpa only [mul_comm] using hcnt'
    _ ≤ (4:ℝ)^n * Nat.card (PartitionPairs n) := by gcongr
    _ = _ := by rw [← mul_assoc, hpow]

private abbrev BalancedPair (n : ℕ) := Σ p : {p : Assign n // Balanced p}, EdgeChoice p.val

private def pairGraph {n : ℕ} (p : PartitionPairs n) :
    {G : SimpleGraph (Fin n) // FourClique G} :=
  ⟨graph p.1 p.2, ⟨p.1, cliques_graph p.1 p.2⟩⟩

private theorem pairGraph_surjective (n : ℕ) : Function.Surjective (@pairGraph n) := by
  intro G
  obtain ⟨p, hp⟩ := G.prop
  obtain ⟨bits, he⟩ := (graphEquiv p).surjective ⟨G.val, hp⟩
  exact ⟨⟨p, bits⟩, Subtype.ext (congrArg (fun H : {G : SimpleGraph (Fin n) // CopExtension.CliqueClasses G p} => H.val) he)⟩

private theorem balancedPair_fraction (n : ℕ) (hn : 1024 ≤ n) :
    (Nat.card (PartitionPairs n) : ℝ) / 2 ≤ Nat.card (BalancedPair n) := by
  classical
  let P : PartitionPairs n → Prop := fun x => Balanced x.1
  let e : {x // P x} ≃ BalancedPair n :=
    { toFun := fun x => ⟨⟨x.val.1, x.prop⟩, x.val.2⟩
      invFun := fun x => ⟨⟨x.1.val, x.2⟩, x.1.prop⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hnot : ∀ p, ¬ P p ↔ ∃ j, Nat.card (Part p.1 j) < n / 8 := by
    intro p
    simp only [P, Balanced, not_forall, not_le]
  have h := unbalanced_pairs_bound n hn
  rw [← fraction_equiv (P := fun p => ¬ P p) (Equiv.refl _) hnot, fraction_compl] at h
  have hsmall : (1 / 4 : ℝ)^n ≤ 1/2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ n by omega)).trans (by norm_num)
  have hf : (1 / 2 : ℝ) ≤ fraction (PartitionPairs n) P := by linarith
  have hpos : (0 : ℝ) < Nat.card (PartitionPairs n) := by
    exact_mod_cast (Nat.card_pos (α := PartitionPairs n))
  rw [fraction, Nat.card_congr e] at hf
  linarith [(le_div_iff₀ hpos).1 hf]

private noncomputable def selectedAnchors {n : ℕ} (hn : 1024 ≤ n) (p : {p : Assign n // Balanced p}) :
    ∀ j, Fin 20 ↪ Part p.val j :=
  anchors p.val (fun j => (show 20 ≤ n / 8 by omega).trans (p.prop j))

private def Certified {n : ℕ} (hn : 1024 ≤ n) (p : BalancedPair n) : Prop :=
  AnchorCertified (selectedAnchors hn p.1) p.2

/-- The graph together with the ordered anchors determines the certified pair. -/
private theorem card_certified_le (n : ℕ) (hn : 1024 ≤ n) :
    Nat.card {p : BalancedPair n // Certified hn p} ≤
      Nat.card {G : SimpleGraph (Fin n) // FourClique G} * n^80 := by
  classical
  let C := {p : BalancedPair n // Certified hn p}
  let f : C → {G : SimpleGraph (Fin n) // FourClique G} × AnchorMap n 20 :=
    fun x => (pairGraph ⟨x.val.1.val, x.val.2⟩,
      fun j a => (selectedAnchors hn x.val.1 j a).val)
  have hinj : Function.Injective f := by
    intro a b hab
    have hG : graph a.val.1.val a.val.2 = graph b.val.1.val b.val.2 :=
      congrArg (fun x => x.1.val) hab
    have hanchors (j : Fin 4) (i : Fin 20) :
        (selectedAnchors hn a.val.1 j i).val = (selectedAnchors hn b.val.1 j i).val :=
      congrFun (congrFun (congrArg Prod.snd hab) j) i
    have hclique : CopExtension.CliqueClasses (graph a.val.1.val a.val.2) b.val.1.val :=
      hG ▸ cliques_graph b.val.1.val b.val.2
    have hpart : b.val.1.val = a.val.1.val :=
      anchors_determine_part (selectedAnchors hn a.val.1) a.val.2 a.prop hclique
        (fun j i => (congrArg b.val.1.val (hanchors j i)).trans (selectedAnchors hn b.val.1 j i).prop)
    apply Subtype.ext
    have hapart : b.val.1 = a.val.1 := Subtype.ext hpart
    obtain ⟨⟨a, x⟩, ax⟩ := a
    obtain ⟨⟨b, y⟩, byy⟩ := b
    dsimp only at hapart hG ⊢
    subst b
    have hxy : x = y := (graphEquiv a.val).injective (Subtype.ext hG)
    subst y
    rfl
  have h := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_prod, Nat.card_fun, ← pow_mul] using h

/-- The anchor certificate costs at most the stated geometric loss among balanced pairs. -/
private theorem card_certified_lower (n : ℕ) (hn : 1024 ≤ n) :
    (1023 / 1024 : ℝ)^n * ((Nat.card (PartitionPairs n) : ℝ) / 2) ≤
      Nat.card {p : BalancedPair n // Certified hn p} := by
  classical
  let q := (1023 / 1024 : ℝ) ^ n
  have hq : 0 ≤ q := by positivity
  have hq₁ : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnP : Nonempty (BalancedPair n) := by
    by_contra! he
    have h := balancedPair_fraction n hn
    have hpos : (0 : ℝ) < Nat.card (PartitionPairs n) := by
      exact_mod_cast (Nat.card_pos (α := PartitionPairs n))
    rw [Nat.card_eq_zero.mpr (Or.inl he)] at h
    exact (div_pos hpos (show (0 : ℝ) < 2 by norm_num)).not_ge (by simpa using h)
  have hcert (p : {p : Assign n // Balanced p}) :
      q ≤ fraction (EdgeChoice p.val) (fun bits => Certified hn ⟨p, bits⟩) := by
    change q ≤ fraction (EdgeChoice p.val) (AnchorCertified (selectedAnchors hn p))
    apply le_trans _ (anchorFraction _)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcompl := fraction_sigma_le (fun p : BalancedPair n => ¬ Certified hn p)
    (sub_nonneg.mpr hq₁) (fun p => by
      rw [fraction_compl]
      linarith [hcert p])
  rw [fraction_compl] at hcompl
  have hcert' : q ≤ fraction (BalancedPair n) (Certified hn) := by linarith
  have hpos : (0 : ℝ) < Nat.card (BalancedPair n) := by
    exact_mod_cast (Nat.card_pos (α := BalancedPair n))
  calc
    _ ≤ q * Nat.card (BalancedPair n) :=
      mul_le_mul_of_nonneg_left (balancedPair_fraction n hn) hq
    _ ≤ _ := (le_div_iff₀ hpos).1 hcert'

private noncomputable def robberError (n : ℕ) : ℝ :=
  16 * ((n : ℝ) + 1)^4 * (15 / 16 : ℝ) ^ (n / 8 - 1)

private theorem bad_pairs_bound (n : ℕ) (hn : 1024 ≤ n) :
    fraction (PartitionPairs n) (fun p => BadFour (pairGraph p).val) ≤
      (1/4 : ℝ)^n + robberError n := by
  classical
  let P : Bool → PartitionPairs n → Prop := fun b p =>
    if b then ∃ j, Nat.card (Part p.1 j) < n/8
    else Balanced p.1 ∧ ¬ CopExtension.EscapeInUnoccupiedClass (graph p.1 p.2) p.1
  have hext : fraction (PartitionPairs n) (P false) ≤ robberError n := by
    apply fraction_sigma_le _ (by unfold robberError; positivity)
    intro part
    by_cases hp : Balanced part
    · have hPred : (fun x : EdgeChoice part => P false ⟨part, x⟩) =
          (fun bits => ¬ CopExtension.EscapeInUnoccupiedClass (graph part bits) part) := by
        funext bits
        apply propext
        exact and_iff_right hp
      rw [hPred]
      exact fourPartFailure_le part hp
    · have hempty : IsEmpty {x : EdgeChoice part // P false ⟨part, x⟩} :=
        ⟨fun x => hp (by simpa only [P, Bool.false_eq_true, ↓reduceIte] using x.prop.1)⟩
      have hr : 0 ≤ robberError n := by unfold robberError; positivity
      unfold fraction
      simpa using hr
  have hsmall : fraction (PartitionPairs n) (P true) ≤ (1/4 : ℝ)^n :=
    unbalanced_pairs_bound n hn
  calc
    _ ≤ fraction (PartitionPairs n) (fun p => ∃ b, P b p) := by
      apply fraction_mono
      intro p hb
      by_cases hp : Balanced p.1
      · refine ⟨false, hp, badFour_of_escape_failure ?_ p.2 hb⟩
        intro j
        have hpos : 0 < Nat.card (Part p.1 j) :=
          (show 0 < n / 8 by omega).trans_le (hp j)
        have hne := Nat.card_pos_iff.mp hpos
        obtain ⟨v⟩ := hne.1
        exact ⟨v.val, v.prop⟩
      · exact ⟨true, by simpa only [P, ite_true, Balanced, not_forall,
          not_le] using hp⟩
    _ ≤ ∑ b, fraction (PartitionPairs n) (P b) := fraction_exists P
    _ ≤ _ := by simpa [add_comm] using add_le_add hsmall hext

private theorem bad_graph_bound (n : ℕ) (hn : 1024 ≤ n) :
    fraction {G : SimpleGraph (Fin n) // FourClique G} (fun G => BadFour G.val) ≤
      2 * (n : ℝ)^80 * (((1/4 : ℝ)^n + robberError n) / (1023/1024 : ℝ)^n) := by
  classical
  let Graphs := {G : SimpleGraph (Fin n) // FourClique G}
  let B := {G : Graphs // BadFour G.val}
  let A := {p : PartitionPairs n // BadFour (pairGraph p).val}
  let C := {p : BalancedPair n // Certified hn p}
  let q := (1023/1024 : ℝ)^n
  let err := (1/4 : ℝ)^n + robberError n
  have hq : 0 < q := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hGpos : (0 : ℝ) < Nat.card Graphs := by
    have : Nonempty Graphs := ⟨pairGraph ⟨fun _ => 0, fun _ => false⟩⟩
    exact_mod_cast (Nat.card_pos (α := Graphs))
  have hPpos : (0 : ℝ) < Nat.card (PartitionPairs n) := by
    exact_mod_cast (Nat.card_pos (α := PartitionPairs n))
  have hbad : (Nat.card B : ℝ) ≤ Nat.card A := by
    exact_mod_cast (Nat.card_le_card_of_surjective
      (fun a : A => (⟨pairGraph a.val, a.prop⟩ : B)) (by
        intro b
        obtain ⟨p, hp⟩ := pairGraph_surjective n b.val
        exact ⟨⟨p, hp.symm ▸ b.prop⟩, Subtype.ext hp⟩))
  have hbadle : (Nat.card A : ℝ) ≤ err * Nat.card (PartitionPairs n) :=
    (div_le_iff₀ hPpos).1 (bad_pairs_bound n hn)
  have hcle : (Nat.card C : ℝ) ≤ Nat.card Graphs * (n : ℝ)^80 := by
    exact_mod_cast card_certified_le n hn
  have hclower : q * ((Nat.card (PartitionPairs n) : ℝ) / 2) ≤ Nat.card C :=
    card_certified_lower n hn
  have hPoverG : (Nat.card (PartitionPairs n) : ℝ) / Nat.card Graphs ≤
      2 * (n : ℝ)^80 / q := by
    apply (div_le_iff₀ hGpos).2
    have h : (Nat.card (PartitionPairs n) : ℝ) * q ≤
        2 * ((Nat.card Graphs : ℝ) * (n : ℝ)^80) := by linarith [hclower.trans hcle]
    calc
      _ ≤ (2 * (Nat.card Graphs : ℝ) * (n : ℝ)^80) / q := by
        apply (le_div_iff₀ hq).2
        simpa only [mul_assoc] using h
      _ = _ := by ring
  have herr : 0 ≤ err := by unfold err robberError; positivity
  change (Nat.card B : ℝ) / Nat.card Graphs ≤ 2 * (n : ℝ)^80 * (err / q)
  calc
    _ ≤ (err * Nat.card (PartitionPairs n)) / Nat.card Graphs :=
      div_le_div_of_nonneg_right (hbad.trans hbadle) hGpos.le
    _ ≤ err * (2 * (n : ℝ)^80 / q) := by rw [mul_div_assoc]; gcongr
    _ = _ := by ring

private theorem errors_tendsto :
    Tendsto (fun n : ℕ => 2 * (n : ℝ)^80 *
      (((1/4 : ℝ)^n + robberError n) / (1023/1024 : ℝ)^n)) atTop (𝓝 0) := by
  let b : ℝ := 255/256
  let q : ℝ := 1023/1024
  have hb : 0 < b := by norm_num [b]
  have hq : 0 < q := by norm_num [q]
  have hgeom : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^84 * (b/q)^n) atTop (𝓝 0) := by
    have hr : 0 < b/q := div_pos hb hq
    have hlt : b/q < 1 := by norm_num [b, q]
    have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 84 hr.le hlt).comp
      (tendsto_add_atTop_nat 1)).const_mul (b/q)⁻¹
    convert h using 1
    · funext n
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ' (b/q)]
      calc
        _ = ((b / q)⁻¹ * (b / q)) * ((n : ℝ) + 1)^84 * (b / q)^n := by
          rw [inv_mul_cancel₀ hr.ne', one_mul]
        _ = _ := by ac_rfl
    · simp
  let K : ℝ := 2 * (1 + 16 / b^15)
  apply squeeze_zero (fun n => by unfold robberError; positivity) _ (by simpa using hgeom.const_mul K)
  intro n
  have hpow : (15 / 16 : ℝ) ^ (n/8-1) ≤ b^n / b^15 := by
    apply (le_div_iff₀ (pow_pos hb _)).2
    calc
      _ ≤ (b^8) ^ (n/8-1) * b^15 := by
        have hbase : (15/16 : ℝ) ≤ b^8 := by norm_num [b]
        gcongr
      _ = b ^ (8*(n/8-1)+15) := by rw [pow_add, pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one hb.le (by norm_num [b]) (by omega)
  have hfirst : (1/4 : ℝ)^n ≤ b^n := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [b]) _
  have hN : (n : ℝ)^80 ≤ ((n : ℝ) + 1)^80 := by gcongr; linarith
  have hN4 : (1 : ℝ) ≤ ((n : ℝ) + 1)^4 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  change 2 * (n : ℝ)^80 * (((1/4 : ℝ)^n + robberError n) / q^n) ≤
    K * (((n : ℝ) + 1)^84 * (b/q)^n)
  unfold robberError
  calc
    _ ≤ 2 * ((n : ℝ)+1)^80 * ((b^n + 16 * ((n : ℝ)+1)^4 * (b^n / b^15)) / q^n) := by
      gcongr
    _ ≤ 2 * ((n : ℝ)+1)^80 *
        ((((n : ℝ)+1)^4 * b^n + 16 * ((n : ℝ)+1)^4 * (b^n / b^15)) / q^n) := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) hN4
    _ = _ := by
      rw [show (b/q)^n = b^n / q^n from div_pow b q n, show ((n : ℝ)+1)^84 = ((n : ℝ)+1)^80 * ((n : ℝ)+1)^4 by
        rw [← pow_add]]
      unfold K
      have algebra (p r x y z : ℝ) :
          2 * p * ((r * x + 16 * r * (x / y)) / z) =
          (2 * (1 + 16 / y)) * ((p * r) * (x / z)) := by ring
      exact algebra (((n : ℝ)+1)^80) (((n : ℝ)+1)^4) (b^n) (b^15) (q^n)

/-- The exceptional fraction over distinct labeled graphs admitting a four-clique partition
tends to zero. Empty parts are allowed. -/
theorem typical_four :
    Tendsto (fun n : ℕ => fraction {G : SimpleGraph (Fin n) // FourClique G}
      (fun G => BadFour G.val)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => fraction_nonneg _ _) _ errors_tendsto
  filter_upwards [eventually_ge_atTop 1024] with n hn using bad_graph_bound n hn

end ClowZaguia
