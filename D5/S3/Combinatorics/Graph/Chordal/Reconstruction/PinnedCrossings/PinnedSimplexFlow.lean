/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedSimplexFlow
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Balanced flows on orthogonal-simplex trees. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedSimplexCertificates
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Omega original.

# Averaged dual flows on orthogonal simplex trees

Every full label contributes one spoke at each level and one fresh edge at
each ordered pair of levels. Their average is a skew matrix of continuous
linear functionals. Summing over the free coordinates of a prefix kills
every coefficient beyond that prefix. The remaining divergence is exactly
the coefficient balance equation.

Rational coefficient certificates therefore give supported matrices with
zero fresh divergence, the specified pairing and the specified mass bound.
-/

noncomputable section
open scoped BigOperators InnerProductSpace
open SimpleGraph.ChordalResidualExtension (Skew)

namespace SimpleGraph.PinnedSimplex

variable {h : ℕ} {m : Fin h → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

variable (F : Frame m E)

/-- Each simplex has exactly zero sum. -/
theorem sum_vector (hm : ∀ r, 0 < m r) (r : Fin h) :
    ∑ i, F.vector r i = 0 := by
  classical
  have hmr : (m r : ℝ) ≠ 0 := by exact_mod_cast (hm r).ne'
  have hinner (j : Fin (m r)) : ⟪∑ i, F.vector r i, F.vector r j⟫_ℝ = 0 := by
    simp only [sum_inner, F.gram, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmr]
    ring
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sum]
  simp_rw [hinner]
  simp

/-- Site evaluation commutes with a finite coefficient sum. -/
theorem site_sum {K : Type*} [Fintype K] (a : K → Row h) (x : Label m) :
    F.site (∑ k, a k) x = ∑ k, F.site (a k) x := by
  classical
  simp only [site, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem site_if (P : Prop) [Decidable P] (a : Row h) (x : Label m) :
    F.site (if P then a else 0) x = if P then F.site a x else 0 := by
  by_cases hp : P <;> simp [hp, site]

/-- In a prefix fiber, every later simplex coordinate has zero sum. -/
theorem prefix_vector_sum (hm : ∀ r, 0 < m r) (p : Fresh m) (r : Fin h)
    (hpr : p.1 ≤ r) :
    (∑ x : Label m, if p = freshAt m p.1 x then F.vector r (x r) else 0) = 0 := by
  classical
  let e := Equiv.piSplitAt r (fun k : Fin h => Fin (m k))
  have heval (i : Fin (m r)) (y : (k : {k : Fin h // k ≠ r}) → Fin (m k.val)) :
      (e.symm (i, y)) r = i := by
    simp [e, Equiv.piSplitAt]
  have hpref (i j : Fin (m r))
      (y : (k : {k : Fin h // k ≠ r}) → Fin (m k.val)) :
      freshAt m p.1 (e.symm (i, y)) = freshAt m p.1 (e.symm (j, y)) := by
    apply congrArg (Sigma.mk p.1)
    funext k
    have hne : k.val ≠ r := by
      intro he
      have hk := k.property
      rw [he] at hk
      exact (not_lt_of_ge hpr) hk
    simp [e, Equiv.piSplitAt, hne]
  rw [← e.symm.sum_comp
    (fun x : Label m => if p = freshAt m p.1 x then F.vector r (x r) else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  have hind (i : Fin (m r)) :
      freshAt m p.1 (e.symm (i, y)) =
        freshAt m p.1 (e.symm (⟨0, hm r⟩, y)) := hpref i ⟨0, hm r⟩ y
  simp_rw [heval, hind]
  by_cases hp : p = freshAt m p.1 (e.symm (⟨0, hm r⟩, y))
  · simp only [ite_eq_left hp, F.sum_vector hm r]
  · simp only [ite_eq_right hp, Finset.sum_const_zero]

/-- A row with zero prefix coefficients averages to zero on that prefix fiber. -/
theorem prefix_site_sum (hm : ∀ r, 0 < m r) (p : Fresh m) (a : Row h)
    (ha : ∀ r, r < p.1 → a r = 0) :
    (∑ x : Label m, if p = freshAt m p.1 x then F.site a x else 0) = 0 := by
  classical
  have hi (x : Label m) :
      (if p = freshAt m p.1 x then F.site a x else 0) =
        ∑ r, a r • (if p = freshAt m p.1 x then F.vector r (x r) else 0) := by
    by_cases hp : p = freshAt m p.1 x
    · simp only [ite_eq_left hp, site]
    · simp only [ite_eq_right hp, smul_zero, Finset.sum_const_zero]
  simp_rw [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [← Finset.smul_sum]
  by_cases hpr : p.1 ≤ r
  · rw [F.prefix_vector_sum hm p r hpr, smul_zero]
  · rw [ha r (lt_of_not_ge hpr), zero_smul]

end Frame

/-- The coefficient row of fresh divergence at one level. -/
def balanceRow (b : Fin h → Row h) (f : Fin h → Fin h → Row h) (s : Fin h) : Row h :=
  (∑ t, if s < t then f s t else 0) -
    (∑ u, if u < s then f u s else 0) - b s

theorem balance_row_prefix {b : Fin h → Row h} {f : Fin h → Fin h → Row h}
    (hb : ∀ s r, r < s → b s r =
      (∑ t, if s < t then f s t r else 0) - ∑ u, if u < s then f u s r else 0)
    (s r : Fin h) (hrs : r < s) : balanceRow b f s r = 0 := by
  have he (P : Prop) [Decidable P] (c : Row h) :
      (if P then c else 0) r = if P then c r else 0 := by
    split_ifs <;> rfl
  simp only [balanceRow, Pi.sub_apply, Finset.sum_apply, he, hb s r hrs, sub_self]

private theorem sum_prefix_level {Y : Type*} [AddCommMonoid Y]
    (p : Fresh m) (x : Label m) (a : Fin h → Y) :
    (∑ s, if p = freshAt m s x then a s else 0) =
      if p = freshAt m p.1 x then a p.1 else 0 := by
  classical
  have he (s : Fin h) :
      (if p = freshAt m s x then a s else 0) =
        if s = p.1 then (if p = freshAt m p.1 x then a s else 0) else 0 := by
    by_cases hs : s = p.1
    · subst s
      rw [ite_eq_left rfl]
    · have hn : p ≠ freshAt m s x := fun h => hs (congrArg Sigma.fst h).symm
      rw [ite_eq_right hn, ite_eq_right hs]
  calc
    _ = ∑ s, if s = p.1 then (if p = freshAt m p.1 x then a s else 0) else 0 :=
      Finset.sum_congr rfl fun s _ => he s
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_prefix_out {Y : Type*} [AddCommMonoid Y]
    (p : Fresh m) (x : Label m) (a : Fin h → Fin h → Y) :
    (∑ s, ∑ t, if p = freshAt m s x then a s t else 0) =
      if p = freshAt m p.1 x then ∑ t, a p.1 t else 0 := by
  classical
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sum_prefix_level p x (fun s => ∑ t, a s t)

private theorem sum_prefix_in {Y : Type*} [AddCommMonoid Y]
    (p : Fresh m) (x : Label m) (a : Fin h → Fin h → Y) :
    (∑ s, ∑ t, if p = freshAt m t x then a s t else 0) =
      if p = freshAt m p.1 x then ∑ s, a s p.1 else 0 := by
  rw [Finset.sum_comm]
  exact sum_prefix_out p x (fun t s => a s t)

/-- Spoke occurrences and all ordered fresh-level pairs, repeated over full labels. -/
abbrev FlowIndex (m : Fin h → ℕ) := Label m × (Fin h ⊕ (Fin h × Fin h))

def flowTail (e : FlowIndex m) : Vertex m :=
  match e.2 with
  | .inl _ => .inl e.1
  | .inr st => .inr (freshAt m st.1 e.1)

def flowHead (e : FlowIndex m) : Vertex m :=
  match e.2 with
  | .inl s => .inr (freshAt m s e.1)
  | .inr st => .inr (freshAt m st.2 e.1)

namespace Frame

variable (F : Frame m E)

def flowVector (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (e : FlowIndex m) : E :=
  match e.2 with
  | .inl s => F.site (b s) e.1
  | .inr st => if st.1 < st.2 then F.site (f st.1 st.2) e.1 else 0

private theorem flow_vector_fiber (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (p : Fresh m) (x : Label m) :
    (∑ k : Fin h ⊕ (Fin h × Fin h),
      ((if (Sum.inr p : Vertex m) = flowTail (x, k) then
          F.flowVector b f (x, k) else 0) -
        (if (Sum.inr p : Vertex m) = flowHead (x, k) then
          F.flowVector b f (x, k) else 0))) =
      if p = freshAt m p.1 x then F.site (balanceRow b f p.1) x else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  have hsp :
      (∑ s : Fin h,
        ((if (Sum.inr p : Vertex m) = flowTail (x, Sum.inl s) then
            F.flowVector b f (x, Sum.inl s) else 0) -
          (if (Sum.inr p : Vertex m) = flowHead (x, Sum.inl s) then
            F.flowVector b f (x, Sum.inl s) else 0))) =
        -(if p = freshAt m p.1 x then F.site (b p.1) x else 0) := by
    simp only [flowTail, flowHead, flowVector, Sum.inr_ne_inl, ite_false,
      Sum.inr.injEq, zero_sub, Finset.sum_neg_distrib]
    rw [sum_prefix_level]
  have hfr :
      (∑ st : Fin h × Fin h,
        ((if (Sum.inr p : Vertex m) = flowTail (x, Sum.inr st) then
            F.flowVector b f (x, Sum.inr st) else 0) -
          (if (Sum.inr p : Vertex m) = flowHead (x, Sum.inr st) then
            F.flowVector b f (x, Sum.inr st) else 0))) =
        if p = freshAt m p.1 x then
          (∑ t, if p.1 < t then F.site (f p.1 t) x else 0) -
            (∑ s, if s < p.1 then F.site (f s p.1) x else 0) else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [flowTail, flowHead, flowVector, Sum.inr.injEq,
      Finset.sum_sub_distrib]
    rw [sum_prefix_out p x (fun s t => if s < t then F.site (f s t) x else 0),
      sum_prefix_in p x (fun s t => if s < t then F.site (f s t) x else 0)]
    split_ifs <;> simp
  rw [hsp, hfr]
  by_cases hp : p = freshAt m p.1 x
  · simp only [ite_eq_left hp, balanceRow, F.site_sub, F.site_sum, F.site_if]
    abel
  · simp only [ite_eq_right hp, neg_zero, add_zero]

/-- Prefix balance of coefficients implies exact fresh balance of occurrences. -/
theorem flow_vector_balance (hm : ∀ r, 0 < m r)
    {b : Fin h → Row h} {f : Fin h → Fin h → Row h}
    (hb : ∀ s r, r < s → b s r =
      (∑ t, if s < t then f s t r else 0) - ∑ u, if u < s then f u s r else 0)
    (p : Fresh m) :
    (∑ e : FlowIndex m,
      ((if (Sum.inr p : Vertex m) = flowTail e then F.flowVector b f e else 0) -
        (if (Sum.inr p : Vertex m) = flowHead e then F.flowVector b f e else 0))) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [F.flow_vector_fiber]
  exact F.prefix_site_sum hm p (balanceRow b f p.1)
    (fun r hr => balance_row_prefix hb p.1 r hr)

def occurrenceDual (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (e : FlowIndex m) : PinnedFlow.Dual E :=
  InnerProductSpace.toDualMap ℝ E (F.flowVector b f e)

def rawFlow (b : Fin h → Row h) (f : Fin h → Fin h → Row h) :
    Vertex m → Vertex m → PinnedFlow.Dual E :=
  PinnedFlow.ofOccurrences flowTail flowHead (F.occurrenceDual b f)

def averagedFlow (b : Fin h → Row h) (f : Fin h → Fin h → Row h) :
    Vertex m → Vertex m → PinnedFlow.Dual E :=
  (Fintype.card (Label m) : ℝ)⁻¹ • F.rawFlow b f

theorem averaged_flow_skew (b : Fin h → Row h) (f : Fin h → Fin h → Row h) :
    Skew (F.averagedFlow b f) := by
  intro u v
  have hh := PinnedFlow.ofOccurrences_skew flowTail flowHead (F.occurrenceDual b f) u v
  simp only [averagedFlow, Pi.smul_apply, rawFlow, hh, smul_neg]

theorem averaged_flow_supported (b : Fin h → Row h) (f : Fin h → Fin h → Row h) :
    PinnedFlow.Supported (graph m) (F.averagedFlow b f) := by
  classical
  have hh : PinnedFlow.Supported (graph m) (F.rawFlow b f) := by
    apply PinnedFlow.ofOccurrences_supported
    rintro ⟨x, k⟩ hk
    cases k with
    | inl s =>
      exact ⟨Sum.inl_ne_inr, extends_freshAt m s x⟩
    | inr st =>
      rcases st with ⟨s, t⟩
      by_cases hst : s < t
      · refine ⟨?_, Or.inl ⟨hst, fun _ _ _ => rfl⟩⟩
        intro he
        have he' := Sum.inr_injective he
        exact hst.ne (congrArg Sigma.fst he')
      · exact False.elim (hk (by simp [occurrenceDual, flowVector, hst]))
  intro u v huv
  simp only [averagedFlow, Pi.smul_apply, hh u v huv, smul_zero]

theorem averaged_flow_old_zero (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (x y : Label m) : F.averagedFlow b f (.inl x) (.inl y) = 0 := by
  classical
  have hz : F.rawFlow b f (.inl x) (.inl y) = 0 := by
    unfold rawFlow PinnedFlow.ofOccurrences
    apply Finset.sum_eq_zero
    rintro ⟨z, k⟩ _
    cases k <;> simp [PinnedFlow.elementary, flowTail, flowHead]
  simp only [averagedFlow, Pi.smul_apply, hz, smul_zero]

theorem averaged_flow_fresh_zero (hm : ∀ r, 0 < m r)
    {b : Fin h → Row h} {f : Fin h → Fin h → Row h}
    (hb : ∀ s r, r < s → b s r =
      (∑ t, if s < t then f s t r else 0) - ∑ u, if u < s then f u s r else 0)
    (p : Fresh m) : PinnedFlow.divergence (F.averagedFlow b f) (.inr p) = 0 := by
  classical
  have hraw : PinnedFlow.divergence (F.rawFlow b f) (.inr p) = 0 := by
    rw [rawFlow, PinnedFlow.ofOccurrences_divergence]
    have he :
        (∑ e : FlowIndex m,
          ((if (Sum.inr p : Vertex m) = flowTail e then F.occurrenceDual b f e else 0) -
            (if (Sum.inr p : Vertex m) = flowHead e then F.occurrenceDual b f e else 0))) =
          InnerProductSpace.toDualMap ℝ E
            (∑ e : FlowIndex m,
              ((if (Sum.inr p : Vertex m) = flowTail e then F.flowVector b f e else 0) -
                (if (Sum.inr p : Vertex m) = flowHead e then F.flowVector b f e else 0))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_sub]
      congr 1 <;> split_ifs <;> simp [occurrenceDual]
    rw [he, F.flow_vector_balance hm hb p, map_zero]
  change (∑ v, (Fintype.card (Label m) : ℝ)⁻¹ • F.rawFlow b f (.inr p) v) = 0
  rw [← Finset.smul_sum]
  change (Fintype.card (Label m) : ℝ)⁻¹ •
    PinnedFlow.divergence (F.rawFlow b f) (.inr p) = 0
  rw [hraw, smul_zero]

theorem label_card_pos (hm : ∀ r, 0 < m r) : 0 < (Fintype.card (Label m) : ℝ) := by
  letI : Nonempty (Label m) := ⟨fun r => ⟨0, hm r⟩⟩
  exact_mod_cast Fintype.card_pos (α := Label m)

/-- Averaging occurrences preserves their coefficient pairing exactly. -/
theorem averaged_flow_pairing (hm : ∀ r, 0 < m r)
    (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (a : Fin h → Row h) (g : Fin h → Fin h → Row h)
    (hg : ∀ s t r, t ≤ r → g s t r = 0) :
    PinnedFlow.pairing (F.averagedFlow b f) (F.gain hm a g) =
      (∑ s, weightedPair (weight m) (b s) (a s)) +
        ∑ s, ∑ t, if s < t then weightedPair (weight m) (f s t) (g s t) else 0 := by
  classical
  let N := (∑ s, weightedPair (weight m) (b s) (a s)) +
    ∑ s, ∑ t, if s < t then weightedPair (weight m) (f s t) (g s t) else 0
  have hpoint (x : Label m) :
      (∑ k : Fin h ⊕ (Fin h × Fin h),
        F.occurrenceDual b f (x, k) (F.gain hm a g
          (flowTail (x, k)) (flowHead (x, k)))) = N := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro s _
      change ⟪F.site (b s) x, F.site (a s) x⟫_ℝ = _
      exact F.site_pair _ _ _
    · apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases hst : s < t
      · simp only [occurrenceDual, flowVector, hst, ite_true,
          InnerProductSpace.toDualMap_apply_apply, flowTail, flowHead,
          gain, freshGain, freshAt]
        have hsite := F.site_prefix hm (freshAt m t x) (g s t) (hg s t) x
          (extends_freshAt m t x)
        dsimp only [freshAt] at hsite
        rw [hsite]
        exact F.site_pair _ _ _
      · simp [occurrenceDual, flowVector, hst]
  have hr : PinnedFlow.pairing (F.rawFlow b f) (F.gain hm a g) =
      (Fintype.card (Label m) : ℝ) * N := by
    rw [rawFlow, PinnedFlow.ofOccurrences_pairing _ _ _ _ (F.gain_skew hm a g)]
    rw [Fintype.sum_prod_type]
    simp_rw [hpoint]
    simp
  have hc := label_card_pos hm
  calc
    _ = (Fintype.card (Label m) : ℝ)⁻¹ *
        PinnedFlow.pairing (F.rawFlow b f) (F.gain hm a g) := by
      simp only [averagedFlow, PinnedFlow.pairing, Pi.smul_apply,
        smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    _ = N := by rw [hr, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Norm caps for individual coefficient rows bound the mass of the averaged matrix. -/
theorem averaged_flow_mass_le (hm : ∀ r, 0 < m r)
    (b : Fin h → Row h) (f : Fin h → Fin h → Row h)
    (U : Fin h → ℝ) (W : Fin h → Fin h → ℝ)
    (hU : ∀ s x, ‖F.site (b s) x‖ ≤ U s)
    (hW : ∀ s t x, ‖F.site (f s t) x‖ ≤ W s t) :
    PinnedFlow.mass (F.averagedFlow b f) ≤
      (∑ s, U s) + ∑ s, ∑ t, if s < t then W s t else 0 := by
  classical
  let M := (∑ s, U s) + ∑ s, ∑ t, if s < t then W s t else 0
  have hpoint (x : Label m) :
      (∑ k : Fin h ⊕ (Fin h × Fin h), ‖F.occurrenceDual b f (x, k)‖) ≤ M := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro s _
      simpa only [occurrenceDual, flowVector, LinearIsometry.norm_map] using hU s x
    · apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      by_cases hst : s < t
      · simpa only [occurrenceDual, flowVector, hst, ite_true, LinearIsometry.norm_map]
          using hW s t x
      · simp [occurrenceDual, flowVector, hst]
  have hr : PinnedFlow.mass (F.rawFlow b f) ≤
      (Fintype.card (Label m) : ℝ) * M := by
    calc
      _ ≤ ∑ e : FlowIndex m, ‖F.occurrenceDual b f e‖ :=
        PinnedFlow.ofOccurrences_mass_le _ _ _
      _ ≤ _ := by
        rw [Fintype.sum_prod_type]
        have hh := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpoint x
        simpa using hh
  have hc := label_card_pos hm
  calc
    _ = (Fintype.card (Label m) : ℝ)⁻¹ * PinnedFlow.mass (F.rawFlow b f) := by
      simp only [averagedFlow, PinnedFlow.mass, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le), ← Finset.mul_sum]
      ring
    _ ≤ (Fintype.card (Label m) : ℝ)⁻¹ *
        ((Fintype.card (Label m) : ℝ) * M) :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hc.le)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end Frame

namespace Rational

variable {C : Data h}

def Data.realSpokes (C : Data h) (s : Fin h) : Row h := fun r => (C.spokes s r : ℝ)
def Data.realFresh (C : Data h) (s t : Fin h) : Row h := fun r => (C.f s t r : ℝ)
def Data.realA (C : Data h) (s : Fin h) : Row h := fun r => (C.a s r : ℝ)
def Data.realG (C : Data h) (s t : Fin h) : Row h := fun r => (C.g s t r : ℝ)

private theorem cast_rat_ite (P : Prop) [Decidable P] (a b : ℚ) :
    ((if P then a else b : ℚ) : ℝ) =
      if P then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

theorem real_spokes_balance (C : Data h) (s r : Fin h) (hrs : r < s) :
    C.realSpokes s r = (∑ t, if s < t then C.realFresh s t r else 0) -
      ∑ u, if u < s then C.realFresh u s r else 0 := by
  have hh := congrArg (fun x : ℚ => (x : ℝ)) (spokes_balance C s r hrs)
  simpa only [Data.realSpokes, Data.realFresh, Rat.cast_sub, Rat.cast_sum,
    cast_rat_ite, Rat.cast_zero] using hh

theorem Certificate.sizes_pos (H : Certificate C) (r : Fin h) : 0 < C.sizes r :=
  lt_of_lt_of_le (by decide : 0 < 2) (H.sizes r)

def Certificate.frame (H : Certificate C) : Frame C.sizes (Ambient C.sizes) :=
  euclideanFrame C.sizes H.sizes_pos

def Certificate.gain (H : Certificate C) : Vertex C.sizes → Vertex C.sizes → Ambient C.sizes :=
  H.frame.gain H.sizes_pos C.realA C.realG

/-- An actual matrix of dual functionals, indexed by the finite template vertices. -/
def Certificate.flow (H : Certificate C) :
    Vertex C.sizes → Vertex C.sizes → PinnedFlow.Dual (Ambient C.sizes) :=
  H.frame.averagedFlow C.realSpokes C.realFresh

theorem Certificate.flow_skew (H : Certificate C) : Skew H.flow :=
  H.frame.averaged_flow_skew C.realSpokes C.realFresh

theorem Certificate.flow_supported (H : Certificate C) :
    PinnedFlow.Supported (graph C.sizes) H.flow :=
  H.frame.averaged_flow_supported C.realSpokes C.realFresh

theorem Certificate.flow_old_zero (H : Certificate C) (x y : Label C.sizes) :
    H.flow (.inl x) (.inl y) = 0 :=
  H.frame.averaged_flow_old_zero C.realSpokes C.realFresh x y

theorem Certificate.flow_fresh_zero (H : Certificate C) (p : Fresh C.sizes) :
    PinnedFlow.divergence H.flow (.inr p) = 0 :=
  H.frame.averaged_flow_fresh_zero H.sizes_pos (real_spokes_balance C) p

theorem Certificate.flow_pairing (H : Certificate C) :
    PinnedFlow.pairing H.flow H.gain = (C.numerator : ℝ) := by
  rw [Certificate.flow, Certificate.gain, H.frame.averaged_flow_pairing H.sizes_pos]
  · simp [Data.numerator, Data.pair, Data.weight, PinnedSimplex.weightedPair, PinnedSimplex.weight,
      Data.realSpokes, Data.realFresh, Data.realA, Data.realG, cast_rat_ite]
  · intro s t r htr
    simp [Data.realG, H.gainSupport s t r htr]

theorem Certificate.flow_mass_le (H : Certificate C) :
    PinnedFlow.mass H.flow ≤ (C.massCap : ℝ) := by
  have hh := H.frame.averaged_flow_mass_le H.sizes_pos C.realSpokes C.realFresh
    (fun s => (C.spokeCap s : ℝ)) (fun s t => (C.freshCap s t : ℝ))
    (H.spoke_norm_le H.frame) (H.fresh_norm_le H.frame)
  simpa [Certificate.flow, Data.massCap, cast_rat_ite] using hh

theorem Certificate.flow_strict_pairing (H : Certificate C) (ht : 0 ≤ C.threshold) :
    (C.threshold : ℝ) * PinnedFlow.mass H.flow < PinnedFlow.pairing H.flow H.gain := by
  have ht' : (0 : ℝ) ≤ C.threshold := by exact_mod_cast ht
  have hb : (0 : ℝ) < C.correction := by exact_mod_cast H.correction_pos
  have hg : (C.threshold : ℝ) * ((C.massCap : ℝ) + C.correction) <
      (C.numerator : ℝ) - C.correction := by exact_mod_cast H.strict_gap
  have hc := mul_nonneg ht' hb.le
  have hh := mul_le_mul_of_nonneg_left H.flow_mass_le ht'
  rw [H.flow_pairing]
  nlinarith only [hg, hc, hh, hb]

theorem Certificate.flow_mass_pos (H : Certificate C) (ht : 0 ≤ C.threshold) :
    0 < PinnedFlow.mass H.flow := by
  apply PinnedFlow.mass_pos_of_pairing_pos
  exact lt_of_le_of_lt (mul_nonneg (by exact_mod_cast ht) (PinnedFlow.mass_nonneg _))
    (H.flow_strict_pairing ht)

theorem Certificate.flow_ratio (H : Certificate C) (ht : 0 ≤ C.threshold) :
    (C.threshold : ℝ) < PinnedFlow.pairing H.flow H.gain / PinnedFlow.mass H.flow :=
  (lt_div_iff₀ (H.flow_mass_pos ht)).mpr (H.flow_strict_pairing ht)

/-- The coefficient certificate also certifies all geometric hypotheses. -/
theorem Certificate.normalized_gain (H : Certificate C) :
    Skew H.gain ∧
    (∀ x y : Label C.sizes, ‖H.gain (.inl x) (.inl y)‖ ≤ 1) ∧
    (∀ u v w, ChordalResidualExtension.Triangle (graph C.sizes) u v w →
      ‖ChordalResidualExtension.holonomy H.gain u v w‖ ≤ 1) := by
  exact ⟨H.frame.gain_skew H.sizes_pos C.realA C.realG,
    H.frame.oldGain_norm_le H.feasible,
    H.frame.gain_triangle_bound H.sizes_pos H.feasible⟩

/-- A rational correction certificate applies to a finite word length whenever
the word-copy loss fits inside the checked correction. -/
theorem Certificate.finite_word_ratio (H : Certificate C) (ht : 0 ≤ C.threshold)
    {L : ℝ}
    (hL : (C.massCap : ℝ) *
      Real.sqrt (((Fintype.card (Label C.sizes) : ℝ) - 1) / L) ≤ C.correction) :
    let b := Real.sqrt (((Fintype.card (Label C.sizes) : ℝ) - 1) / L)
    (C.threshold : ℝ) <
      (PinnedFlow.pairing H.flow H.gain - PinnedFlow.mass H.flow * b) /
        (PinnedFlow.mass H.flow + PinnedFlow.mass H.flow * b) := by
  let b := Real.sqrt (((Fintype.card (Label C.sizes) : ℝ) - 1) / L)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hM := H.flow_mass_pos ht
  have hm := H.flow_mass_le
  have ht' : (0 : ℝ) ≤ C.threshold := by exact_mod_cast ht
  have hloss : PinnedFlow.mass H.flow * b ≤ (C.correction : ℝ) :=
    (mul_le_mul_of_nonneg_right hm hb).trans hL
  have hstrict : (C.threshold : ℝ) * ((C.massCap : ℝ) + C.correction) <
      (C.numerator : ℝ) - C.correction := by exact_mod_cast H.strict_gap
  change (C.threshold : ℝ) <
    (PinnedFlow.pairing H.flow H.gain - PinnedFlow.mass H.flow * b) /
      (PinnedFlow.mass H.flow + PinnedFlow.mass H.flow * b)
  rw [H.flow_pairing]
  apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg hM (mul_nonneg hM.le hb))).2
  calc
    _ ≤ (C.threshold : ℝ) * ((C.massCap : ℝ) + C.correction) :=
      mul_le_mul_of_nonneg_left (add_le_add hm hloss) ht'
    _ < _ := hstrict.trans_le (sub_le_sub_left hloss _)

private theorem height_three_word_correction :
    (heightThree.massCap : ℝ) *
      Real.sqrt (((Fintype.card (Label heightThree.sizes) : ℝ) - 1) / 10 ^ 16) ≤
      heightThree.correction := by
  have hc : Fintype.card (Label heightThree.sizes) = 125208 := by
    calc
      _ = ∏ r, heightThree.sizes r := by simp only [Label, Fintype.card_pi, Fintype.card_fin]
      _ = _ := by decide +kernel
  rw [hc, height_three_totals.2.1]
  have hb : Real.sqrt (((125208 : ℝ) - 1) / 10 ^ 16) ≤ 1 / 200000 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  change ((1000000021 / 1000000000 : ℚ) : ℝ) *
    Real.sqrt (((125208 : ℝ) - 1) / 10 ^ 16) ≤ ((1 / 100000 : ℚ) : ℝ)
  calc
    _ ≤ ((1000000021 / 1000000000 : ℚ) : ℝ) * (1 / 200000) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ _ := by norm_num

private theorem height_fourteen_word_correction :
    (heightFourteen.massCap : ℝ) *
      Real.sqrt (((Fintype.card (Label heightFourteen.sizes) : ℝ) - 1) / 10 ^ 100) ≤
      heightFourteen.correction := by
  have hc : Fintype.card (Label heightFourteen.sizes) = 131072 ^ 14 := by
    calc
      _ = ∏ r, heightFourteen.sizes r := by
        simp only [Label, Fintype.card_pi, Fintype.card_fin]
      _ = _ := by decide +kernel
  rw [hc, height_fourteen_totals.2.1]
  have ht : Real.sqrt (((((131072 : ℕ) ^ 14 : ℕ) : ℝ) - 1) / 10 ^ 100) ≤
      1 / 2000000 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  change ((1249995147 / 1250000000 : ℚ) : ℝ) *
    Real.sqrt (((((131072 : ℕ) ^ 14 : ℕ) : ℝ) - 1) / 10 ^ 100) ≤
      ((1 / 1000000 : ℚ) : ℝ)
  calc
    _ ≤ ((1249995147 / 1250000000 : ℚ) : ℝ) * (1 / 2000000) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ _ := by norm_num

/-- At length ten to the sixteenth, the corrected height-three dual ratio
already exceeds the certified rational threshold. -/
theorem height_three_word_ratio :
    let H := height_three_certificate
    let b := Real.sqrt (((Fintype.card (Label heightThree.sizes) : ℝ) - 1) / 10 ^ 16)
    (7503 / 5000 : ℝ) <
      (PinnedFlow.pairing H.flow H.gain - PinnedFlow.mass H.flow * b) /
        (PinnedFlow.mass H.flow + PinnedFlow.mass H.flow * b) := by
  have h := height_three_certificate.finite_word_ratio (by norm_num [heightThree])
    height_three_word_correction
  simpa only [show (heightThree.threshold : ℝ) = 7503 / 5000 by norm_num [heightThree]]
    using h

/-- At length ten to the hundredth, the corrected height-fourteen dual ratio
already exceeds the certified rational threshold. -/
theorem height_fourteen_word_ratio :
    let H := height_fourteen_certificate
    let b := Real.sqrt (((Fintype.card (Label heightFourteen.sizes) : ℝ) - 1) / 10 ^ 100)
    (6129 / 4000 : ℝ) <
      (PinnedFlow.pairing H.flow H.gain - PinnedFlow.mass H.flow * b) /
        (PinnedFlow.mass H.flow + PinnedFlow.mass H.flow * b) := by
  have h := height_fourteen_certificate.finite_word_ratio (by norm_num [heightFourteen])
    height_fourteen_word_correction
  simpa only [show (heightFourteen.threshold : ℝ) = 6129 / 4000 by norm_num [heightFourteen]]
    using h

end Rational
section HeightTwo

/-- The two-level coefficient extremizer yields a balanced dual flow on every
equal-size pair of simplex blocks. Its ratio is at least the scalar extremum
multiplied by the square root of the block weight. -/
theorem height_two_template (m₀ : ℕ) (hm₀ : 2 ≤ m₀) {R : ℝ} (hR : 0 ≤ R)
    (hgap : R < Real.sqrt (1 - 1 / (m₀ : ℝ)) *
      ((3 + 2 * Real.sqrt 2) / (2 * Real.sqrt (1 + 2 * Real.sqrt 2)))) :
    let m : Fin 2 → ℕ := fun _ => m₀
    ∃ (g : Vertex m → Vertex m → Ambient m)
      (φ : Vertex m → Vertex m → PinnedFlow.Dual (Ambient m)),
      Skew g ∧
      (∀ x y : Label m, ‖g (.inl x) (.inl y)‖ ≤ 1) ∧
      (∀ x y z, ChordalResidualExtension.Triangle (graph m) x y z →
        ‖ChordalResidualExtension.holonomy g x y z‖ ≤ 1) ∧
      Skew φ ∧ PinnedFlow.Supported (graph m) φ ∧
      (∀ p : Fresh m, PinnedFlow.divergence φ (.inr p) = 0) ∧
      (∀ x y : Label m, φ (.inl x) (.inl y) = 0) ∧
      R * PinnedFlow.mass φ < PinnedFlow.pairing φ g := by
  classical
  dsimp only
  let m : Fin 2 → ℕ := fun _ => m₀
  let r := Real.sqrt 2
  let a := Real.sqrt (1 + 2 * r)
  let Q := (3 + 2 * r) / (2 * a)
  let c := r / (1 + r)
  let w := 1 - 1 / (m₀ : ℝ)
  let ρ := Real.sqrt w
  have hr₀ : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr₁ : 1 < r := by nlinarith only [hr, hr₀]
  have ha₀ : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha : a ^ 2 = 1 + 2 * r := Real.sq_sqrt (by positivity)
  have hQ₀ : 0 < Q := by dsimp [Q]; positivity
  have hAQ : 2 * a * Q = a ^ 2 + r ^ 2 := by
    dsimp [Q]
    field_simp
    nlinarith only [ha, hr]
  have hQa : Q ≤ a := by
    have hh : (2 * a) * Q ≤ (2 * a) * a := by
      rw [hAQ]
      nlinarith only [ha, hr, hr₁]
    exact le_of_mul_le_mul_left hh (by positivity)
  have hres : (a - Q) ^ 2 + r ^ 2 = Q ^ 2 := by
    nlinarith only [hAQ]
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    apply (div_le_one (show 0 < 1 + r by positivity)).2
    linarith
  have hc : c * (1 + r) = r := by
    dsimp [c]
    field_simp
  have hnorm : a ^ 2 + r ^ 2 = (1 + r) ^ 2 := by nlinarith only [ha, hr]
  have hc' : (1 - c) * (1 + r) = 1 := by nlinarith only [hc]
  have h₀ : (c * a) ^ 2 + (c * r) ^ 2 = 2 := by
    calc
      _ = c ^ 2 * (a ^ 2 + r ^ 2) := by ring
      _ = (c * (1 + r)) ^ 2 := by rw [hnorm, mul_pow]
      _ = 2 := by rw [hc, hr]
  have h₁ : (c * a - a) ^ 2 + (c * r - r) ^ 2 = 1 := by
    calc
      _ = (1 - c) ^ 2 * (a ^ 2 + r ^ 2) := by ring
      _ = ((1 - c) * (1 + r)) ^ 2 := by rw [hnorm, mul_pow]
      _ = 1 := by norm_num [hc']
  have hmid : 2 * (c * r - r / 2) ^ 2 ≤ 1 := by
    calc
      _ = 4 * (c - 1 / 2) ^ 2 := by
        calc
          _ = 2 * (c - 1 / 2) ^ 2 * r ^ 2 := by ring
          _ = _ := by rw [hr]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg hc₀ (sub_nonneg.mpr hc₁)]
  have hm : ∀ i, 0 < m i := fun _ => by simpa [m] using lt_of_lt_of_le (by decide : 0 < 2) hm₀
  have hmR : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hmR₀ : (0 : ℝ) < m₀ := by linarith
  have hw₀ : 0 < w := by
    have : 1 / (m₀ : ℝ) < 1 := (div_lt_one hmR₀).2 (by linarith)
    dsimp [w]
    linarith
  have hw₁ : w ≤ 1 := by
    dsimp [w]
    have : 0 ≤ 1 / (m₀ : ℝ) := by positivity
    linarith
  have hρ₀ : 0 < ρ := Real.sqrt_pos.2 hw₀
  have hρ : ρ ^ 2 = w := Real.sq_sqrt hw₀.le
  let A : Fin 2 → Row 2 := ![![c * a, c * r], ![a, r]]
  let Z : Fin 2 → Fin 2 → Row 2 := fun _ _ => 0
  have hfeas : Feasible m A Z := by
    constructor
    · intro t
      fin_cases t
      · simpa [tailSq, A, Fin.sum_univ_two] using h₀.le
      · simpa [tailSq, A, Fin.sum_univ_two] using hr.le
    · intro s t hst
      fin_cases s <;> fin_cases t
      · simp [tailSq, A, Fin.sum_univ_two, div_eq_mul_inv]
        nlinarith only [h₀]
      · simpa [tailSq, A, Fin.sum_univ_two, div_eq_mul_inv, mul_comm] using hmid
      · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hst)
      · simp [tailSq, A, Fin.sum_univ_two, div_eq_mul_inv]
        nlinarith only [hr]
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact False.elim ((lt_irrefl (0 : Fin 2)) hst)
      · simp [weightedSq, weight, m, A, Z, Fin.sum_univ_two]
        rw [← mul_add, h₁, mul_one]
        simp [w, one_div]
      · exact False.elim ((by decide : ¬ (1 : Fin 2) < 0) hst)
      · exact False.elim ((lt_irrefl (1 : Fin 2)) hst)
    · intro s t u hst htu
      have hh : s.val < t.val ∧ t.val < u.val := ⟨hst, htu⟩
      omega
    · intro s t j h
      rfl
  let b : Fin 2 → Row 2 := ![0, ![a - Q, r]]
  let f : Fin 2 → Fin 2 → Row 2 := fun _ _ => ![-(a - Q), 0]
  have hb : ∀ s j, j < s → b s j =
      (∑ t, if s < t then f s t j else 0) -
        ∑ t, if t < s then f t s j else 0 := by
    intro s j hs
    fin_cases s <;> fin_cases j
    · exact False.elim ((lt_irrefl (0 : Fin 2)) hs)
    · exact False.elim ((by decide : ¬ (1 : Fin 2) < 0) hs)
    · simp [b, f, Fin.sum_univ_two]
    · exact False.elim ((lt_irrefl (1 : Fin 2)) hs)
  let F := euclideanFrame m hm
  let g := F.gain hm A Z
  let φ := F.averagedFlow b f
  have hnum : PinnedFlow.pairing φ g = w * a * Q := by
    change PinnedFlow.pairing (F.averagedFlow b f) (F.gain hm A Z) = _
    rw [F.averaged_flow_pairing hm b f A Z (fun _ _ _ _ => rfl)]
    simp [weightedPair, weight, m, b, A, Z, Fin.sum_univ_two]
    have hh : (a - Q) * a + r * r = a * Q := by nlinarith only [hAQ]
    calc
      _ = w * ((a - Q) * a + r * r) := by ring
      _ = _ := by rw [hh]; ring
  have hmass : PinnedFlow.mass φ ≤ ρ * a := by
    let U : Fin 2 → ℝ := ![0, ρ * Q]
    let W : Fin 2 → Fin 2 → ℝ := fun _ _ => ρ * (a - Q)
    have hU (s : Fin 2) (x : Label m) : ‖F.site (b s) x‖ ≤ U s := by
      fin_cases s
      · exact F.site_norm_le x (by simp [U]) (by simp [weightedSq, b, U])
      · apply F.site_norm_le x
        · simpa [U] using mul_nonneg hρ₀.le hQ₀.le
        · simp [weightedSq, weight, m, b, U, Fin.sum_univ_two]
          rw [← mul_add, hres, mul_pow, hρ]
          simp [w, one_div]
    have hW (s t : Fin 2) (x : Label m) : ‖F.site (f s t) x‖ ≤ W s t := by
      apply F.site_norm_le x (mul_nonneg hρ₀.le (sub_nonneg.mpr hQa))
      simp [weightedSq, weight, m, f, W, Fin.sum_univ_two, mul_pow, hρ, w, one_div]
      apply le_of_eq
      ring
    have hh := F.averaged_flow_mass_le hm b f U W hU hW
    refine hh.trans_eq ?_
    simp [U, W, Fin.sum_univ_two]
    ring
  refine ⟨g, φ, F.gain_skew hm A Z, F.oldGain_norm_le hfeas,
    F.gain_triangle_bound hm hfeas, F.averaged_flow_skew b f,
    F.averaged_flow_supported b f, F.averaged_flow_fresh_zero hm hb,
    F.averaged_flow_old_zero b f, ?_⟩
  calc
    R * PinnedFlow.mass φ ≤ R * (ρ * a) := mul_le_mul_of_nonneg_left hmass hR
    _ < (ρ * Q) * (ρ * a) := mul_lt_mul_of_pos_right hgap (mul_pos hρ₀ ha₀)
    _ = PinnedFlow.pairing φ g := by rw [hnum, ← hρ]; ring

end HeightTwo

end SimpleGraph.PinnedSimplex
