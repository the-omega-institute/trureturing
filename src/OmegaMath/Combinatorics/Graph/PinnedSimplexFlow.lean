import OmegaMath.Combinatorics.Graph.PinnedSimplexCertificates
import OmegaMath.Combinatorics.Graph.PinnedDualFlow
import OmegaMath.Combinatorics.Graph.PinnedWordTransfer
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
open scoped BigOperators RealInnerProductSpace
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
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmr]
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
    simp [freshAt, e, Equiv.piSplitAt, hne]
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
  · simp [hp, F.sum_vector hm r]
  · simp [hp]

/-- A row with zero prefix coefficients averages to zero on that prefix fiber. -/
theorem prefix_site_sum (hm : ∀ r, 0 < m r) (p : Fresh m) (a : Row h)
    (ha : ∀ r, r < p.1 → a r = 0) :
    (∑ x : Label m, if p = freshAt m p.1 x then F.site a x else 0) = 0 := by
  classical
  have hi (x : Label m) :
      (if p = freshAt m p.1 x then F.site a x else 0) =
        ∑ r, a r • (if p = freshAt m p.1 x then F.vector r (x r) else 0) := by
    by_cases hp : p = freshAt m p.1 x <;> simp [hp, site]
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
  simp [balanceRow, hb s r hrs]

private theorem sum_prefix_level {Y : Type*} [AddCommMonoid Y]
    (p : Fresh m) (x : Label m) (a : Fin h → Y) :
    (∑ s, if p = freshAt m s x then a s else 0) =
      if p = freshAt m p.1 x then a p.1 else 0 := by
  classical
  have he (s : Fin h) :
      p = freshAt m s x ↔ s = p.1 ∧ p = freshAt m p.1 x := by
    constructor
    · intro hp
      have hs : p.1 = s := congrArg Sigma.fst hp
      refine ⟨hs.symm, ?_⟩
      simpa only [hs] using hp
    · rintro ⟨rfl, hp⟩
      exact hp
  by_cases hp : p = freshAt m p.1 x <;> simp [he, hp]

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
    simp only [flowTail, flowHead, flowVector, Sum.inr_ne_inl, if_false,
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
  · simp only [hp, if_true]
    simp only [balanceRow, F.site_sub, F.site_sum, F.site_if]
    abel
  · simp [hp]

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
      · simp only [occurrenceDual, flowVector, hst, if_true,
          InnerProductSpace.toDualMap_apply_apply, flowTail, flowHead,
          gain, freshGain, freshAt]
        rw [F.site_prefix hm (freshAt m t x) (g s t) (hg s t) x (extends_freshAt m t x)]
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
        ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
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
      · simpa only [occurrenceDual, flowVector, hst, if_true, LinearIsometry.norm_map]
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

private theorem mass_pos_of_pairing_pos {V X : Type*} [Fintype V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : V → V → PinnedFlow.Dual X) (g : V → V → X)
    (hg : 0 < PinnedFlow.pairing φ g) : 0 < PinnedFlow.mass φ := by
  classical
  by_contra hn
  have hm : PinnedFlow.mass φ = 0 :=
    le_antisymm (le_of_not_gt hn) (PinnedFlow.mass_nonneg φ)
  have hz (i j : V) : φ i j = 0 := by
    have hb : ‖φ i j‖ ≤ 2 * PinnedFlow.mass φ := by
      calc
        _ ≤ ∑ v, ‖φ i v‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ u, ∑ v, ‖φ u v‖ :=
          Finset.single_le_sum (fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        _ = _ := by unfold PinnedFlow.mass; ring
    rw [hm, mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  have hp : PinnedFlow.pairing φ g = 0 := by simp [PinnedFlow.pairing, hz]
  exact (ne_of_gt hg) hp

namespace Rational

variable {C : Data h}

def Data.realSpokes (C : Data h) (s : Fin h) : Row h := fun r => (C.spokes s r : ℝ)
def Data.realFresh (C : Data h) (s t : Fin h) : Row h := fun r => (C.f s t r : ℝ)
def Data.realA (C : Data h) (s : Fin h) : Row h := fun r => (C.a s r : ℝ)
def Data.realG (C : Data h) (s t : Fin h) : Row h := fun r => (C.g s t r : ℝ)

theorem real_spokes_balance (C : Data h) (s r : Fin h) (hrs : r < s) :
    C.realSpokes s r = (∑ t, if s < t then C.realFresh s t r else 0) -
      ∑ u, if u < s then C.realFresh u s r else 0 := by
  have hh := spokes_balance C s r hrs
  dsimp only [Data.realSpokes, Data.realFresh]
  exact_mod_cast hh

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
  · simp [numerator, pair, weight, PinnedSimplex.weightedPair, PinnedSimplex.weight,
      Data.realSpokes, Data.realFresh, Data.realA, Data.realG]
  · intro s t r htr
    exact_mod_cast H.gainSupport s t r htr

theorem Certificate.flow_mass_le (H : Certificate C) :
    PinnedFlow.mass H.flow ≤ (C.massCap : ℝ) := by
  have hh := H.frame.averaged_flow_mass_le H.sizes_pos C.realSpokes C.realFresh
    (fun s => (C.spokeCap s : ℝ)) (fun s t => (C.freshCap s t : ℝ))
    (H.spoke_norm_le H.frame) (H.fresh_norm_le H.frame)
  simpa [Certificate.flow, massCap] using hh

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
  apply mass_pos_of_pairing_pos H.flow H.gain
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

/-- A nonnegative strict coefficient threshold is realized on a finite word-core
copy, with unit triangle curls and a residual above the threshold for every potential. -/
theorem Certificate.finite_copy (H : Certificate C) (ht : 0 ≤ C.threshold) :
    ∃ n : ℕ,
      (PinnedWordCopy.graph (n := n) (graph C.sizes)).IsChordal ∧
      Skew (PinnedWordCopy.gain (n := n) H.gain) ∧
      (∀ i j k, ChordalResidualExtension.Triangle
        (PinnedWordCopy.graph (n := n) (graph C.sizes)) i j k →
        ‖ChordalResidualExtension.holonomy (PinnedWordCopy.gain H.gain) i j k‖ ≤ 1) ∧
      ∀ u : PinnedWordCopy.Vertex (Label C.sizes) (Fresh C.sizes) n → Ambient C.sizes,
        ∃ i j, (PinnedWordCopy.graph (graph C.sizes)).Adj i j ∧
          (C.threshold : ℝ) <
            ‖ChordalResidualExtension.residual (PinnedWordCopy.gain H.gain) u i j‖ := by
  classical
  letI : Nonempty (Label C.sizes) := ⟨fun r => ⟨0, H.sizes_pos r⟩⟩
  have ht' : (0 : ℝ) ≤ C.threshold := by exact_mod_cast ht
  obtain ⟨n, hn⟩ := PinnedWordCopy.exists_wordLength_strict
    (show 1 ≤ Fintype.card (Label C.sizes) from Fintype.card_pos)
    (H.flow_mass_pos ht) ht' (H.flow_ratio ht)
  have hg := H.normalized_gain
  have hcopy := PinnedWordCopy.normalized_gain (n := n) (graph C.sizes)
    (old_clique C.sizes) H.gain hg.1 hg.2.1 hg.2.2
  refine ⟨n, PinnedWordCopy.isChordal_graph (graph_chordal C.sizes)
    (old_clique C.sizes), hcopy.1, hcopy.2.2, ?_⟩
  intro u
  by_contra hno
  have hu : ∀ i j, (PinnedWordCopy.graph (n := n) (graph C.sizes)).Adj i j →
      ‖ChordalResidualExtension.residual (PinnedWordCopy.gain H.gain) u i j‖ ≤
        (C.threshold : ℝ) := by
    intro i j hij
    exact le_of_not_gt (fun hlt => hno ⟨i, j, hij, hlt⟩)
  let core : PinnedWordCopy.Word (Label C.sizes) (n + 1) ↪
      PinnedWordCopy.Vertex (Label C.sizes) (Fresh C.sizes) n :=
    ⟨Sum.inl, Sum.inl_injective⟩
  have hb := PinnedWordCopy.residual_cap_ge_pinned_flow H.gain
    (PinnedWordCopy.gain H.gain) core PinnedWordCopy.copy (fun _ _ => rfl)
    (fun _ _ hne => hne) hcopy.2.1 H.flow H.flow_skew H.flow_old_zero
    H.flow_fresh_zero (fun l i j hij => by
      have hT : (graph C.sizes).Adj i j := by
        by_contra hnot
        exact hij (H.flow_supported i j hnot)
      exact ⟨hT, (PinnedWordCopy.copy_adj_iff (graph C.sizes)
        (old_clique C.sizes) l i j).mpr hT,
        PinnedWordCopy.gain_copy H.gain hg.1 l i j⟩)
    (H.flow_mass_pos ht) u ht' hu
  exact hn.not_ge hb

/-- Height three has positive mass and pairing strictly above 1.5006 times its mass. -/
theorem height_three_flow :
    Skew height_three_certificate.flow ∧
    PinnedFlow.Supported (graph heightThree.sizes) height_three_certificate.flow ∧
    (∀ x y : Label heightThree.sizes,
      height_three_certificate.flow (.inl x) (.inl y) = 0) ∧
    (∀ p : Fresh heightThree.sizes,
      PinnedFlow.divergence height_three_certificate.flow (.inr p) = 0) ∧
    0 < PinnedFlow.mass height_three_certificate.flow ∧
    (7503 / 5000 : ℝ) * PinnedFlow.mass height_three_certificate.flow <
      PinnedFlow.pairing height_three_certificate.flow height_three_certificate.gain := by
  have ht : (0 : ℚ) ≤ heightThree.threshold := by norm_num [heightThree]
  exact ⟨height_three_certificate.flow_skew, height_three_certificate.flow_supported,
    height_three_certificate.flow_old_zero, height_three_certificate.flow_fresh_zero,
    height_three_certificate.flow_mass_pos ht, height_three_certificate.flow_strict_pairing ht⟩

/-- Height fourteen has positive mass and pairing strictly above 1.53225 times its mass. -/
theorem height_fourteen_flow :
    Skew height_fourteen_certificate.flow ∧
    PinnedFlow.Supported (graph heightFourteen.sizes) height_fourteen_certificate.flow ∧
    (∀ x y : Label heightFourteen.sizes,
      height_fourteen_certificate.flow (.inl x) (.inl y) = 0) ∧
    (∀ p : Fresh heightFourteen.sizes,
      PinnedFlow.divergence height_fourteen_certificate.flow (.inr p) = 0) ∧
    0 < PinnedFlow.mass height_fourteen_certificate.flow ∧
    (6129 / 4000 : ℝ) * PinnedFlow.mass height_fourteen_certificate.flow <
      PinnedFlow.pairing height_fourteen_certificate.flow height_fourteen_certificate.gain := by
  have ht : (0 : ℚ) ≤ heightFourteen.threshold := by norm_num [heightFourteen]
  exact ⟨height_fourteen_certificate.flow_skew, height_fourteen_certificate.flow_supported,
    height_fourteen_certificate.flow_old_zero, height_fourteen_certificate.flow_fresh_zero,
    height_fourteen_certificate.flow_mass_pos ht,
    height_fourteen_certificate.flow_strict_pairing ht⟩

end Rational
end SimpleGraph.PinnedSimplex
