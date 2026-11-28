/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedLpTemplates
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Lp templates and signed-pair dual flows. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedDualFlow
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedLpAnalytic
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-! Omega original.

# Two-level pinned templates in real normed spaces

The old clique consists of pairs of group and transverse labels. The hub is
joined to the old clique, and each tip is joined to its group and the hub.
The gain and dual flow use the standard skew gain, holonomy, residual,
support, divergence, mass and pairing definitions.
-/

open scoped BigOperators

namespace SimpleGraph.PinnedLp

open ChordalResidualExtension
open PinnedFlow (Dual)

abbrev Vertex (I J : Type*) := (I × J) ⊕ Option I

def old {I J : Type*} (i : I) (j : J) : Vertex I J := .inl (i, j)
def hub {I J : Type*} : Vertex I J := .inr none
def tip {I J : Type*} (i : I) : Vertex I J := .inr (some i)

private def adjacent {I J : Type*} : Vertex I J → Vertex I J → Prop
  | .inl a, .inl b => a ≠ b
  | .inl _, .inr none => True
  | .inr none, .inl _ => True
  | .inl a, .inr (some i) => a.1 = i
  | .inr (some i), .inl a => a.1 = i
  | .inr none, .inr (some _) => True
  | .inr (some _), .inr none => True
  | _, _ => False

def graph (I J : Type*) : SimpleGraph (Vertex I J) where
  Adj := adjacent
  symm := by
    constructor
    rintro (a | (_ | a)) (b | (_ | b)) <;> simp [adjacent, ne_comm]
  loopless := by
    constructor
    rintro (a | (_ | a)) <;> simp [adjacent]

@[simp] theorem graph_old_old {I J : Type*} (a b : I × J) :
    (graph I J).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp] theorem graph_old_hub {I J : Type*} (a : I × J) :
    (graph I J).Adj (.inl a) hub := True.intro

@[simp] theorem graph_old_tip {I J : Type*} (a : I × J) (i : I) :
    (graph I J).Adj (.inl a) (tip i) ↔ a.1 = i := Iff.rfl

theorem old_isClique (I J : Type*) :
    (graph I J).IsClique (Set.range (fun a : I × J => (Sum.inl a : Vertex I J))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact fun h => hab (congrArg Sum.inl h)

section Elimination

variable (I J : Type*) [Fintype I] [Fintype J]

noncomputable def eliminationRank : Vertex I J → ℕ
  | .inl a => Fintype.card I + 1 + (Fintype.equivFin (I × J) a).val
  | .inr none => Fintype.card I
  | .inr (some i) => (Fintype.equivFin I i).val

theorem eliminationRank_injective : Function.Injective (eliminationRank I J) := by
  rintro (a | (_ | a)) (b | (_ | b)) h
  · congr 1
    apply (Fintype.equivFin (I × J)).injective
    apply Fin.ext
    simp only [eliminationRank] at h
    omega
  · simp only [eliminationRank] at h
    omega
  · have hb := (Fintype.equivFin I b).isLt
    simp only [eliminationRank] at h
    omega
  · simp only [eliminationRank] at h
    omega
  · rfl
  · have hb := (Fintype.equivFin I b).isLt
    simp only [eliminationRank] at h
    omega
  · have ha := (Fintype.equivFin I a).isLt
    simp only [eliminationRank] at h
    omega
  · have ha := (Fintype.equivFin I a).isLt
    simp only [eliminationRank] at h
    omega
  · congr 2
    exact (Fintype.equivFin I).injective (Fin.ext h)

/-- All tips are eliminated first, then the hub, then the old clique. -/
theorem graph_isPEO : (graph I J).IsPEO (eliminationRank I J) := by
  refine ⟨eliminationRank_injective I J, ?_⟩
  rintro (v | (_ | v)) (a | (_ | a)) ha (b | (_ | b)) hb hab <;>
    simp only [Set.mem_setOf_eq] at ha hb
  all_goals
    simp only [graph, adjacent] at ha hb ⊢
  all_goals
    first
    | exact fun h => hab (congrArg Sum.inl h)
    | trivial
    | assumption
    | exact ha.2.elim
    | exact hb.2.elim
    | omega
    | have h := (Fintype.equivFin I a).isLt
      simp only [eliminationRank] at ha hb
      omega
    | have h := (Fintype.equivFin I b).isLt
      simp only [eliminationRank] at ha hb
      omega
    | simp only [eliminationRank] at ha hb
      omega

end Elimination

section Gains

variable {I J E : Type*} [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gains point from an old vertex toward a fresh vertex. -/
noncomputable def gain (Y Z : I × J → E) : Vertex I J → Vertex I J → E
  | .inl a, .inl b =>
      if a.1 = b.1 then (1 / 2 : ℝ) • (Z a - Z b)
      else (1 / 2 : ℝ) • (Y a - Y b)
  | .inl a, .inr none => Y a
  | .inr none, .inl a => -Y a
  | .inl a, .inr (some _) => Z a
  | .inr (some _), .inl a => -Z a
  | _, _ => 0

theorem gain_skew (Y Z : I × J → E) : Skew (gain Y Z) := by
  rintro (a | (_ | a)) (b | (_ | b))
  all_goals simp only [gain]
  · by_cases h : a.1 = b.1 <;> simp [h, eq_comm, smul_sub] <;> module
  all_goals module

/-- The four local bounds exhaust the nonzero triangle curls. -/
structure GainBounds (Y Z : I × J → E) : Prop where
  across : ∀ a b, a.1 ≠ b.1 → ‖Y a - Y b‖ ≤ 2
  within : ∀ a b, a.1 = b.1 → ‖Z a - Z b‖ ≤ 2
  hubWithin : ∀ a b, a.1 = b.1 →
    ‖Y a - Y b - (1 / 2 : ℝ) • (Z a - Z b)‖ ≤ 1
  displacement : ∀ a, ‖Z a - Y a‖ ≤ 1

private theorem half_norm_le {v : E} (hv : ‖v‖ ≤ 2) :
    ‖(1 / 2 : ℝ) • v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs]
  norm_num
  linarith

private theorem half_displacement_le (Y Z : I × J → E) (h : GainBounds Y Z)
    (a b : I × J) : ‖(1 / 2 : ℝ) • ((Z a - Y a) - (Z b - Y b))‖ ≤ 1 := by
  apply half_norm_le
  exact (norm_sub_le _ _).trans (by linarith [h.displacement a, h.displacement b])

theorem gain_old_edge_cap {Y Z : I × J → E} (h : GainBounds Y Z) (a b : I × J) :
    ‖gain Y Z (.inl a) (.inl b)‖ ≤ 1 := by
  by_cases hab : a.1 = b.1
  · simpa [gain, hab] using half_norm_le (h.within a b hab)
  · simpa [gain, hab] using half_norm_le (h.across a b hab)

private theorem old_triangle_cap {Y Z : I × J → E} (h : GainBounds Y Z)
    (a b c : I × J) :
    ‖holonomy (gain Y Z) (.inl a) (.inl b) (.inl c)‖ ≤ 1 := by
  by_cases hab : a.1 = b.1
  · by_cases hbc : b.1 = c.1
    · have hac : a.1 = c.1 := hab.trans hbc
      have he : holonomy (gain Y Z) (.inl a) (.inl b) (.inl c) = 0 := by
        simp only [holonomy, gain, if_pos hab, if_pos hbc, if_pos hac]
        module
      rw [he, norm_zero]
      norm_num
    · have hac : a.1 ≠ c.1 := fun hh => hbc (hab.symm.trans hh)
      have he : holonomy (gain Y Z) (.inl a) (.inl b) (.inl c) =
          (1 / 2 : ℝ) • ((Z a - Y a) - (Z b - Y b)) := by
        simp only [holonomy, gain, if_pos hab, if_neg hbc, if_neg hac]
        module
      rw [he]
      exact half_displacement_le Y Z h a b
  · by_cases hbc : b.1 = c.1
    · have hac : a.1 ≠ c.1 := fun hh => hab (hh.trans hbc.symm)
      have he : holonomy (gain Y Z) (.inl a) (.inl b) (.inl c) =
          (1 / 2 : ℝ) • ((Z b - Y b) - (Z c - Y c)) := by
        simp only [holonomy, gain, if_neg hab, if_pos hbc, if_neg hac]
        module
      rw [he]
      exact half_displacement_le Y Z h b c
    · by_cases hac : a.1 = c.1
      · have he : holonomy (gain Y Z) (.inl a) (.inl b) (.inl c) =
            (1 / 2 : ℝ) • ((Z c - Y c) - (Z a - Y a)) := by
          simp only [holonomy, gain, if_neg hab, if_neg hbc, if_pos hac]
          module
        rw [he]
        exact half_displacement_le Y Z h c a
      · have he : holonomy (gain Y Z) (.inl a) (.inl b) (.inl c) = 0 := by
          simp only [holonomy, gain, if_neg hab, if_neg hbc, if_neg hac]
          module
        rw [he, norm_zero]
        norm_num

private theorem hub_triangle_cap {Y Z : I × J → E} (h : GainBounds Y Z)
    (a b : I × J) :
    ‖holonomy (gain Y Z) (.inl a) (.inl b) hub‖ ≤ 1 := by
  by_cases hab : a.1 = b.1
  · have he : holonomy (gain Y Z) (.inl a) (.inl b) hub =
        -(Y a - Y b - (1 / 2 : ℝ) • (Z a - Z b)) := by
      simp only [holonomy, gain, hub, if_pos hab]
      module
    rw [he, norm_neg]
    exact h.hubWithin a b hab
  · have he : holonomy (gain Y Z) (.inl a) (.inl b) hub =
        -((1 / 2 : ℝ) • (Y a - Y b)) := by
      simp only [holonomy, gain, hub, if_neg hab]
      module
    rw [he, norm_neg]
    exact half_norm_le (h.across a b hab)

private theorem tip_triangle_cap {Y Z : I × J → E} (h : GainBounds Y Z)
    (a b : I × J) (i : I) (ha : a.1 = i) (hb : b.1 = i) :
    ‖holonomy (gain Y Z) (.inl a) (.inl b) (tip i)‖ ≤ 1 := by
  have hab := ha.trans hb.symm
  have he : holonomy (gain Y Z) (.inl a) (.inl b) (tip i) =
      -((1 / 2 : ℝ) • (Z a - Z b)) := by
    simp only [holonomy, gain, tip, if_pos hab]
    module
  rw [he, norm_neg]
  exact half_norm_le (h.within a b hab)

private theorem mixed_triangle_cap {Y Z : I × J → E} (h : GainBounds Y Z)
    (a : I × J) (i : I) :
    ‖holonomy (gain Y Z) (.inl a) hub (tip i)‖ ≤ 1 := by
  simpa [holonomy, gain, hub, tip, norm_sub_rev] using h.displacement a

private theorem norm_holonomy_swap {V : Type*} (g : V → V → E) (hg : Skew g)
    (a b c : V) : ‖holonomy g b a c‖ = ‖holonomy g a b c‖ := by
  have he : holonomy g b a c = -holonomy g a b c := by
    simp only [holonomy, hg a b]
    abel
  rw [he, norm_neg]

/-- The template gain has curl at most one on every graph triangle. -/
theorem gain_triangle_cap {Y Z : I × J → E} (h : GainBounds Y Z)
    (a b c : Vertex I J) (ht : Triangle (graph I J) a b c) :
    ‖holonomy (gain Y Z) a b c‖ ≤ 1 := by
  have hs := gain_skew Y Z
  rcases a with a | (_ | a) <;>
    rcases b with b | (_ | b) <;>
    rcases c with c | (_ | c)
  all_goals
    simp only [Triangle, graph, adjacent] at ht
  all_goals
    first
    | exact (False.elim ht.1)
    | exact (False.elim ht.2.1)
    | exact (False.elim ht.2.2)
    | exact old_triangle_cap h _ _ _
    | exact hub_triangle_cap h _ _
    | exact tip_triangle_cap h _ _ _ (by aesop) (by aesop)
    | exact mixed_triangle_cap h _ _
    | rw [holonomy_rotate (gain Y Z) hs]
      exact hub_triangle_cap h _ _
    | rw [holonomy_rotate (gain Y Z) hs]
      exact tip_triangle_cap h _ _ _ (by aesop) (by aesop)
    | rw [holonomy_rotate (gain Y Z) hs]
      exact mixed_triangle_cap h _ _
    | rw [← holonomy_rotate (gain Y Z) hs]
      exact hub_triangle_cap h _ _
    | rw [← holonomy_rotate (gain Y Z) hs]
      exact tip_triangle_cap h _ _ _ (by aesop) (by aesop)
    | rw [← holonomy_rotate (gain Y Z) hs]
      exact mixed_triangle_cap h _ _
    | rw [norm_holonomy_swap (gain Y Z) hs]
      exact mixed_triangle_cap h _ _
    | rw [norm_holonomy_swap (gain Y Z) hs, holonomy_rotate (gain Y Z) hs]
      exact mixed_triangle_cap h _ _
    | rw [norm_holonomy_swap (gain Y Z) hs, ← holonomy_rotate (gain Y Z) hs]
      exact mixed_triangle_cap h _ _

end Gains

section Flows

variable {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unnormalized flow avoids divisions by the label counts. -/
noncomputable def flow (f : I → Dual E) (h : J → Dual E) (t : ℝ) :
    Vertex I J → Vertex I J → Dual E
  | .inl a, .inr (some i) => if a.1 = i then h a.2 + t • f a.1 else 0
  | .inr (some i), .inl a => if a.1 = i then -(h a.2 + t • f a.1) else 0
  | .inr none, .inr (some i) => -(Fintype.card J : ℝ) • (t • f i)
  | .inr (some i), .inr none => (Fintype.card J : ℝ) • (t • f i)
  | _, _ => 0

theorem flow_skew (f : I → Dual E) (h : J → Dual E) (t : ℝ) :
    Skew (flow f h t) := by
  rintro (a | (_ | a)) (b | (_ | b)) <;> simp [flow]
  all_goals split_ifs <;> simp

theorem flow_supported (f : I → Dual E) (h : J → Dual E) (t : ℝ) :
    PinnedFlow.Supported (graph I J) (flow f h t) := by
  rintro (a | (_ | a)) (b | (_ | b)) hab <;>
    simp only [graph, adjacent] at hab <;> simp_all [flow]

theorem flow_old_old (f : I → Dual E) (h : J → Dual E) (t : ℝ) (a b : I × J) :
    flow f h t (.inl a) (.inl b) = 0 := rfl

theorem flow_tip_balance (f : I → Dual E) (h : J → Dual E) (t : ℝ)
    (hh : ∑ j, h j = 0) (i : I) :
    PinnedFlow.divergence (flow f h t) (tip i) = 0 := by
  classical
  simp [PinnedFlow.divergence, tip, flow, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, hh, ← Finset.sum_smul, Nat.cast_smul_eq_nsmul]

theorem flow_hub_balance (f : I → Dual E) (h : J → Dual E) (t : ℝ)
    (hf : ∑ i, f i = 0) :
    PinnedFlow.divergence (flow f h t) hub = 0 := by
  simp [PinnedFlow.divergence, hub, flow, Fintype.sum_sum_type,
    Fintype.sum_option, ← Finset.smul_sum, ← Finset.sum_smul, hf]

theorem flow_fresh_balance (f : I → Dual E) (h : J → Dual E) (t : ℝ)
    (hf : ∑ i, f i = 0) (hh : ∑ j, h j = 0) (v : Option I) :
    PinnedFlow.divergence (flow f h t) (.inr v) = 0 := by
  cases v with
  | none => exact flow_hub_balance f h t hf
  | some i => exact flow_tip_balance f h t hh i

/-- The two orientations of each edge have the same mass. -/
theorem flow_mass (f : I → Dual E) (h : J → Dual E) (t : ℝ) :
    PinnedFlow.mass (flow f h t) =
      (∑ i, ∑ j, ‖h j + t • f i‖) +
        ∑ i, ‖(Fintype.card J : ℝ) • (t • f i)‖ := by
  have hspoke (i : I) :
      (∑ a : I, ∑ j : J, if a = i then ‖h j + t • f a‖ else 0) =
        ∑ j : J, ‖h j + t • f i‖ := by
    rw [Finset.sum_comm]
    simp
  simp only [PinnedFlow.mass, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type, flow, hspoke, apply_ite (fun x : Dual E => ‖x‖),
    norm_neg, norm_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const_zero, add_zero, zero_add, neg_smul]
  ring

/-- A constant mixed dual norm gives the exact finite flow mass. -/
theorem flow_mass_eq (f : I → Dual E) (h : J → Dual E) {t A : ℝ}
    (ht : 0 ≤ t) (hf : ∀ i, ‖f i‖ = 1)
    (hmix : ∀ i j, ‖h j + t • f i‖ = A) :
    PinnedFlow.mass (flow f h t) =
      (Fintype.card I : ℝ) * Fintype.card J * (A + t) := by
  rw [flow_mass]
  simp only [hmix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    norm_smul, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg ht, hf, mul_one]
  ring

theorem flow_pairing (Y Z : I × J → E) (f : I → Dual E) (h : J → Dual E) (t : ℝ) :
    PinnedFlow.pairing (flow f h t) (gain Y Z) =
      ∑ i, ∑ j, (h j + t • f i) (Z (i, j)) := by
  have hin (a i : I) (j : J) :
      -(if a = i then -(h j + t • f a) else 0) (Z (a, j)) =
        if a = i then (h j + t • f a) (Z (a, j)) else 0 := by
    split_ifs <;> simp
  have hout (a i : I) (j : J) :
      (if a = i then h j + t • f a else 0) (Z (a, j)) =
        if a = i then (h j + t • f a) (Z (a, j)) else 0 := by
    split_ifs <;> simp
  have hspoke (i : I) :
      (∑ a : I, ∑ j : J, -(if a = i then -(h j + t • f a) else 0) (Z (a, j))) =
        ∑ j : J, (h j + t • f i) (Z (i, j)) := by
    rw [Finset.sum_comm]
    simp only [hin, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [PinnedFlow.pairing, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type, flow, gain, map_zero, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.neg_apply, map_neg, neg_neg, neg_zero, Finset.sum_add_distrib,
    hspoke, hout, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

/-- Matching contacts and zero cross pairings give the exact numerator. -/
theorem flow_pairing_eq (x : I → E) (u : J → E) (f : I → Dual E) (h : J → Dual E)
    (t W k Z H : ℝ)
    (hfx : ∀ i, f i (x i) = H) (hhu : ∀ j, h j (u j) = H)
    (hfu : ∀ i j, f i (u j) = 0) (hhx : ∀ i j, h j (x i) = 0) :
    PinnedFlow.pairing (flow f h t)
      (gain (fun a => W • x a.1 + k • u a.2) (fun a => Z • x a.1 + u a.2)) =
      (Fintype.card I : ℝ) * Fintype.card J * (H * (1 + t * Z)) := by
  rw [flow_pairing]
  simp only [ContinuousLinearMap.add_apply, map_add, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hfx, hhu, hfu, hhx,
    mul_zero, zero_add, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Norm bounds, rather than norm equalities, suffice for a strict certificate. -/
theorem flow_mass_le (f : I → Dual E) (h : J → Dual E) {t A : ℝ}
    (ht : 0 ≤ t) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hmix : ∀ i j, ‖h j + t • f i‖ ≤ A) :
    PinnedFlow.mass (flow f h t) ≤
      (Fintype.card I : ℝ) * Fintype.card J * (A + t) := by
  rw [flow_mass]
  have h1 : (∑ i, ∑ j, ‖h j + t • f i‖) ≤
      (Fintype.card I : ℝ) * Fintype.card J * A := by
    calc
      _ ≤ ∑ _i : I, ∑ _j : J, A :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmix i j
      _ = _ := by simp; ring
  have h2 : (∑ i, ‖(Fintype.card J : ℝ) • (t • f i)‖) ≤
      (Fintype.card I : ℝ) * Fintype.card J * t := by
    calc
      _ ≤ ∑ _i : I, (Fintype.card J : ℝ) * t := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Nat.abs_cast, abs_of_nonneg ht]
        nlinarith [hf i, mul_nonneg (Nat.cast_nonneg (Fintype.card J)) ht]
      _ = _ := by simp; ring
  nlinarith

/-- The finite template has a strict numerator-to-mass comparison.
The contact hypotheses refer to the actual continuous linear functionals. -/
theorem strict_flow_comparison [Nonempty I] [Nonempty J]
    (x : I → E) (u : J → E) (f : I → Dual E) (h : J → Dual E)
    {t W k Z H A ρ : ℝ}
    (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hfx : ∀ i, f i (x i) = H) (hhu : ∀ j, h j (u j) = H)
    (hfu : ∀ i j, f i (u j) = 0) (hhx : ∀ i j, h j (x i) = 0)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hmix : ∀ i j, ‖h j + t • f i‖ ≤ A)
    (hstrict : ρ * (A + t) < H * (1 + t * Z)) :
    ρ * PinnedFlow.mass (flow f h t) <
      PinnedFlow.pairing (flow f h t)
        (gain (fun a => W • x a.1 + k • u a.2) (fun a => Z • x a.1 + u a.2)) := by
  rw [flow_pairing_eq x u f h t W k Z H hfx hhu hfu hhx]
  have hcard : 0 < (Fintype.card I : ℝ) * Fintype.card J := by
    exact mul_pos (by exact_mod_cast Fintype.card_pos)
      (by exact_mod_cast Fintype.card_pos)
  calc
    _ ≤ ρ * ((Fintype.card I : ℝ) * Fintype.card J * (A + t)) :=
      mul_le_mul_of_nonneg_left (flow_mass_le f h ht hf hmix) hρ
    _ < _ := by nlinarith [mul_lt_mul_of_pos_left hstrict hcard]

/-- A positive numerator forces positive mass on the finite supported flow. -/
theorem flow_mass_pos [Nonempty I] [Nonempty J]
    (f : I → Dual E) (h : J → Dual E) {t : ℝ}
    (hmix : ∀ i j, 0 < ‖h j + t • f i‖) :
    0 < PinnedFlow.mass (flow f h t) := by
  rw [flow_mass]
  have hp : 0 < ∑ i, ∑ j, ‖h j + t • f i‖ :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hmix i j) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hs : 0 ≤ ∑ i, ‖(Fintype.card J : ℝ) • (t • f i)‖ := by positivity
  linarith

end Flows

section FiniteLp

variable {K : Type*} [Fintype K]
variable {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

abbrev Space (p : ℝ) (K : Type*) := PiLp (ENNReal.ofReal p) (fun _ : K => ℝ)

/-- A dual functional on the actual finite ell-p space. -/
noncomputable def coordinateDual (c : K → ℝ) : Dual (Space p K) :=
  ∑ a, c a • PiLp.proj (ENNReal.ofReal p) (fun _ : K => ℝ) a

theorem coordinateDual_apply (c : K → ℝ) (v : Space p K) :
    coordinateDual (p := p) c v = ∑ a, c a * v a := by
  simp [coordinateDual, ContinuousLinearMap.sum_apply, smul_eq_mul]

/-- Hölder bounds the operator norm in the original finite ell-p norm. -/
theorem coordinateDual_norm_le (hpq : p.HolderConjugate q) (c : K → ℝ) :
    ‖coordinateDual (p := p) c‖ ≤
      ‖(WithLp.toLp (ENNReal.ofReal q) c : Space q K)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [coordinateDual_apply, Real.norm_eq_abs]
  have habs : |∑ a, c a * v a| ≤ ∑ a, |c a| * |v a| := by
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun a => c a * v a) Finset.univ
  have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
    (f := fun a => |c a|) (g := fun a => |v a|) hpq.symm
  simp only [abs_abs] at hholder
  have hp : 0 < (ENNReal.ofReal p).toReal := by
    simpa only [ENNReal.toReal_ofReal hpq.pos.le] using hpq.pos
  have hq : 0 < (ENNReal.ofReal q).toReal := by
    simpa only [ENNReal.toReal_ofReal hpq.symm.pos.le] using hpq.symm.pos
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hq]
  simpa only [ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le,
    Real.norm_eq_abs, PiLp.toLp_apply] using habs.trans hholder

/-- The finite array is shared by the gain and the dual flow. -/
theorem finite_lp_flow_certificate {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (Y Z : I × J → Space p K)
    (f : I → Dual (Space p K)) (h : J → Dual (Space p K)) (t : ℝ)
    (hg : GainBounds Y Z) (hf : ∑ i, f i = 0) (hh : ∑ j, h j = 0) :
    Skew (gain Y Z) ∧
      (∀ a b c, Triangle (graph I J) a b c → ‖holonomy (gain Y Z) a b c‖ ≤ 1) ∧
      PinnedFlow.Supported (graph I J) (flow f h t) ∧
      Skew (flow f h t) ∧
      (∀ v : Option I, PinnedFlow.divergence (flow f h t) (.inr v) = 0) := by
  exact ⟨gain_skew Y Z, gain_triangle_cap hg, flow_supported f h t,
    flow_skew f h t, flow_fresh_balance f h t hf hh⟩

end FiniteLp

section DisjointNorm
variable {K : Type*} [Fintype K] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem sum_power_eq_norm_power (hp : 0 < p) (v : Space p K) :
    ∑ a, |v a| ^ p = ‖v‖ ^ p := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa only [ENNReal.toReal_ofReal hp.le] using hp
  rw [PiLp.norm_eq_sum hp']
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, one_div]
  rw [Real.rpow_inv_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (v i)) p) hp.ne']

/-- Disjoint coordinate supports give the exact p-th power identity. -/
theorem disjoint_norm_power (hp : 0 < p) (v w : Space p K) (a b : ℝ)
    (hd : ∀ k, v k = 0 ∨ w k = 0) :
    ‖a • v + b • w‖ ^ p = |a| ^ p * ‖v‖ ^ p + |b| ^ p * ‖w‖ ^ p := by
  simp only [← sum_power_eq_norm_power hp]
  have he (k : K) :
      |(a • v + b • w) k| ^ p =
        |a| ^ p * |v k| ^ p + |b| ^ p * |w k| ^ p := by
    rcases hd k with hv | hw
    · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.zero_rpow hp.ne']
    · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem disjoint_combination_bound (hp : 0 < p) (v w : Space p K)
    {a b U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hv : ‖v‖ ≤ U) (hw : ‖w‖ ≤ U)
    (hd : ∀ k, v k = 0 ∨ w k = 0)
    (hc : (|a| * U) ^ p + (|b| * U) ^ p ≤ R ^ p) :
    ‖a • v + b • w‖ ≤ R := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) hR hp).mp
  rw [disjoint_norm_power hp v w a b hd]
  calc
    _ ≤ |a| ^ p * U ^ p + |b| ^ p * U ^ p := by
      gcongr
    _ = (|a| * U) ^ p + (|b| * U) ^ p := by
      rw [Real.mul_rpow (abs_nonneg a) hU, Real.mul_rpow (abs_nonneg b) hU]
    _ ≤ _ := hc

end DisjointNorm
section SignedPairs
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Ordered-pair coordinates duplicate the unordered-pair construction isometrically
after its normalization. Diagonal coordinates are zero. -/
def pairRow (i : I) (a : I × I) : ℝ :=
  (if i = a.1 then 1 else 0) - (if i = a.2 then 1 else 0)

theorem pairRow_sum (a : I × I) : ∑ i, pairRow i a = 0 := by
  simp [pairRow, Finset.sum_sub_distrib]

private theorem pairRow_power {p : ℝ} (hp : 0 < p) (i a b : I) :
    |pairRow i (a, b)| ^ p =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) -
        2 * (if i = a then 1 else 0) * (if i = b then 1 else 0) := by
  change |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)| ^ p = _
  split_ifs <;> norm_num [Real.zero_rpow hp.ne']

theorem pairRow_power_sum {p : ℝ} (hp : 0 < p) (i : I) :
    ∑ a : I × I, |pairRow i a| ^ p = 2 * (Fintype.card I : ℝ) - 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [pairRow_power hp]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  ring

private theorem pairRow_sub_power {p : ℝ} (hp : 0 < p)
    {i j : I} (hij : i ≠ j) (a b : I) :
    |pairRow i (a, b) - pairRow j (a, b)| ^ p =
      ((if i = a then 1 else 0) + (if j = a then 1 else 0)) +
      ((if i = b then 1 else 0) + (if j = b then 1 else 0)) -
      2 * ((if i = a then 1 else 0) + (if j = a then 1 else 0)) *
        ((if i = b then 1 else 0) + (if j = b then 1 else 0)) +
      (2 : ℝ) ^ p *
        ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
          (if j = a then 1 else 0) * (if i = b then 1 else 0)) := by
  by_cases hia : i = a <;> by_cases hja : j = a <;>
    by_cases hib : i = b <;> by_cases hjb : j = b <;>
    simp_all [pairRow, Real.zero_rpow hp.ne']
  all_goals ring

/-- Each pair of rows differs by two at two coordinates and by one at
four times the number of remaining labels. -/
theorem pairRow_sub_power_sum {p : ℝ} (hp : 0 < p) {i j : I} (hij : i ≠ j) :
    ∑ a : I × I, |pairRow i a - pairRow j a| ^ p =
      4 * (Fintype.card I : ℝ) - 8 + 2 * (2 : ℝ) ^ p := by
  rw [Fintype.sum_prod_type]
  simp_rw [pairRow_sub_power hp hij, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp [Finset.sum_add_distrib, ← Finset.sum_mul, nsmul_eq_mul]
  ring_nf
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

abbrev PairCoordinates (I : Type*) := (I × I) ⊕ (I × I)

/-- The two copies of the signed-pair list occupy disjoint coordinate blocks. -/
def pairCoefficient (b : Bool) (i : I) : PairCoordinates I → ℝ
  | .inl a => if b then 0 else pairRow i a
  | .inr a => if b then pairRow i a else 0

noncomputable def pairSite (b : Bool) (i : I) : Space p (PairCoordinates I) :=
  WithLp.toLp (ENNReal.ofReal p) (pairCoefficient b i)

theorem pairSite_norm (hp : 0 < p) (b : Bool) (i : I) :
    ‖pairSite (p := p) b i‖ =
      (2 * (Fintype.card I : ℝ) - 2) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [PiLp.norm_eq_sum hp']
  cases b <;>
    simp [pairSite, pairCoefficient, Fintype.sum_sum_type, ENNReal.toReal_ofReal hp.le,
      Real.norm_eq_abs, Real.zero_rpow hp.ne', pairRow_power_sum hp]

theorem pairSite_sub_norm (hp : 0 < p) (b : Bool) {i j : I} (hij : i ≠ j) :
    ‖pairSite (p := p) b i - pairSite b j‖ =
      (4 * (Fintype.card I : ℝ) - 8 + 2 * (2 : ℝ) ^ p) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [PiLp.norm_eq_sum hp']
  cases b <;>
    simp [pairSite, pairCoefficient, Fintype.sum_sum_type, ENNReal.toReal_ofReal hp.le,
      PiLp.sub_apply, Real.norm_eq_abs, Real.zero_rpow hp.ne',
      pairRow_sub_power_sum hp hij]

noncomputable def pairScale (p : ℝ) (r : ℕ) : ℝ :=
  2 / (4 * (r : ℝ) - 8 + 2 * (2 : ℝ) ^ p) ^ (1 / p)

noncomputable def normalizedPairSite (b : Bool) (i : I) :
    Space p (PairCoordinates I) :=
  pairScale p (Fintype.card I) • pairSite b i

/-- Every normalized list is a genuine finite diameter-two ell-p specimen. -/
theorem normalizedPairSite_diameter (hp : 0 < p) (hr : 2 ≤ Fintype.card I)
    (b : Bool) (i j : I) :
    ‖normalizedPairSite (p := p) b i - normalizedPairSite b j‖ ≤ 2 := by
  by_cases hij : i = j
  · subst j
    simp
  · have hr' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hr
    have hD : 0 < 4 * (Fintype.card I : ℝ) - 8 + 2 * (2 : ℝ) ^ p := by
      have hpow := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p
      linarith
    have hroot := Real.rpow_pos_of_pos hD (1 / p)
    rw [normalizedPairSite, normalizedPairSite, ← smul_sub, norm_smul,
      Real.norm_eq_abs, pairSite_sub_norm hp b hij, pairScale,
      abs_of_pos (div_pos (by norm_num) hroot), div_mul_cancel₀ _ hroot.ne']

theorem normalizedPairSite_norm (hp : 0 < p) (b : Bool) (i : I) :
    ‖normalizedPairSite (p := p) b i‖ =
      |pairScale p (Fintype.card I)| *
        (2 * (Fintype.card I : ℝ) - 2) ^ (1 / p) := by
  rw [normalizedPairSite, norm_smul, Real.norm_eq_abs, pairSite_norm hp]

/-- Each coordinate column of a signed-pair list has zero sum. -/
theorem pairCoefficient_sum (b : Bool) (a : PairCoordinates I) :
    ∑ i, pairCoefficient b i a = 0 := by
  cases b <;> cases a <;> simp [pairCoefficient, pairRow_sum]

theorem pairCoefficient_square_sum (b : Bool) (i : I) :
    ∑ a, pairCoefficient b i a * pairCoefficient b i a =
      2 * (Fintype.card I : ℝ) - 2 := by
  have h := pairRow_power_sum (p := (2 : ℝ)) (by norm_num) i
  simp only [Real.rpow_two, sq_abs, pow_two] at h
  cases b <;> simpa [pairCoefficient, Fintype.sum_sum_type] using h

theorem pairCoefficient_cross (i j : I) (a : PairCoordinates I) :
    pairCoefficient false i a * pairCoefficient true j a = 0 := by
  cases a <;> simp [pairCoefficient]

theorem pairCoefficient_mix_power {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) (i j : I) :
    ∑ a, |pairCoefficient true j a + t * pairCoefficient false i a| ^ q =
      (1 + t ^ q) * (2 * (Fintype.card I : ℝ) - 2) := by
  simp only [Fintype.sum_sum_type, pairCoefficient, Bool.false_eq_true, if_false,
    if_true, zero_add, mul_zero, add_zero, abs_mul]
  simp_rw [Real.mul_rpow (abs_nonneg t) (abs_nonneg _), abs_of_nonneg ht]
  rw [← Finset.mul_sum, pairRow_power_sum hq, pairRow_power_sum hq]
  ring

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- The coordinate duals are normalized in their true conjugate ell-q norm. -/
noncomputable def pairDual (q : ℝ) (b : Bool) (i : I) : Dual (Space p (PairCoordinates I)) :=
  (2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) •
    coordinateDual (pairCoefficient b i)

private theorem pair_count_pos (hr : 2 ≤ Fintype.card I) :
    0 < 2 * (Fintype.card I : ℝ) - 2 := by
  have hr' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  linarith

theorem pairDual_norm_le (hpq : p.HolderConjugate q) (hr : 2 ≤ Fintype.card I)
    (b : Bool) (i : I) :
    ‖pairDual (p := p) q b i‖ ≤ 1 := by
  have hc := pair_count_pos hr
  have hw := Real.rpow_pos_of_pos hc (-(1 / q))
  rw [pairDual, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  calc
    _ ≤ (2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) *
        ‖pairSite (p := q) b i‖ :=
      mul_le_mul_of_nonneg_left (coordinateDual_norm_le hpq _) hw.le
    _ = 1 := by
      rw [pairSite_norm hpq.symm.pos, ← Real.rpow_add hc]
      simp

theorem pairDual_sum (q : ℝ) (b : Bool) :
    ∑ i : I, pairDual (p := p) q b i = 0 := by
  ext v
  simp only [ContinuousLinearMap.sum_apply, pairDual,
    ContinuousLinearMap.smul_apply, smul_eq_mul, coordinateDual_apply,
    ContinuousLinearMap.zero_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, pairCoefficient_sum, zero_mul]
  simp

theorem pairDual_contact (hpq : p.HolderConjugate q) (hr : 2 ≤ Fintype.card I)
    (b : Bool) (i : I) :
    pairDual (p := p) q b i (normalizedPairSite b i) =
      pairScale p (Fintype.card I) *
        (2 * (Fintype.card I : ℝ) - 2) ^ (1 / p) := by
  have hc := pair_count_pos hr
  have he : -(1 / q) + 1 = 1 / p := by
    have hh := hpq.one_div_add_one_div
    linarith
  simp only [pairDual, ContinuousLinearMap.smul_apply, smul_eq_mul,
    normalizedPairSite, map_smul, coordinateDual_apply, pairSite,
    PiLp.toLp_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [pairCoefficient_square_sum]
  calc
    _ = pairScale p (Fintype.card I) *
        ((2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) *
          (2 * (Fintype.card I : ℝ) - 2) ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hc, he]

theorem pairDual_cross (q : ℝ) (i j : I) :
    pairDual (p := p) q false i (normalizedPairSite true j) = 0 ∧
      pairDual (p := p) q true j (normalizedPairSite false i) = 0 := by
  constructor <;>
    simp [pairDual, normalizedPairSite, coordinateDual_apply,
      pairSite, pairCoefficient, Fintype.sum_sum_type]

/-- The mixed dual mass is bounded by the disjoint spoke function. -/
theorem pairDual_mix_norm_le (hpq : p.HolderConjugate q) (hr : 2 ≤ Fintype.card I)
    {t : ℝ} (ht : 0 ≤ t) (i j : I) :
    ‖pairDual (p := p) q true j + t • pairDual q false i‖ ≤ disjointSpoke q t := by
  let c := fun a => pairCoefficient true j a + t * pairCoefficient false i a
  have he : pairDual (p := p) q true j + t • pairDual q false i =
      (2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) •
        coordinateDual (p := p) c := by
    ext v
    simp only [pairDual, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      coordinateDual_apply, smul_eq_mul, c, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hc := pair_count_pos hr
  have hw := Real.rpow_pos_of_pos hc (-(1 / q))
  have hq : 0 < (ENNReal.ofReal q).toReal := by
    simpa [ENNReal.toReal_ofReal hpq.symm.pos.le] using hpq.symm.pos
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  calc
    _ ≤ (2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) *
        ‖(WithLp.toLp (ENNReal.ofReal q) c : Space q (PairCoordinates I))‖ :=
      mul_le_mul_of_nonneg_left (coordinateDual_norm_le hpq c) hw.le
    _ = disjointSpoke q t := by
      rw [PiLp.norm_eq_sum hq]
      simp only [ENNReal.toReal_ofReal hpq.symm.pos.le, Real.norm_eq_abs, PiLp.toLp_apply]
      change (2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) *
        (∑ a, |pairCoefficient true j a + t * pairCoefficient false i a| ^ q) ^ (1 / q) = _
      rw [pairCoefficient_mix_power hpq.symm.pos ht,
        Real.mul_rpow (by positivity) hc.le]
      unfold disjointSpoke
      calc
        _ = ((2 * (Fintype.card I : ℝ) - 2) ^ (-(1 / q)) *
            (2 * (Fintype.card I : ℝ) - 2) ^ (1 / q)) *
            (1 + t ^ q) ^ (1 / q) := by ring
        _ = _ := by rw [← Real.rpow_add hc]; simp

theorem normalizedPairSite_norm_le_two (hp : 0 < p) (hr : 2 ≤ Fintype.card I)
    (b : Bool) (i : I) : ‖normalizedPairSite (p := p) b i‖ ≤ 2 := by
  have hr' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  have hpow : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hC := pair_count_pos hr
  have hD : 0 < 4 * (Fintype.card I : ℝ) - 8 + 2 * (2 : ℝ) ^ p := by linarith
  have hroot := Real.rpow_pos_of_pos hD (1 / p)
  have hle : (2 * (Fintype.card I : ℝ) - 2) ^ (1 / p) ≤
      (4 * (Fintype.card I : ℝ) - 8 + 2 * (2 : ℝ) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow hC.le (by linarith) (by positivity)
  rw [normalizedPairSite_norm hp, pairScale, abs_of_pos (div_pos (by norm_num) hroot)]
  exact (mul_le_mul_of_nonneg_left hle (div_nonneg (by norm_num) hroot.le)).trans_eq
    (div_mul_cancel₀ _ hroot.ne')

/-- The upper-exponent signed-pair lists satisfy every old-edge and curl budget. -/
theorem signedPair_gain_bounds (hp : 2 ≤ p) (hr : 2 ≤ Fintype.card I) :
    GainBounds
      (fun a : I × I => (7 / 10 : ℝ) • normalizedPairSite (p := p) false a.1 +
        (13 / 20 : ℝ) • normalizedPairSite true a.2)
      (fun a : I × I => (26 / 25 : ℝ) • normalizedPairSite (p := p) false a.1 +
        normalizedPairSite true a.2) := by
  have hp0 : 0 < p := by linarith
  let x := normalizedPairSite (p := p) false (I := I)
  let u := normalizedPairSite (p := p) true (I := I)
  have hdiam (b : Bool) (i j : I) := normalizedPairSite_diameter hp0 hr b i j
  have hnorm (b : Bool) (i : I) := normalizedPairSite_norm_le_two hp0 hr b i
  have hd (i j k l : I) (a : PairCoordinates I) :
      (x i - x j) a = 0 ∨ (u k - u l) a = 0 := by
    cases a <;> simp [x, u, normalizedPairSite, pairSite, pairCoefficient]
  have hd' (i j : I) (a : PairCoordinates I) : x i a = 0 ∨ u j a = 0 := by
    cases a <;> simp [x, u, normalizedPairSite, pairSite, pairCoefficient]
  constructor
  · intro a b _
    have he : (7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2 -
        ((7 / 10 : ℝ) • x b.1 + (13 / 20 : ℝ) • u b.2) =
        (7 / 10 : ℝ) • (x a.1 - x b.1) + (13 / 20 : ℝ) • (u a.2 - u b.2) := by module
    change ‖(7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2 -
      ((7 / 10 : ℝ) • x b.1 + (13 / 20 : ℝ) • u b.2)‖ ≤ 2
    rw [he]
    apply disjoint_combination_bound hp0 _ _ (by norm_num) (by norm_num)
      (hdiam false _ _) (hdiam true _ _) (hd _ _ _ _)
    have hc := disjoint_cross_budget hp
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 13 / 20)]
    rw [Real.mul_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_right hc
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p)]
  · intro a b hab
    have he : (26 / 25 : ℝ) • x a.1 + u a.2 - ((26 / 25 : ℝ) • x b.1 + u b.2) =
        u a.2 - u b.2 := by rw [hab]; module
    change ‖(26 / 25 : ℝ) • x a.1 + u a.2 - ((26 / 25 : ℝ) • x b.1 + u b.2)‖ ≤ 2
    rw [he]
    exact hdiam true _ _
  · intro a b hab
    have he : (7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2 -
        ((7 / 10 : ℝ) • x b.1 + (13 / 20 : ℝ) • u b.2) -
        (1 / 2 : ℝ) • ((26 / 25 : ℝ) • x a.1 + u a.2 -
          ((26 / 25 : ℝ) • x b.1 + u b.2)) =
        (3 / 20 : ℝ) • (u a.2 - u b.2) := by rw [hab]; module
    change ‖(7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2 -
        ((7 / 10 : ℝ) • x b.1 + (13 / 20 : ℝ) • u b.2) -
        (1 / 2 : ℝ) • ((26 / 25 : ℝ) • x a.1 + u a.2 -
          ((26 / 25 : ℝ) • x b.1 + u b.2))‖ ≤ 1
    rw [he, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [hdiam true a.2 b.2]
  · intro a
    have he : (26 / 25 : ℝ) • x a.1 + u a.2 -
        ((7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2) =
        (17 / 50 : ℝ) • x a.1 + (7 / 20 : ℝ) • u a.2 := by module
    change ‖(26 / 25 : ℝ) • x a.1 + u a.2 -
        ((7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2)‖ ≤ 1
    rw [he]
    apply disjoint_combination_bound hp0 _ _ (by norm_num) (by norm_num)
      (hnorm false _) (hnorm true _) (hd' _ _)
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 17 / 50),
      abs_of_pos (by norm_num : (0 : ℝ) < 7 / 20), Real.one_rpow]
    norm_num only [show (17 / 50 : ℝ) * 2 = 17 / 25 by norm_num,
      show (7 / 20 : ℝ) * 2 = 7 / 10 by norm_num]
    exact (disjoint_displacement_budget hp).le

/-- A finite signed-pair template crosses the upper-exponent Jung threshold.
The mass and pairing are those of the actual supported dual flow. -/
theorem exists_signedPair_strict_flow (hp : 2 ≤ p) (hpq : p.HolderConjugate q) :
    ∃ (r : ℕ) (t : ℝ),
      let x := normalizedPairSite (p := p) false (I := Fin r)
      let u := normalizedPairSite (p := p) true (I := Fin r)
      let f := pairDual (p := p) q false (I := Fin r)
      let h := pairDual (p := p) q true (I := Fin r)
      let g := gain (fun a => (7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • u a.2)
        (fun a => (26 / 25 : ℝ) • x a.1 + u a.2)
      2 ≤ r ∧ 0 < t ∧ t < 1 ∧
        (∀ a b c, Triangle (graph (Fin r) (Fin r)) a b c → ‖holonomy g a b c‖ ≤ 1) ∧
        (∀ v : Option (Fin r), PinnedFlow.divergence (flow f h t) (.inr v) = 0) ∧
        0 < PinnedFlow.mass (flow f h t) ∧
        (2 : ℝ) ^ (1 / min p q) <
          PinnedFlow.pairing (flow f h t) g / PinnedFlow.mass (flow f h t) := by
  obtain ⟨r, t, hr, ht, ht1, hstrict⟩ := exists_signedPair_scalar_crossing p
    hpq.symm.lt (show (1 : ℝ) < 26 / 25 by norm_num)
  have hr' : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  letI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hC : 0 < 2 * (r : ℝ) - 2 := by
    have h := pair_count_pos hr'; simpa using h
  have hD : 0 < 4 * (r : ℝ) - 8 + 2 * (2 : ℝ) ^ p := by
    have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hpow := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p
    linarith
  have hH : 0 < pairScale p r * (2 * (r : ℝ) - 2) ^ (1 / p) := by
    unfold pairScale
    exact mul_pos (div_pos (by norm_num) (Real.rpow_pos_of_pos hD _))
      (Real.rpow_pos_of_pos hC _)
  have hmixpos (i j : Fin r) :
      0 < ‖pairDual (p := p) q true j + t • pairDual q false i‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := congrArg (fun F : Dual (Space p (PairCoordinates (Fin r))) =>
      F (normalizedPairSite true j)) hz
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul] at he
    rw [pairDual_contact hpq hr' true j, (pairDual_cross (p := p) q i j).1,
      mul_zero, add_zero] at he
    simp only [Fintype.card_fin] at he
    linarith
  have hM := flow_mass_pos (pairDual (p := p) q false (I := Fin r))
    (pairDual (p := p) q true (I := Fin r)) hmixpos
  refine ⟨r, t, hr, ht, ht1, ?_, ?_, hM, ?_⟩
  · exact gain_triangle_cap (signedPair_gain_bounds hp hr')
  · exact flow_fresh_balance _ _ t (pairDual_sum q false) (pairDual_sum q true)
  · rw [upper_jung_exponent hp hpq]
    apply (lt_div_iff₀ hM).mpr
    apply strict_flow_comparison _ _ _ _ ht.le
      (Real.rpow_nonneg (by norm_num) _)
      (pairDual_contact hpq hr' false) (pairDual_contact hpq hr' true)
      (fun i j => (pairDual_cross (p := p) q i j).1)
      (fun i j => (pairDual_cross (p := p) q i j).2)
      (pairDual_norm_le hpq hr' false)
      (fun i j => pairDual_mix_norm_le hpq hr' ht.le i j)
    simpa only [signedPairRadius, pairScale, Fintype.card_fin] using hstrict

end SignedPairs

end SimpleGraph.PinnedLp
