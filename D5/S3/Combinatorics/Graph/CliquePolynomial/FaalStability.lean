/- GID: D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CliquePolynomial/FaalStability
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim; result=D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result; claim=D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim
   digest: Real stability is equivalent to an empty mark and real-rootedness, and neither graph condition is necessary. -/

/-
proof_shape: realStable_C_B_iff: content.
escape_witness: exists_upper_root_slice constructs an upper-half-plane zero at y = i
for each nonempty mark, using the linear coefficient and the logarithmic derivative.
admission_basis: escape-witness.

proof_shape: claim: definition of the two necessity implications, consumed by result.
proof_shape: result: content after inlining the witness proofs.
escape_witness: the explicit stable four-cycle and two-vertex edgeless graph witnesses.
admission_basis: open-problem-resolution (#41996, Open Problem 1, first question).

Direct frozen dependencies: FaalNonStable.C_B, FaalNonStable.RealStable,
FaalNonStable.RConnected, FaalNonStable.Chordal and FaalNonStable.HasChord in
D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable, module statement_id
sha256:73ac2b503104cfa22db52425f3d23dc0fb9136dc9f184d59fe14001868453794.

proof_shape: cliques and cliqueSlice: bind-only definitions consumed by cliqueSlice_eval
and cliqueSlice_coeff.
proof_shape: cliqueSlice_eval: bind-only, consumed by exists_upper_root_slice and realStable_C_B_iff.
proof_shape: cliqueSlice_coeff: bind-only, consumed by cliqueSlice_coeff_zero and cliqueSlice_coeff_one_im.
proof_shape: cliqueSlice_coeff_zero: bind-only, consumed by exists_upper_root_slice and realStable_C_B_iff.
proof_shape: cliqueSlice_coeff_one_im and reciprocalSum_im_nonpos: content, consumed by exists_upper_root_slice.
proof_shape: exists_upper_root_slice: content, consumed by realStable_C_B_iff.
proof_shape: unmarked_y_independent and unmarked_eval_conj: bind-only, consumed by realStable_C_B_iff.
proof_shape: C_B_empty_eq_sum: bind-only, consumed by cycle_factor and isolated_factor.
proof_shape: cycleCliques and isolatedCliques: bind-only definitions consumed by their enumeration proofs and factors.
proof_shape: cycleCliques_spec and isolatedCliques_spec: content, consumed by the corresponding factors.
proof_shape: cycle_factor and isolated_factor: content after inlining the clique
enumerations, consumed by cycle_witness and isolated_witness respectively.
proof_shape: linear_root_im: bind-only, consumed by both witnesses.
proof_shape: cycle_deletion_routes: content, consumed by cycle_rconnected.
proof_shape: cycle_rconnected: content after inlining cycle_deletion_routes,
consumed by cycle_witness.
proof_shape: cycle_no_chord: content, consumed by cycle_witness.
proof_shape: isolated_not_rconnected: bind-only, consumed by isolated_witness.
proof_shape: cycle_witness and isolated_witness: content after inlining their private premises, consumed by result.

Computational content: certified-instance, with bounded-enumeration components.
The two clique censuses feed the factor identities and certify real stability for
the unmarked witnesses. The deletion census feeds cycle_rconnected, which
establishes the connectivity premise of the chordality implication. The two
diagonal cases in cycle_no_chord give its false conclusion. In the other branch,
isolated_not_rconnected disproves the conclusion for the edgeless graph.
Both chains are used by result to refute claim (Open Problem 1, first question,
preregistered in #41996). The classification and its analytic helpers are general.
-/

import D5.S3.Combinatorics.Graph.CliquePolynomial.FaalNonStable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real stability of the marked clique polynomial

For the polynomial of Hossein Teimoori Faal, [arXiv:2602.24151v1](https://arxiv.org/abs/2602.24151v1),
real stability forces the mark to be empty. The remaining condition is real-rootedness
of the ordinary clique polynomial. The two unmarked witnesses answer the first question
of Open Problem 1 in §7 for stability at a specified mark.
-/

namespace D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability

open FaalNonStable (C_B RealStable RConnected Chordal HasChord)

section Stability

open scoped BigOperators Classical ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def cliques (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter
    (fun K : Finset V => G.IsClique (K : Set V))

/-- The polynomial in X obtained by fixing y in the marked clique sum. -/
private noncomputable def cliqueSlice (G : SimpleGraph V) (B : Finset V) (y : ℂ) :
    Polynomial ℂ :=
  ∑ K ∈ cliques G, Polynomial.monomial K.card (y ^ (K ∩ B).card)

private theorem cliqueSlice_eval (G : SimpleGraph V) (B : Finset V) (x y : ℂ) :
    (cliqueSlice G B y).eval x = C_B G B x y := by
  simp only [cliqueSlice, Polynomial.eval_finsetSum, Polynomial.eval_monomial, C_B, cliques]
  exact Finset.sum_congr rfl (fun K _ => mul_comm _ _)

private theorem cliqueSlice_coeff (G : SimpleGraph V) (B : Finset V) (y : ℂ) (n : ℕ) :
    (cliqueSlice G B y).coeff n =
      ∑ K ∈ ((Finset.univ : Finset V).powersetCard n).filter
          (fun K : Finset V => G.IsClique (K : Set V)), y ^ (K ∩ B).card := by
  have hFilter :
      (cliques G).filter (fun K : Finset V => K.card = n) =
        ((Finset.univ : Finset V).powersetCard n).filter
          (fun K : Finset V => G.IsClique (K : Set V)) := by
    apply Finset.ext
    intro K
    simp only [cliques, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact and_comm
  simp only [cliqueSlice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← hFilter,
    Finset.sum_filter]

private theorem cliqueSlice_coeff_zero (G : SimpleGraph V) (B : Finset V) (y : ℂ) :
    (cliqueSlice G B y).coeff 0 = 1 := by
  have hFilter :
      ((Finset.univ : Finset V).powersetCard 0).filter
        (fun K : Finset V => G.IsClique (K : Set V)) = {∅} := by
    rw [Finset.powersetCard_zero]
    apply Finset.filter_eq_self.mpr
    intro K hK
    have hEmpty : K = ∅ := Finset.mem_singleton.mp hK
    subst K
    simpa only [Finset.coe_empty] using (SimpleGraph.isClique_empty (G := G))
  rw [cliqueSlice_coeff, hFilter]
  simp

private theorem cliqueSlice_coeff_one_im (G : SimpleGraph V) (B : Finset V) :
    ((cliqueSlice G B Complex.I).coeff 1).im = (B.card : ℝ) := by
  have hFilter :
      ((Finset.univ : Finset V).powersetCard 1).filter
          (fun K : Finset V => G.IsClique (K : Set V)) =
        (Finset.univ : Finset V).powersetCard 1 := by
    apply Finset.filter_eq_self.mpr
    intro K hK
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hK).2
    simpa only [Finset.coe_singleton] using (SimpleGraph.isClique_singleton (G := G) v)
  rw [cliqueSlice_coeff, hFilter, Finset.powersetCard_one, Finset.sum_map, Complex.im_sum]
  calc
    (∑ v ∈ (Finset.univ : Finset V), (Complex.I ^ (({v} : Finset V) ∩ B).card).im) =
        ∑ v ∈ (Finset.univ : Finset V), if v ∈ B then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ B
      · simp [hv]
      · simp [hv]
    _ = (B.card : ℝ) := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ B)]

/-- The contribution of a root z to the logarithmic derivative at zero has imaginary
part z.im / normSq (-z). -/
private theorem reciprocalSum_im_nonpos (roots : Multiset ℂ) :
    (∀ z ∈ roots, z.im ≤ 0) → ((roots.map fun z => 1 / (0 - z)).sum).im ≤ 0 := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons z roots ih =>
      intro h
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      apply add_nonpos
      · rw [one_div, Complex.inv_im, Complex.sub_im, Complex.zero_im, zero_sub, neg_neg]
        exact div_nonpos_of_nonpos_of_nonneg (h z (Multiset.mem_cons_self _ _))
          (Complex.normSq_nonneg _)
      · exact ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))

private theorem exists_upper_root_slice (G : SimpleGraph V) (B : Finset V) (hB : B ≠ ∅) :
    ∃ z : ℂ, 0 < z.im ∧ C_B G B z Complex.I = 0 := by
  let p := cliqueSlice G B Complex.I
  have hp₀ : p.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact cliqueSlice_coeff_zero G B Complex.I
  have hpEval : p.eval 0 ≠ 0 := by
    rw [hp₀]
    exact one_ne_zero
  have hp : p ≠ 0 := by
    intro hz
    exact hpEval (by rw [hz, Polynomial.eval_zero])
  have hDerivative : p.derivative.eval 0 = p.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  have hLog : p.coeff 1 = (p.roots.map fun z => 1 / (0 - z)).sum := by
    simpa only [hp₀, hDerivative, div_one] using
      (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpEval
  by_contra h
  have hRoots : ∀ z ∈ p.roots, z.im ≤ 0 := by
    intro z hz
    apply le_of_not_gt
    intro hzPos
    have hzEval : p.eval z = 0 := (Polynomial.mem_roots hp).mp hz
    exact h ⟨z, hzPos, (cliqueSlice_eval G B z Complex.I).symm.trans hzEval⟩
  have hNonpos : (p.coeff 1).im ≤ 0 := by
    rw [hLog]
    exact reciprocalSum_im_nonpos p.roots hRoots
  have hCoeff : (p.coeff 1).im = (B.card : ℝ) := cliqueSlice_coeff_one_im G B
  have hCardNat : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
  have hCardReal : (0 : ℝ) < B.card := by exact_mod_cast hCardNat
  rw [hCoeff] at hNonpos
  exact (not_lt_of_ge hNonpos) hCardReal

private theorem unmarked_y_independent (G : SimpleGraph V) (x y : ℂ) :
    C_B G ∅ x y = C_B G ∅ x 0 := by
  simp only [C_B, Finset.inter_empty, Finset.card_empty, pow_zero, mul_one]

private theorem unmarked_eval_conj (G : SimpleGraph V) (x : ℂ) :
    C_B G ∅ (conj x) 0 = conj (C_B G ∅ x 0) := by
  simp only [C_B, Finset.inter_empty, Finset.card_empty, pow_zero, mul_one, map_sum, map_pow]

/-- Real stability holds precisely for an empty mark and a real-rooted ordinary clique polynomial. -/
theorem realStable_C_B_iff (G : SimpleGraph V) (B : Finset V) :
    RealStable (C_B G B) ↔ B = ∅ ∧ ∀ x : ℂ, C_B G ∅ x 0 = 0 → x.im = 0 := by
  constructor
  · intro hs
    have hB : B = ∅ := by
      by_contra h
      obtain ⟨z, hz, hzero⟩ := exists_upper_root_slice G B h
      exact hs.2 z Complex.I hz (by simp) hzero
    subst B
    refine ⟨rfl, ?_⟩
    intro x hx
    apply le_antisymm
    · apply le_of_not_gt
      intro hxPos
      exact hs.2 x Complex.I hxPos (by simp)
        ((unmarked_y_independent G x Complex.I).trans hx)
    · apply le_of_not_gt
      intro hxNeg
      have hConjPos : 0 < (conj x).im := by
        simpa only [Complex.conj_im] using (neg_pos.mpr hxNeg)
      have hConjRoot : C_B G ∅ (conj x) 0 = 0 := by
        rw [unmarked_eval_conj, hx, map_zero]
      exact hs.2 (conj x) Complex.I hConjPos (by simp)
        ((unmarked_y_independent G (conj x) Complex.I).trans hConjRoot)
  · rintro ⟨rfl, hReal⟩
    constructor
    · refine ⟨0, 0, ?_⟩
      rw [← cliqueSlice_eval G ∅ 0 0, ← Polynomial.coeff_zero_eq_eval_zero, cliqueSlice_coeff_zero]
      exact one_ne_zero
    · intro x y hx _ hxy
      have hZero : C_B G ∅ x 0 = 0 :=
        (unmarked_y_independent G x y).symm.trans hxy
      exact (ne_of_gt hx) (hReal x hZero)

end Stability

open SimpleGraph
open scoped BigOperators

open scoped Classical in
private theorem C_B_empty_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (cliques : Finset (Finset V))
    (hcliques : ∀ K : Finset V, G.IsClique (K : Set V) ↔ K ∈ cliques) (x : ℂ) :
    C_B G ∅ x 0 = ∑ K ∈ cliques, x ^ K.card := by
  have hfilter :
      (Finset.univ : Finset V).powerset.filter
        (fun K : Finset V => G.IsClique (K : Set V)) = cliques := by
    ext K
    simpa only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      using hcliques K
  unfold C_B
  rw [hfilter]
  simp only [Finset.inter_empty, Finset.card_empty, pow_zero, mul_one]

private def cycleCliques : Finset (Finset (Fin 4)) :=
  {∅, {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3}}

private theorem cycleCliques_spec :
    ∀ K : Finset (Fin 4), (cycleGraph 4).IsClique (K : Set (Fin 4)) ↔ K ∈ cycleCliques := by
  decide

private theorem cycle_factor (x : ℂ) : C_B (cycleGraph 4) ∅ x 0 = (1 + 2 * x)^2 := by
  rw [C_B_empty_eq_sum (cycleGraph 4) cycleCliques cycleCliques_spec x]
  unfold cycleCliques
  repeat' rw [Finset.sum_insert (by decide)]
  have h01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have h12 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
  have h23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  have h03 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  norm_num [h01, h12, h23, h03]
  ring

private def isolatedCliques : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

private theorem isolatedCliques_spec :
    ∀ K : Finset (Fin 2), (⊥ : SimpleGraph (Fin 2)).IsClique (K : Set (Fin 2)) ↔
      K ∈ isolatedCliques := by
  decide

private theorem isolated_factor (x : ℂ) : C_B (⊥ : SimpleGraph (Fin 2)) ∅ x 0 = 1 + 2 * x := by
  rw [C_B_empty_eq_sum (⊥ : SimpleGraph (Fin 2)) isolatedCliques isolatedCliques_spec x]
  unfold isolatedCliques
  repeat' rw [Finset.sum_insert (by decide)]
  norm_num
  ring

private theorem linear_root_im (x : ℂ) (hx : 1 + 2 * x = 0) : x.im = 0 := by
  have him : 2 * x.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hx
  exact (mul_eq_zero.mp him).resolve_left (by norm_num)

private theorem cycle_deletion_routes :
    ∀ S : Finset (Fin 4), S.card < 2 →
      (∃ u, u ∉ S) ∧ ∀ u v, u ∉ S → v ∉ S →
        u = v ∨ (cycleGraph 4).Adj u v ∨
          ∃ w, w ∉ S ∧ (cycleGraph 4).Adj u w ∧ (cycleGraph 4).Adj w v := by
  decide

private theorem cycle_rconnected : RConnected (cycleGraph 4) 2 := by
  constructor
  · simpa only [Fintype.card_fin] using (show 2 < 4 by decide)
  · intro S hS
    obtain ⟨⟨c, hc⟩, routes⟩ := cycle_deletion_routes S hS
    apply ((cycleGraph 4).induce {v | v ∉ S}).connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨c, hc⟩, ?_⟩
    rintro ⟨v, hv⟩
    rcases routes c v hc hv with heq | hadj | ⟨w, hw, hcw, hwv⟩
    · subst v
      exact Reachable.rfl
    · exact Adj.reachable hadj
    · have hc' : ((cycleGraph 4).induce {v | v ∉ S}).Adj ⟨c, hc⟩ ⟨w, hw⟩ := hcw
      have hv' : ((cycleGraph 4).induce {v | v ∉ S}).Adj ⟨w, hw⟩ ⟨v, hv⟩ := hwv
      exact hc'.reachable.trans hv'.reachable

private theorem cycle_no_chord : ¬ HasChord (cycleGraph.cycle 1) := by
  intro ⟨i, j, hij, hwrap, hadj⟩
  have hlength : (cycleGraph.cycle 1).length = 4 := cycleGraph.length_cycle
  have hi : i.val < 4 := by simpa only [hlength] using i.isLt
  have hj : j.val < 4 := by simpa only [hlength] using j.isLt
  have hwrap' : ¬ (i.val = 0 ∧ j.val + 1 = 4) := by
    simpa only [hlength] using hwrap
  have hpair : (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) := by
    clear hadj hwrap
    omega
  rcases hpair with ⟨hi0, hj2⟩ | ⟨hi1, hj3⟩
  · rw [hi0, hj2, cycleGraph.getVert_cycle (by decide : 0 ≤ 1 + 3),
      cycleGraph.getVert_cycle (by decide : 2 ≤ 1 + 3)] at hadj
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2) hadj
  · rw [hi1, hj3, cycleGraph.getVert_cycle (by decide : 1 ≤ 1 + 3),
      cycleGraph.getVert_cycle (by decide : 3 ≤ 1 + 3)] at hadj
    exact (by decide : ¬ (cycleGraph 4).Adj 3 1) hadj

private theorem isolated_not_rconnected : ¬ RConnected (⊥ : SimpleGraph (Fin 2)) 1 := by
  intro h
  have hconn := h.2 ∅ (by simp)
  rw [SimpleGraph.induce_bot] at hconn
  let u : {v : Fin 2 // v ∉ (∅ : Finset (Fin 2))} := ⟨0, by simp⟩
  let v : {v : Fin 2 // v ∉ (∅ : Finset (Fin 2))} := ⟨1, by simp⟩
  have huv : u = v := SimpleGraph.reachable_bot.mp (hconn.preconnected u v)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val huv)

private theorem cycle_witness :
    RConnected (cycleGraph 4) 2 ∧ (cycleGraph 4).CliqueFree (2 + 3) ∧
      ¬ Chordal (cycleGraph 4) ∧ RealStable (C_B (cycleGraph 4) ∅) := by
  refine ⟨cycle_rconnected, cliqueFree_of_card_lt ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using (show 4 < 2 + 3 by decide)
  · intro h
    exact cycle_no_chord
      (h 0 (cycleGraph.cycle 1) cycleGraph.isCycle_cycle (by simp [cycleGraph.length_cycle]))
  · refine (realStable_C_B_iff _ _).mpr ⟨rfl, ?_⟩
    intro x hx
    rw [cycle_factor] at hx
    exact linear_root_im x (eq_zero_of_pow_eq_zero hx)

private theorem isolated_witness :
    ¬ RConnected (⊥ : SimpleGraph (Fin 2)) 1 ∧
      (⊥ : SimpleGraph (Fin 2)).CliqueFree (1 + 3) ∧ Chordal (⊥ : SimpleGraph (Fin 2)) ∧
      RealStable (C_B (⊥ : SimpleGraph (Fin 2)) ∅) := by
  refine ⟨isolated_not_rconnected, cliqueFree_of_card_lt ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using (show 2 < 1 + 3 by decide)
  · intro _ p _ hlength
    have hnil : p.length = 0 := (p.nil_of_bot).length_eq_zero
    omega
  · refine (realStable_C_B_iff _ _).mpr ⟨rfl, ?_⟩
    intro x hx
    rw [isolated_factor] at hx
    exact linear_root_im x hx

/-- The proposed necessities in Open Problem 1, first question, of arXiv:2602.24151v1.
Each implication tests one graph condition given the other, with clique exclusion
and stability at a specified mark. The disjunction asserts that at least one of the
two implications holds universally. -/
def claim : Prop :=
  (∀ (r : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V),
    1 ≤ r → G.CliqueFree (r + 3) → RealStable (C_B G B) → RConnected G r → Chordal G) ∨
  (∀ (r : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V),
    1 ≤ r → G.CliqueFree (r + 3) → RealStable (C_B G B) → Chordal G → RConnected G r)

/-- The unmarked four-cycle at r = 2 refutes chordality as a necessity, and the
unmarked edgeless pair at r = 1 refutes connectivity as a necessity. -/
theorem result : ¬ claim := by
  intro h
  rcases h with chordality | connectivity
  · obtain ⟨hConnected, hFree, hNotChordal, hStable⟩ := cycle_witness
    exact hNotChordal (chordality 2 (Fin 4) (cycleGraph 4) ∅ (by decide) hFree hStable hConnected)
  · obtain ⟨hNotConnected, hFree, hChordal, hStable⟩ := isolated_witness
    exact hNotConnected (connectivity 1 (Fin 2) ⊥ ∅ (by decide) hFree hStable hChordal)

end D5.S3.Combinatorics.Graph.CliquePolynomial.FaalStability
