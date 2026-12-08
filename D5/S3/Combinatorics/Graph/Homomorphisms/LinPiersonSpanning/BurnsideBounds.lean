/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Permutation support bounds control the normalized Burnside sum and graph-count ratios. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.EdgeOrbits
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# Burnside bounds for unlabeled simple graphs

Group the nonidentity terms in the Burnside sum by the number of moved
vertices. Bounds on fixed pairs and on the number of permutations with each
support size give the normalized count limit and an explicit ratio bound.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace LinPiersonClone

/-- The sum of the nonidentity terms of the normalized Burnside average. -/
noncomputable def nonidentityBurnsideRemainder (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
    (2 : ℝ) ^ edgeOrbitCount p / (2 : ℝ) ^ n.choose 2

theorem normalizedGraphCount_eq_one_add_remainder (n : ℕ) :
    normalizedGraphCount n = 1 + nonidentityBurnsideRemainder n := by
  unfold normalizedGraphCount nonidentityBurnsideRemainder
  have hsum : (graphCount n : ℝ) * n.factorial =
      ∑ p : Equiv.Perm (Fin n), (2 : ℝ) ^ edgeOrbitCount p := by
    exact_mod_cast graphCount_burnside n
  rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))),
    add_div, edgeOrbitCount_one, div_self (by positivity : (2 : ℝ) ^ n.choose 2 ≠ 0),
    add_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem remainder_nonneg (n : ℕ) : 0 ≤ nonidentityBurnsideRemainder n := by
  unfold nonidentityBurnsideRemainder
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_normalizedGraphCount (n : ℕ) : 1 ≤ normalizedGraphCount n := by
  rw [normalizedGraphCount_eq_one_add_remainder]
  linarith [remainder_nonneg n]

private theorem card_possibleEdge (α : Type*) [Fintype α] :
    Nat.card (PossibleEdge α) = (Fintype.card α).choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag]

/-- An orbit with a moved representative contains at least two edges. -/
theorem twice_edgeOrbitCount_le (n : ℕ) (p : Equiv.Perm (Fin n)) :
    2 * edgeOrbitCount p ≤ n.choose 2 +
      Nat.card {e : PossibleEdge (Fin n) // permuteEdge p e = e} := by
  classical
  let q : PossibleEdge (Fin n) → EdgeOrbit p := Quot.mk _
  let fiber (o : EdgeOrbit p) := {e // q e = o}
  let fixedFiber (o : EdgeOrbit p) :=
    {e : {e : PossibleEdge (Fin n) // permuteEdge p e = e} // q e.val = o}
  let := Fintype.ofFinite (EdgeOrbit p)
  have h (o : EdgeOrbit p) : 2 ≤ Nat.card (fiber o) + Nat.card (fixedFiber o) := by
    obtain ⟨e, he⟩ := Quot.exists_rep o
    let e₀ : fiber o := ⟨e, he⟩
    have h₀ : 0 < Nat.card (fiber o) :=
      Nat.card_pos_iff.mpr ⟨⟨e₀⟩, inferInstance⟩
    by_cases hp : permuteEdge p e = e
    · let e₁ : fixedFiber o := ⟨⟨e, hp⟩, he⟩
      have h₁ : 0 < Nat.card (fixedFiber o) :=
        Nat.card_pos_iff.mpr ⟨⟨e₁⟩, inferInstance⟩
      omega
    · have sameOrbit : q e = q (permuteEdge p e) :=
        Quot.sound (r := fun a b => permuteEdge p a = b) rfl
      let e₁ : fiber o := ⟨permuteEdge p e, sameOrbit.symm.trans he⟩
      let := Fintype.ofFinite (fiber o)
      have h₁ : 1 < Nat.card (fiber o) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr ⟨e₁, e₀, fun heq => hp (congrArg Subtype.val heq)⟩
      omega
  calc
    2 * edgeOrbitCount p = ∑ _ : EdgeOrbit p, 2 := by
      rw [edgeOrbitCount, Nat.card_eq_fintype_card]
      simp [mul_comm]
    _ ≤ ∑ o : EdgeOrbit p, (Nat.card (fiber o) + Nat.card (fixedFiber o)) :=
      Finset.sum_le_sum fun o _ => h o
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Nat.card_sigma, ← Nat.card_sigma,
        Nat.card_congr (Equiv.sigmaFiberEquiv q),
        Nat.card_congr (Equiv.sigmaFiberEquiv (fun e :
          {e : PossibleEdge (Fin n) // permuteEdge p e = e} => q e.val)),
        card_possibleEdge, Fintype.card_fin]

private def bothFixed {n : ℕ} (p : Equiv.Perm (Fin n)) (e : PossibleEdge (Fin n)) : Prop :=
  ∀ x ∈ e.val, p x = x

private theorem card_bothFixed_le {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Nat.card {e // bothFixed p e} ≤ (n - p.support.card).choose 2 := by
  classical
  let F := {x : Fin n // x ∈ p.supportᶜ}
  let lift (e : {e // bothFixed p e}) : Sym2 F :=
    e.val.val.pmap (fun x hx => ⟨x, hx⟩) fun x hx =>
      Finset.mem_compl.mpr (fun hm => (Equiv.Perm.mem_support.mp hm) (e.property x hx))
  have hlift (e : {e // bothFixed p e}) :
      (lift e).map (Subtype.val : F → Fin n) = e.val.val := by
    unfold lift
    rw [Sym2.pmap_map (Q := fun _ => True) _ _ _ _ (fun _ _ => trivial)]
    change e.val.val.pmap (fun x _ => id x) _ = _
    rw [Sym2.pmap_eq_map, Sym2.map_id, id_eq]
  let f (e : {e // bothFixed p e}) : PossibleEdge F :=
    ⟨lift e, fun hd => e.val.property (hlift e ▸ (hd.map (f := Subtype.val)))⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    rw [← hlift a, ← hlift b]
    exact congrArg (fun e : PossibleEdge F => e.val.map Subtype.val) hab
  calc
    Nat.card {e // bothFixed p e} ≤ Nat.card (PossibleEdge F) :=
      Nat.card_le_card_of_injective f hinj
    _ = _ := by
      rw [card_possibleEdge]
      change (Fintype.card (↥(p.supportᶜ))).choose 2 = _
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

private abbrev SwappedEdge {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  {e : PossibleEdge (Fin n) // permuteEdge p e = e ∧ ¬ bothFixed p e}

private theorem swappedEdge_spec {n : ℕ} (p : Equiv.Perm (Fin n)) (e : SwappedEdge p) :
    ∀ x ∈ e.val.val, p x ≠ x ∧ e.val.val = s(x, p x) := by
  intro x hx
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have hxy : x ≠ y := by
    intro h
    exact e.val.property (hy ▸ Sym2.mk_isDiag_iff.mpr h)
  have hfix := congrArg Subtype.val e.property.1
  change e.val.val.map p = e.val.val at hfix
  rw [hy, Sym2.map_mk, Sym2.eq_iff] at hfix
  rcases hfix with h | h
  · exfalso
    apply e.property.2
    intro z hz
    rw [hy, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact h.1
    · exact h.2
  · exact ⟨h.1.trans_ne hxy.symm, by rw [h.1, hy]⟩

private theorem twice_card_swappedEdge_le {n : ℕ} (p : Equiv.Perm (Fin n)) :
    2 * Nat.card (SwappedEdge p) ≤ p.support.card := by
  classical
  let f (e : SwappedEdge p × Bool) : ↥p.support :=
    if e.2 then
      ⟨(Quot.out e.1.val.val).1, Equiv.Perm.mem_support.mpr
        ((swappedEdge_spec p e.1 _ (Sym2.out_fst_mem _)).1)⟩
    else
      ⟨(Quot.out e.1.val.val).2, Equiv.Perm.mem_support.mpr
        ((swappedEdge_spec p e.1 _ (Sym2.out_snd_mem _)).1)⟩
  have hf (e : SwappedEdge p × Bool) : (f e : Fin n) ∈ e.1.val.val := by
    cases e with
    | mk e b => cases b <;> simp [f, Sym2.out_fst_mem, Sym2.out_snd_mem]
  have hinj : Function.Injective f := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    have hh := congrArg Subtype.val h
    have he : e = e' := by
      apply Subtype.ext
      apply Subtype.ext
      rw [(swappedEdge_spec p e _ (hf (e, b))).2,
        (swappedEdge_spec p e' _ (hf (e', b'))).2, hh]
    subst e'
    have hne : (Quot.out e.val.val).1 ≠ (Quot.out e.val.val).2 := by
      intro heq
      apply e.val.property
      rw [← Quot.out_eq e.val.val]
      exact Sym2.mk_isDiag_iff.mpr heq
    cases b <;> cases b' <;> simp_all [f]
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := ↥p.support), Fintype.card_coe] at h
  simpa [mul_comm] using h

/-- A fixed unordered pair consists of two fixed vertices or two vertices
exchanged by the permutation. -/
theorem fixedEdgeCount_le (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (Nat.card {e : PossibleEdge (Fin n) // permuteEdge p e = e} : ℝ) ≤
      ((n - p.support.card).choose 2 : ℝ) + (p.support.card : ℝ) / 2 := by
  classical
  let fixed := {e : PossibleEdge (Fin n) // permuteEdge p e = e}
  let A (e : fixed) := bothFixed p e.val
  have hA : Nat.card {e : fixed // A e} ≤ (n - p.support.card).choose 2 :=
    (Nat.card_le_card_of_injective
      (fun e : {e : fixed // A e} => (⟨e.val.val, e.property⟩ : {e // bothFixed p e}))
      (fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : {e // bothFixed p e} => z.val) h)))).trans
      (card_bothFixed_le p)
  have hB : Nat.card {e : fixed // ¬ A e} = Nat.card (SwappedEdge p) :=
    Nat.card_congr
      { toFun := fun e => ⟨e.val.val, e.val.property, e.property⟩
        invFun := fun e => ⟨⟨e.val, e.property.1⟩, e.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum := Nat.card_congr (Equiv.sumCompl A)
  rw [Nat.card_sum, hB] at hsum
  have hA' : (Nat.card {e : fixed // A e} : ℝ) ≤ ((n - p.support.card).choose 2 : ℝ) := by
    exact_mod_cast hA
  have hB' : 2 * (Nat.card (SwappedEdge p) : ℝ) ≤ (p.support.card : ℝ) := by
    exact_mod_cast twice_card_swappedEdge_le p
  have hsum' : (Nat.card {e : fixed // A e} : ℝ) +
      (Nat.card (SwappedEdge p) : ℝ) = (Nat.card fixed : ℝ) := by
    exact_mod_cast hsum
  change (Nat.card fixed : ℝ) ≤ _
  linarith

/-- The orbit deficit is at least half the number of moved edges. -/
theorem edgeOrbitCount_deficit_of_support (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (p.support.card : ℝ) * (2 * (n : ℝ) - p.support.card - 2) / 4 ≤
      (n.choose 2 : ℝ) - (edgeOrbitCount p : ℝ) := by
  have hk : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  have h₁ : 2 * (edgeOrbitCount p : ℝ) ≤ (n.choose 2 : ℝ) +
      (Nat.card {e : PossibleEdge (Fin n) // permuteEdge p e = e} : ℝ) := by
    exact_mod_cast twice_edgeOrbitCount_le n p
  have h₂ := fixedEdgeCount_le n p
  rw [Nat.cast_choose_two ℝ n] at h₁ ⊢
  rw [Nat.cast_choose_two ℝ, Nat.cast_sub hk] at h₂
  nlinarith

/-- A bound on the deficit that is linear in the permutation support size. -/
theorem edgeOrbitCount_deficit (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (p.support.card : ℝ) * ((n : ℝ) - 2) / 4 ≤
      (n.choose 2 : ℝ) - (edgeOrbitCount p : ℝ) := by
  have hk : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  have hk' : (p.support.card : ℝ) ≤ n := by exact_mod_cast hk
  exact le_trans (by gcongr; linarith) (edgeOrbitCount_deficit_of_support n p)

/-- At most n^k permutations move exactly k vertices. Restrict each permutation
to its support and count the permutations on each k-element subset. -/
theorem card_permutations_with_support_size_le (n k : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) // p.support.card = k} ≤ n ^ k := by
  classical
  let Supports := ↥((Finset.univ : Finset (Fin n)).powersetCard k)
  let restrict (p : {p : Equiv.Perm (Fin n) // p.support.card = k}) :
      Σ s : Supports, Equiv.Perm (↥s.val) :=
    ⟨⟨p.val.support, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.property⟩⟩,
      p.val.subtypePerm fun x => p.val.isInvariant_of_support_le le_rfl x⟩
  have h (p : {p : Equiv.Perm (Fin n) // p.support.card = k}) :
      Equiv.Perm.ofSubtype (restrict p).2 = p.val := by
    change Equiv.Perm.ofSubtype
      (p.val.subtypePerm (p.val.isInvariant_of_support_le le_rfl)) = p.val
    exact Equiv.Perm.ofSubtype_subtypePerm _ (fun _ hx => Equiv.Perm.mem_support.mpr hx)
  have hinj : Function.Injective restrict := by
    intro p q hpq
    apply Subtype.ext
    rw [← h p, ← h q]
    exact congrArg (fun z : Σ s : Supports, Equiv.Perm (↥s.val) => Equiv.Perm.ofSubtype z.2) hpq
  calc
    _ ≤ Nat.card (Σ s : Supports, Equiv.Perm (↥s.val)) :=
      Nat.card_le_card_of_injective restrict hinj
    _ = n.choose k * k.factorial := by
      rw [Nat.card_sigma]
      have hs (s : Supports) : Nat.card (Equiv.Perm (↥s.val)) = k.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
        rw [(Finset.mem_powersetCard.mp s.property).2]
      simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rfl
    _ ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _

/-- The geometric factor from the published support estimate. -/
noncomputable def burnsideBase (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((n : ℝ) - 2) / 4)

noncomputable def burnsideRate (n : ℕ) : ℝ :=
  (n : ℝ) * burnsideBase n

private theorem burnsideBase_pos (n : ℕ) : 0 < burnsideBase n := by
  unfold burnsideBase
  positivity

private theorem burnsideRate_nonneg (n : ℕ) : 0 ≤ burnsideRate n :=
  mul_nonneg (Nat.cast_nonneg _) (burnsideBase_pos n).le

private theorem normalizedTerm_le (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (2 : ℝ) ^ edgeOrbitCount p / (2 : ℝ) ^ n.choose 2 ≤
      (burnsideBase n) ^ p.support.card := by
  rw [← Real.rpow_natCast (2 : ℝ) (edgeOrbitCount p),
    ← Real.rpow_natCast (2 : ℝ) (n.choose 2), ← Real.rpow_sub (by norm_num),
    burnsideBase, ← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [edgeOrbitCount_deficit n p]

theorem remainder_le_finite_geometric_sum (n : ℕ) :
    nonidentityBurnsideRemainder n ≤ ∑ k ∈ Finset.Ico 2 (n + 1), (burnsideRate n) ^ k := by
  classical
  let s := Finset.univ.erase (1 : Equiv.Perm (Fin n))
  let t := Finset.Ico 2 (n + 1)
  let size (p : Equiv.Perm (Fin n)) := p.support.card
  let term (p : Equiv.Perm (Fin n)) := (2 : ℝ) ^ edgeOrbitCount p / (2 : ℝ) ^ n.choose 2
  have hs (p : Equiv.Perm (Fin n)) (hp : p ∈ s) : size p ∈ t := by
    have hne : p ≠ 1 := Finset.ne_of_mem_erase hp
    have h₂ := Equiv.Perm.two_le_card_support_of_ne_one hne
    have hₙ : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
    exact Finset.mem_Ico.mpr ⟨h₂, Nat.lt_succ_of_le hₙ⟩
  change (∑ p ∈ s, term p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hs term]
  apply Finset.sum_le_sum
  intro k _
  let fiber := s.filter (fun p => size p = k)
  have hcard : fiber.card ≤ n ^ k := by
    have hinj : Function.Injective (fun p : fiber =>
        (⟨p.val, (Finset.mem_filter.mp p.property).2⟩ :
          {p : Equiv.Perm (Fin n) // p.support.card = k})) := by
      intro a b h
      exact Subtype.ext
        (congrArg (fun p : {p : Equiv.Perm (Fin n) // p.support.card = k} => p.val) h)
    have h := (Nat.card_le_card_of_injective _ hinj).trans
      (card_permutations_with_support_size_le n k)
    rwa [Nat.card_eq_fintype_card (α := ↥fiber), Fintype.card_coe] at h
  calc
    (∑ p ∈ fiber, term p) ≤ ∑ _ ∈ fiber, (burnsideBase n) ^ k := by
      apply Finset.sum_le_sum
      intro p hp
      have hpk : p.support.card = k := (Finset.mem_filter.mp hp).2
      simpa only [hpk] using normalizedTerm_le n p
    _ = (fiber.card : ℝ) * (burnsideBase n) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (burnsideRate n) ^ k := by
      rw [burnsideRate, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (pow_nonneg (burnsideBase_pos n).le _)

theorem remainder_le_geometric_tail (n : ℕ) (h : burnsideRate n < 1) :
    nonidentityBurnsideRemainder n ≤ burnsideRate n ^ 2 / (1 - burnsideRate n) :=
  (remainder_le_finite_geometric_sum n).trans
    (geom_sum_Ico_le_of_lt_one (burnsideRate_nonneg n) h)

theorem burnsideRate_tendsto_zero : Tendsto burnsideRate atTop (𝓝 0) := by
  let r := (2 : ℝ) ^ (-1 / 4 : ℝ)
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr₁ : r < 1 := by
    unfold r
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h := (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).mul_const
    ((2 : ℝ) ^ (1 / 2 : ℝ))
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  unfold burnsideRate burnsideBase r
  rw [mul_assoc, ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 2
  ring

theorem nonidentityBurnsideRemainder_tendsto_zero :
    Tendsto nonidentityBurnsideRemainder atTop (𝓝 0) := by
  have hr := burnsideRate_tendsto_zero
  have hupper := (hr.pow 2).div (tendsto_const_nhds.sub hr) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have htail : Tendsto (fun n => burnsideRate n ^ 2 / (1 - burnsideRate n)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Filter.Eventually.of_forall remainder_nonneg) ?_
  filter_upwards [(tendsto_order.mp hr).2 1 zero_lt_one] with n hn
  exact remainder_le_geometric_tail n hn

/-- The unlabeled graph count is asymptotic to the labeled count divided by the factorial. -/
theorem normalizedGraphCount_tendsto_one :
    Tendsto normalizedGraphCount atTop (𝓝 1) := by
  have h := nonidentityBurnsideRemainder_tendsto_zero.const_add 1
  rw [add_zero] at h
  exact h.congr (fun n => (normalizedGraphCount_eq_one_add_remainder n).symm)

theorem adjacentGraphCount_normalized_ratio_tendsto_one :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * graphCount n / graphCount (n + 1)) /
        ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) := by
  have h := normalizedGraphCount_tendsto_one
  have hshift : Tendsto (fun n => normalizedGraphCount (n + 1)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr h
  have hratio := h.div hshift (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [one_div_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Pi.div_apply, adjacentGraphCount_ratio, mul_div_cancel_left₀ _ (by positivity)]

theorem adjacentGraphCount_ratio_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (n : ℝ) * graphCount n / graphCount (n + 1))
      (fun n : ℕ => (n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n) :=
  Asymptotics.isEquivalent_of_tendsto_one adjacentGraphCount_normalized_ratio_tendsto_one

theorem predecessorGraphCount_ratio_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * graphCount (n - 1) / graphCount n)
      (fun n : ℕ => (n : ℝ) * (n - 1 : ℕ) * (1 / 2 : ℝ) ^ (n - 1)) := by
  have h := adjacentGraphCount_ratio_isEquivalent.comp_tendsto (tendsto_sub_atTop_nat 1)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Function.comp_apply, ← Nat.cast_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn, mul_comm (n : ℝ)]

private theorem burnsideBase_pow_four (n : ℕ) :
    burnsideBase n ^ (4 : ℕ) = (2 : ℝ) ^ (-((n : ℝ) - 2)) := by
  rw [burnsideBase, ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  push_cast
  ring

private theorem burnsideRate_twenty_four_lt : burnsideRate 24 < 3 / 5 := by
  apply (pow_lt_pow_iff_left₀ (burnsideRate_nonneg 24) (by norm_num) (by decide : 4 ≠ 0)).mp
  rw [burnsideRate, mul_pow, burnsideBase_pow_four]
  have h : -((↑(24 : ℕ) : ℝ) - 2) = -(22 : ℕ) := by norm_num
  rw [h, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private theorem burnsideRate_succ_le {n : ℕ} (hn : 24 ≤ n) :
    burnsideRate (n + 1) ≤ burnsideRate n := by
  let r := (2 : ℝ) ^ (-1 / 4 : ℝ)
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr : (25 / 24 : ℝ) * r ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : 4 ≠ 0)).mp
    have hrpow : r ^ (4 : ℕ) = (2 : ℝ)⁻¹ := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num [show (-1 / 4 : ℝ) * (↑(4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, hrpow]
    norm_num
  have hbase : burnsideBase (n + 1) = burnsideBase n * r := by
    unfold burnsideBase r
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hn' : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep : (n + 1 : ℝ) ≤ (n : ℝ) * (25 / 24) := by linarith
  calc
    burnsideRate (n + 1) = (n + 1 : ℝ) * (burnsideBase n * r) := by
      rw [burnsideRate, hbase]
      push_cast
      rfl
    _ ≤ ((n : ℝ) * (25 / 24)) * (burnsideBase n * r) :=
      mul_le_mul_of_nonneg_right hstep (mul_nonneg (burnsideBase_pos n).le hr₀)
    _ = burnsideRate n * ((25 / 24) * r) := by unfold burnsideRate; ring
    _ ≤ burnsideRate n := mul_le_of_le_one_right (burnsideRate_nonneg n) hr

theorem burnsideRate_lt_three_fifths {n : ℕ} (hn : 24 ≤ n) : burnsideRate n < 3 / 5 := by
  induction n, hn using Nat.le_induction with
  | base => exact burnsideRate_twenty_four_lt
  | succ n hn ih => exact (burnsideRate_succ_le hn).trans_lt ih

theorem remainder_lt_nine_tenths {n : ℕ} (hn : 24 ≤ n) :
    nonidentityBurnsideRemainder n < (9 / 10 : ℝ) := by
  have hr := burnsideRate_lt_three_fifths hn
  have hr' : burnsideRate n < 1 := hr.trans (by norm_num)
  have hsq : burnsideRate n ^ 2 ≤ (3 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (burnsideRate_nonneg n) hr.le _
  have h := remainder_le_geometric_tail n hr'
  refine h.trans_lt ((div_lt_iff₀ (sub_pos.mpr hr')).mpr ?_)
  linarith

theorem adjacentGraphCount_ratio_le (n : ℕ) (hn : 24 ≤ n) :
    (n : ℝ) * graphCount n / graphCount (n + 1) ≤
      2 * ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n) := by
  have h₁ := one_le_normalizedGraphCount (n + 1)
  have h₂ := remainder_lt_nine_tenths hn
  have hnorm : normalizedGraphCount n / normalizedGraphCount (n + 1) ≤ 2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le h₁)).mpr
    rw [normalizedGraphCount_eq_one_add_remainder n]
    linarith
  rw [adjacentGraphCount_ratio, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end LinPiersonClone
