/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchySeries
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchySeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Deriv]
   utility: none
   digest: Real root multiset generating series for hierarchies and subtree avoiders. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.CographHierarchy
import D5.S3.Combinatorics.Partitions.AnalyticOddOccupation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Multiset.Fintype

/-! # Root multiset series for leaf-graded hierarchies -/

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

noncomputable section

private abbrev GradedHierarchy := Σ n, HierarchyClass n
private abbrev GradedAvoider (pattern : ℕ) := Σ n, AvoidingHierarchy pattern n
private abbrev Branches (α : Type) := {s : Multiset α // 2 ≤ s.card}

private def forgetAvoidance {pattern : ℕ} (t : GradedAvoider pattern) : GradedHierarchy :=
  ⟨t.1, t.2.1⟩

private theorem forgetAvoidance_injective {pattern : ℕ} :
    Function.Injective (@forgetAvoidance pattern) := by
  rintro ⟨n, a⟩ ⟨k, b⟩ h
  have he : n = k := congrArg Sigma.fst h
  subst k
  exact congrArg (Sigma.mk n) (Subtype.ext (Sigma.mk.inj_iff.mp h).2.eq)

private def hierarchyCode (t : GradedHierarchy) : ℕ := t.2.val

private theorem hierarchyCode_injective : Function.Injective hierarchyCode := by
  rintro ⟨n, a⟩ ⟨k, b⟩ h
  change a.val = b.val at h
  have hk : LeafGrading a.val k := h.symm ▸ b.property
  obtain rfl := a.property.unique hk
  exact congrArg (Sigma.mk n) (Subtype.ext h)

private def multisetWeight {α : Type} (weight : α → ℕ) (s : Multiset α) : ℕ :=
  (s.map weight).sum

private theorem multisetWeight_univ {α : Type} (weight : α → ℕ) {k : ℕ}
    (children : Fin k → α) :
    multisetWeight weight (Finset.univ.val.map children) = ∑ i, weight (children i) := by
  rw [multisetWeight, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private def graftHierarchy {α : Type} (e : α → GradedHierarchy) (s : Branches α) :
    GradedHierarchy := by
  classical
  refine ⟨multisetWeight (Sigma.fst ∘ e) s.val,
    ⟨Encodable.encode (s.val.map (hierarchyCode ∘ e)), ?_⟩⟩
  have h := LeafGrading.node_fintype (I := Multiset.ToType s.val)
    (by simpa using s.property) (fun a => hierarchyCode (e a)) (fun a => (e a).1)
    (fun a => (e a).2.property)
  rw [Finset.sum_eq_multiset_sum] at h
  change LeafGrading
    (Encodable.encode (Finset.univ.val.map (fun a : ↥s.val => (hierarchyCode ∘ e) (↑a))))
    (Finset.univ.val.map (fun a : ↥s.val => (Sigma.fst ∘ e) (↑a))).sum at h
  rwa [Multiset.map_univ, Multiset.map_univ] at h

private theorem graftHierarchy_weight {α : Type} (e : α → GradedHierarchy) (s : Branches α) :
    (graftHierarchy e s).1 = multisetWeight (Sigma.fst ∘ e) s.val := rfl

private theorem graftHierarchy_code {α : Type} (e : α → GradedHierarchy) (s : Branches α) :
    hierarchyCode (graftHierarchy e s) = Encodable.encode (s.val.map (hierarchyCode ∘ e)) := rfl

private theorem graftHierarchy_code_injective {α : Type} {e : α → GradedHierarchy}
    (he : Function.Injective e) :
    Function.Injective (hierarchyCode ∘ graftHierarchy e) := by
  intro s t h
  apply Subtype.ext
  exact Multiset.map_injective (hierarchyCode_injective.comp he) (Encodable.encode_injective h)

private theorem graftHierarchy_nonleaf {α : Type} (e : α → GradedHierarchy) (s : Branches α) :
    2 ≤ (graftHierarchy e s).1 := by
  have h (t : Multiset α) : t.card ≤ multisetWeight (Sigma.fst ∘ e) t := by
    induction t using Multiset.induction_on with
    | empty => simp [multisetWeight]
    | cons a t ih =>
      have hp := (e a).2.property.positive
      simp only [multisetWeight, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Function.comp_apply] at ih ⊢
      omega
  exact s.property.trans (h s.val)

private def branchesOf {α : Type} {k : ℕ} (hk : 2 ≤ k) (children : Fin k → α) :
    Branches α :=
  ⟨Finset.univ.val.map children, by
    simpa only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] using hk⟩

private def hierarchyBranches :
    Branches GradedHierarchy ≃ {t : GradedHierarchy // 2 ≤ t.1} :=
  Equiv.ofBijective (fun s => ⟨graftHierarchy id s, graftHierarchy_nonleaf id s⟩) (by
    constructor
    · intro a b h
      exact graftHierarchy_code_injective Function.injective_id
        (congrArg (fun t : {t : GradedHierarchy // 2 ≤ t.1} => hierarchyCode t.val) h)
    · rintro ⟨⟨n, code, grade⟩, hn⟩
      cases grade with
      | leaf => exact (by change 2 ≤ 1 at hn; omega : False).elim
      | node hk codes weights graded =>
        refine ⟨branchesOf hk (fun i => ⟨weights i, ⟨codes i, graded i⟩⟩), ?_⟩
        apply Subtype.ext
        apply hierarchyCode_injective
        rw [graftHierarchy_code, branchesOf, Multiset.map_map]
        rfl)

private def avoidingBranches (pattern : ℕ) :
    {s : Branches (GradedAvoider pattern) //
        hierarchyCode (graftHierarchy forgetAvoidance s) ≠ pattern} ≃
      {t : GradedAvoider pattern // 2 ≤ t.1} :=
  Equiv.ofBijective (fun s => by
    let t := graftHierarchy forgetAvoidance s.val
    have ht : ¬ CodeOccurs pattern t.2.val := by
      rw [show t.2.val = Encodable.encode (s.val.val.map (hierarchyCode ∘ forgetAvoidance))
        from graftHierarchy_code forgetAvoidance s.val, codeOccurs_encode]
      rintro (he | ⟨_, hc, ho⟩)
      · exact s.property ((graftHierarchy_code forgetAvoidance s.val).trans he)
      · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hc
        exact a.2.property ho
    exact ⟨⟨t.1, ⟨t.2, ht⟩⟩, graftHierarchy_nonleaf forgetAvoidance s.val⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      exact graftHierarchy_code_injective forgetAvoidance_injective
        (congrArg (fun t : {t : GradedAvoider pattern // 2 ≤ t.1} =>
          hierarchyCode (forgetAvoidance t.val)) h)
    · rintro ⟨⟨n, ⟨code, grade⟩, hv⟩, hn⟩
      obtain ⟨k, hk, children, he, _, hne⟩ :=
        (avoidingHierarchy_node_iff hn).mp ⟨grade, hv⟩
      let s := branchesOf hk children
      have hcode : hierarchyCode (graftHierarchy forgetAvoidance s) = code := by
        rw [graftHierarchy_code, show s.val = Finset.univ.val.map children from rfl,
          Multiset.map_map, he]
        rfl
      refine ⟨⟨s, hcode.trans_ne hne⟩, ?_⟩
      apply Subtype.ext
      exact forgetAvoidance_injective (hierarchyCode_injective hcode))

private theorem exists_forbiddenBranches {m : ℕ} (pattern : HierarchyClass m) (hm : 2 ≤ m) :
    ∃ s : Branches (GradedAvoider pattern.val),
      hierarchyCode (graftHierarchy forgetAvoidance s) = pattern.val ∧
        multisetWeight Sigma.fst s.val = m := by
  obtain ⟨code, grade⟩ := pattern
  cases grade with
  | leaf => omega
  | @node k hk codes weights graded =>
    classical
    have hav (i : Fin k) :
        ¬ CodeOccurs (Encodable.encode (Finset.univ.val.map codes)) (codes i) := by
      intro ho
      have hlt : weights i < ∑ j, weights j := by
        have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp
          (by simpa using (show 1 < k by omega))
        obtain ⟨j, hji⟩ := exists_ne i
        have hsum : ∑ x : Fin k, (if x = i then weights i else 0) < ∑ x, weights x := by
          apply Finset.sum_lt_sum
          · intro x _
            by_cases h : x = i
            · simp [h]
            · simp [h]
          · exact ⟨j, Finset.mem_univ j, by simpa [hji] using (graded j).positive⟩
        simpa using hsum
      rcases LeafGrading.eq_or_lt_of_occurs (.node hk codes weights graded) (graded i) ho
        with he | hgt
      · have heq := (graded i).unique (he ▸ LeafGrading.node hk codes weights graded)
        omega
      · omega
    let children (i : Fin k) : GradedAvoider (Encodable.encode (Finset.univ.val.map codes)) :=
      ⟨weights i, ⟨⟨codes i, graded i⟩, hav i⟩⟩
    let s := branchesOf hk children
    refine ⟨s, ?_, ?_⟩
    · rw [graftHierarchy_code, show s.val = Finset.univ.val.map children from rfl,
        Multiset.map_map]
      rfl
    · exact multisetWeight_univ Sigma.fst children

open D5.S3.Combinatorics.Partitions.AnalyticOddOccupation

/-- The ordinary real generating series of a family of finite leaf grades. -/
def gradedSeries (F : ℕ → Type) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.card (F n) : ℝ) * x ^ n

/-- The terms of the multiset cycle sum indexed by cycle lengths at least two. -/
def rootCycleTerm (F : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  F (x ^ (k + 2)) / (k + 2)

private theorem hasSum_gradedSeries {F : ℕ → Type} [∀ n, Finite (F n)]
    {x : ℝ} (hx : 0 ≤ x) (h : Summable (fun n => (Nat.card (F n) : ℝ) * x ^ n)) :
    HasSum (fun t : Σ n, F n => x ^ t.1) (gradedSeries F x) := by
  classical
  have hgrade (n : ℕ) : HasSum (fun _ : F n => x ^ n) ((Nat.card (F n) : ℝ) * x ^ n) := by
    let := Fintype.ofFinite (F n)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] using
      (hasSum_fintype (fun _ : F n => x ^ n))
  have htotal : Summable (fun t : Σ n, F n => x ^ t.1) :=
    (summable_sigma_of_nonneg (fun _ => pow_nonneg hx _)).2
      ⟨fun n => (hgrade n).summable, h.congr (fun n => (hgrade n).tsum_eq.symm)⟩
  exact h.hasSum.sigma_of_hasSum hgrade htotal

private theorem hasSum_except {α : Type} {f : α → ℝ} {v : ℝ} (a : α) (h : HasSum f v) :
    HasSum (fun b : {b : α // b ≠ a} => f b.val) (v - f a) := by
  have hs := (h.summable.subtype (· ≠ a)).hasSum
  have hsplit := (hasSum_singleton a f).add_compl hs
  rw [← hsplit.unique h, add_sub_cancel_left]
  exact hs

private theorem hasSum_add_exception {α : Type} {f : α → ℝ} {v : ℝ} (a : α)
    (h : HasSum (fun b : {b : α // b ≠ a} => f b.val) v) :
    HasSum f (f a + v) :=
  (hasSum_singleton a f).add_compl h

private theorem hasSum_rootMultisets {α : Type} {w : α → ℕ} {x F B : ℝ}
    (hF : HasSum (fun a => x ^ w a) F)
    (hB : HasSum (fun b : Branches α => x ^ multisetWeight w b.val) B) :
    HasSum (fun s : Multiset α => x ^ multisetWeight w s) (1 + (F + B)) := by
  let f : Multiset α → ℝ := fun s => x ^ multisetWeight w s
  let nonempty : Multiset α → Prop := fun s => s ≠ 0
  let singleton : {s // nonempty s} → Prop := fun s => s.val.card = 1
  let small : α ≃ {s // singleton s} :=
    Equiv.ofBijective (fun a => ⟨⟨{a}, by simp [nonempty]⟩, Multiset.card_singleton a⟩) (by
      constructor
      · intro a b h
        exact Multiset.singleton_inj.mp (congrArg (fun s => s.val.val) h)
      · rintro ⟨⟨s, _⟩, hs⟩
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hs
        exact ⟨a, rfl⟩)
  let large : Branches α ≃ {s // ¬ singleton s} := {
    toFun s := ⟨⟨s.val, by
      intro h
      have hs := s.property
      rw [h, Multiset.card_zero] at hs
      omega⟩, by
        have hs := s.property
        change s.val.card ≠ 1
        omega⟩
    invFun s := ⟨s.val.val, by
      have h0 := Multiset.card_pos.mpr s.val.property
      have h1 : s.val.val.card ≠ 1 := s.property
      omega⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have hsmall : HasSum (fun s : {s // singleton s} => f s.val.val) F := by
    apply small.hasSum_iff.mp
    change HasSum (fun a => x ^ multisetWeight w ({a} : Multiset α)) F
    simpa [multisetWeight] using hF
  have hlarge : HasSum (fun s : {s // ¬ singleton s} => f s.val.val) B :=
    large.hasSum_iff.mp hB
  have hn : HasSum (fun s : {s : Multiset α // s ≠ 0} => f s.val) (F + B) :=
    hsmall.add_compl (s := {s | singleton s}) hlarge
  have hall := hasSum_add_exception (0 : Multiset α) hn
  rwa [show f 0 = 1 by simp [f, multisetWeight]] at hall

private theorem hierarchy_eq_leaf_of_lt_two (t : GradedHierarchy) (ht : ¬ 2 ≤ t.1) :
    t = ⟨1, ⟨_, LeafGrading.leaf⟩⟩ := by
  obtain ⟨n, code, grade⟩ := t
  cases grade with
  | leaf => rfl
  | node hk codes weights graded =>
    let s := branchesOf hk (fun i => (⟨weights i, ⟨codes i, graded i⟩⟩ : GradedHierarchy))
    have h := graftHierarchy_nonleaf id s
    rw [graftHierarchy_weight] at h
    have he := multisetWeight_univ (α := GradedHierarchy) Sigma.fst
      (fun i : Fin _ => ⟨weights i, ⟨codes i, graded i⟩⟩)
    change 2 ≤ multisetWeight Sigma.fst s.val at h
    exact (ht ((congrArg (fun n => 2 ≤ n) he).mp h)).elim

private theorem hasSum_nonleaf {α : Type} {f : α → GradedHierarchy}
    (hf : Function.Injective f) {a : α}
    (ha : f a = ⟨1, ⟨_, LeafGrading.leaf⟩⟩) {x v : ℝ}
    (hs : HasSum (fun b => x ^ (f b).1) v) :
    HasSum (fun b : {b : α // 2 ≤ (f b).1} => x ^ (f b.val).1) (v - x) := by
  have he (b : α) : 2 ≤ (f b).1 ↔ b ≠ a := by
    constructor
    · rintro hb rfl
      simp [ha] at hb
    · intro hb
      by_contra hlt
      exact hb (hf ((hierarchy_eq_leaf_of_lt_two (f b) hlt).trans ha.symm))
  have h := (Equiv.subtypeEquivRight he).hasSum_iff.mpr (hasSum_except a hs)
  simpa only [Equiv.subtypeEquivRight_apply, Function.comp_def, ha, pow_one] using h

private theorem monomial_multisetWeight {α : Type} (w : α → ℕ) (x : ℂ)
    (d : α →₀ ℕ) :
    monomial (fun a => x ^ w a) d = x ^ multisetWeight w d.toMultiset := by
  unfold monomial Finsupp.prod multisetWeight
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Finsupp.toMultiset_apply, Finsupp.sum]
  congr 1
  let weightHom := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)
  change (∑ a ∈ d.support, w a * d a) =
    weightHom (∑ a ∈ d.support, d a • ({a} : Multiset α))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_nsmul]
  simp [weightHom, Nat.mul_comm]

set_option maxHeartbeats 600000 in
-- Elaborate the complex Euler product and real logarithm comparison together.
private theorem rootMultisets_evaluation {F : ℕ → Type} [∀ n, Finite (F n)]
    (hpos : ∀ t : Σ n, F n, 0 < t.1)
    {x M : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hg : Summable (fun n => (Nat.card (F n) : ℝ) * x ^ n))
    (hm : HasSum (fun s : Multiset (Σ n, F n) => x ^ multisetWeight Sigma.fst s) M) :
    Summable (rootCycleTerm (gradedSeries F) x) ∧
      M = Real.exp (gradedSeries F x + ∑' k, rootCycleTerm (gradedSeries F) x k) := by
  classical
  let α := Σ n, F n
  let z : α → ℝ := fun a => x ^ a.1
  have hz0 (a : α) : 0 ≤ z a := pow_nonneg hx _
  have hzx (a : α) : z a ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx hx1.le (hpos a)
  have hz1 (a : α) : z a < 1 := (hzx a).trans_lt hx1
  let f : α × ℕ → ℝ := fun p => z p.1 ^ (p.2 + 1) / (p.2 + 1)
  have hf : Summable f := by
    have hgeom : Summable (fun k : ℕ => x ^ k) := summable_geometric_of_lt_one hx hx1
    refine ((hasSum_gradedSeries hx hg).summable.mul_of_nonneg hgeom hz0
      (fun k => pow_nonneg hx k)).of_nonneg_of_le ?_ ?_
    · intro p
      exact div_nonneg (pow_nonneg (hz0 _) _) (by positivity)
    · rintro ⟨a, k⟩
      dsimp only [f]
      calc
        _ ≤ z a ^ (k + 1) :=
        div_le_self (pow_nonneg (hz0 _) _) (le_add_of_nonneg_left (Nat.cast_nonneg k))
        _ ≤ z a * x ^ k := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz0 a) (hzx a) k) (hz0 a)
  let cycle : ℕ → ℝ := fun k => gradedSeries F (x ^ (k + 1)) / (k + 1)
  have hcycle (k : ℕ) : HasSum (fun a : α => f (a, k)) (cycle k) := by
    have hp : x ^ (k + 1) ≤ x := by
      simpa only [pow_one] using pow_le_pow_of_le_one hx hx1.le (Nat.succ_pos k)
    have hk := hg.of_nonneg_of_le
      (g := fun n => (Nat.card (F n) : ℝ) * (x ^ (k + 1)) ^ n)
      (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hx _) hp n) (Nat.cast_nonneg _))
    have hs := (hasSum_gradedSeries (pow_nonneg hx (k + 1)) hk).div_const (k + 1 : ℝ)
    refine hs.congr_fun (fun a => ?_)
    simp only [f, z, ← pow_mul, Nat.mul_comm]
  have hswap : Summable (fun p : ℕ × α => f (p.2, p.1)) :=
    (Equiv.prodComm ℕ α).summable_iff.mpr hf
  have hsCycle := hswap.hasSum.prod_fiberwise hcycle
  have hlog (a : α) : HasSum (fun k => f (a, k)) (Real.log ((1 - z a)⁻¹)) := by
    have habs : |z a| < 1 := by
      rw [abs_of_nonneg (hz0 a)]
      exact hz1 a
    simpa only [Real.log_inv] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hexchange : (∑' p : α × ℕ, f p) = ∑' k, cycle k := calc
    _ = ∑' p : ℕ × α, f (p.2, p.1) := ((Equiv.prodComm ℕ α).tsum_eq f).symm
    _ = _ := hsCycle.tsum_eq.symm
  have hlogSum : HasSum (fun a => Real.log ((1 - z a)⁻¹)) (∑' k, cycle k) :=
    hexchange ▸ hf.hasSum.prod_fiberwise hlog
  have hsCycle := hsCycle.summable
  have hprod := Real.hasProd_of_hasSum_log (fun a => inv_pos.mpr (sub_pos.mpr (hz1 a))) hlogSum
  have hmonomial (d : α →₀ ℕ) :
      monomial (fun a => (z a : ℂ)) d = ((x ^ multisetWeight Sigma.fst d.toMultiset : ℝ) : ℂ) := by
    simpa only [z, Complex.ofReal_pow] using monomial_multisetWeight Sigma.fst (x : ℂ) d
  have hmComplex : HasSum (fun d : α →₀ ℕ => monomial (fun a => (z a : ℂ)) d) (M : ℂ) := by
    have h := Complex.hasSum_ofReal.mpr hm
    have he := Multiset.toFinsupp.symm.toEquiv.hasSum_iff.mpr h
    exact he.congr_fun hmonomial
  have hn : Summable (fun d : α →₀ ℕ => ‖monomial (fun a => (z a : ℂ)) d‖) := by
    have he := Multiset.toFinsupp.symm.toEquiv.summable_iff.mpr hm.summable
    refine he.congr (fun d => ?_)
    rw [hmonomial, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hx _)]
    rfl
  have hc := hasProd_inverse_eq_occupation_sum (fun a => (z a : ℂ)) hn
    (fun a => by simpa only [Complex.norm_real, Real.norm_of_nonneg (hz0 a)] using hz1 a)
  rw [hmComplex.tsum_eq] at hc
  have heq : M = Real.exp (∑' k, cycle k) := by
    apply Complex.ofReal_injective
    apply hc.unique
    have hp := hprod.map Complex.ofRealHom Complex.continuous_ofReal
    change HasProd (fun a => (((1 - z a)⁻¹ : ℝ) : ℂ))
      ((Real.exp (∑' k, cycle k) : ℝ) : ℂ) at hp
    simpa only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one] using hp
  have htail : (fun n : ℕ => cycle (n + 1)) = rootCycleTerm (gradedSeries F) x := by
    funext n
    simp only [cycle, rootCycleTerm, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have hfirst : cycle 0 = gradedSeries F x := by simp [cycle]
  refine ⟨htail ▸ (summable_nat_add_iff 1).2 hsCycle, ?_⟩
  rwa [hsCycle.tsum_eq_zero_add, hfirst, htail] at heq

/-- Total hierarchies satisfy the real root multiset identity throughout the
nonnegative part of their domain of convergence below one. -/
theorem hierarchy_root_series {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hs : Summable (fun n => (Nat.card (HierarchyClass n) : ℝ) * x ^ n)) :
    Summable (rootCycleTerm (gradedSeries HierarchyClass) x) ∧
      2 * gradedSeries HierarchyClass x + 1 - x =
        Real.exp (gradedSeries HierarchyClass x +
          ∑' k, rootCycleTerm (gradedSeries HierarchyClass) x k) := by
  let H := gradedSeries HierarchyClass x
  have ht := hasSum_gradedSeries hx hs
  have hn := hasSum_nonleaf (f := id) Function.injective_id
    (a := ⟨1, ⟨_, LeafGrading.leaf⟩⟩) rfl ht
  have hb : HasSum (fun b : Branches GradedHierarchy =>
      x ^ multisetWeight Sigma.fst b.val) (H - x) :=
    hierarchyBranches.hasSum_iff.mpr hn
  have hm := hasSum_rootMultisets ht hb
  obtain ⟨hc, he⟩ := rootMultisets_evaluation (fun t => t.2.property.positive) hx hx1 hs hm
  exact ⟨hc, by linear_combination he⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
-- Elaborating the root equivalences reduces dependent child types and proof fields.
/-- An avoiding class has the same multiset rule with a single excluded root.
For a seven-leaf pattern the correction is exactly x ^ 7. -/
theorem avoiding_hierarchy_root_series {m : ℕ} (pattern : HierarchyClass m) (hm : 2 ≤ m)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hs : Summable (fun n => (Nat.card (AvoidingHierarchy pattern.val n) : ℝ) * x ^ n)) :
    Summable (rootCycleTerm (gradedSeries (AvoidingHierarchy pattern.val)) x) ∧
      2 * gradedSeries (AvoidingHierarchy pattern.val) x + 1 - x + x ^ m =
        Real.exp (gradedSeries (AvoidingHierarchy pattern.val) x +
          ∑' k, rootCycleTerm (gradedSeries (AvoidingHierarchy pattern.val)) x k) := by
  let A := gradedSeries (AvoidingHierarchy pattern.val) x
  have ht : HasSum (fun t : GradedAvoider pattern.val => x ^ t.1) A :=
    hasSum_gradedSeries hx hs
  have hl : ¬ CodeOccurs pattern.val (Encodable.encode (0 : Multiset ℕ)) := by
    rw [codeOccurs_encode]
    rintro (he | ⟨_, hc, _⟩)
    · have h := pattern.property.unique (he ▸ LeafGrading.leaf)
      omega
    · simp at hc
  have hn := hasSum_nonleaf forgetAvoidance_injective
    (a := ⟨1, ⟨⟨_, LeafGrading.leaf⟩, hl⟩⟩) rfl ht
  have hb : HasSum (fun b : {b : Branches (GradedAvoider pattern.val) //
      hierarchyCode (graftHierarchy forgetAvoidance b) ≠ pattern.val} =>
        x ^ multisetWeight Sigma.fst b.val.val) (A - x) :=
    (avoidingBranches pattern.val).hasSum_iff.mpr hn
  obtain ⟨bad, hbad, hweight⟩ := exists_forbiddenBranches pattern hm
  have he (b : Branches (GradedAvoider pattern.val)) :
      (hierarchyCode (graftHierarchy forgetAvoidance b) ≠ pattern.val) ↔ b ≠ bad := by
    have hi : Function.Injective (hierarchyCode ∘ graftHierarchy
        (@forgetAvoidance pattern.val)) := graftHierarchy_code_injective forgetAvoidance_injective
    exact ⟨fun h eq => h ((congrArg (hierarchyCode ∘ graftHierarchy _) eq).trans hbad),
      fun h eq => h (hi (eq.trans hbad.symm))⟩
  let branchValue (b : Branches (GradedAvoider pattern.val)) := x ^ multisetWeight Sigma.fst b.val
  have hb' : HasSum (fun b : {b : Branches (GradedAvoider pattern.val) // b ≠ bad} =>
      branchValue b.val) (A - x) :=
    (Equiv.subtypeEquivRight he).hasSum_iff.mp hb
  have hfull : HasSum branchValue (x ^ m + (A - x)) := by
    have h := hasSum_add_exception (f := branchValue) bad hb'
    have hv : branchValue bad = x ^ m := congrArg (fun n : ℕ => x ^ n) hweight
    rwa [hv] at h
  have hall : HasSum
      (fun s : Multiset (GradedAvoider pattern.val) => x ^ multisetWeight Sigma.fst s)
      (1 + (A + (x ^ m + (A - x)))) := hasSum_rootMultisets ht hfull
  obtain ⟨hc, he⟩ := rootMultisets_evaluation
    (F := AvoidingHierarchy pattern.val) (fun t => t.2.1.property.positive) hx hx1 hs hall
  refine ⟨hc, ?_⟩
  change 2 * A + 1 - x + x ^ m = _
  rw [← he]
  ring

/-- The finite count series containing leaf grades strictly below the cutoff. -/
def gradedPartial (F : ℕ → Type) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (Nat.card (F n) : ℝ) * x ^ n

private abbrev CutGrade (F : ℕ → Type) (N n : ℕ) := {_t : F n // n < N}

private theorem cutGrade_hasSum (F : ℕ → Type) (N : ℕ) (x : ℝ) :
    HasSum (fun n => (Nat.card (CutGrade F N n) : ℝ) * x ^ n) (gradedPartial F N x) := by
  have hcard (n : ℕ) (hn : n < N) : Nat.card (CutGrade F N n) = Nat.card (F n) :=
    Nat.card_congr ⟨Subtype.val, fun t => ⟨t, hn⟩, fun _ => rfl, fun _ => rfl⟩
  have hcard' (n : ℕ) (hn : ¬ n < N) : Nat.card (CutGrade F N n) = 0 := by
    have : IsEmpty (CutGrade F N n) := ⟨fun t => hn t.property⟩
    exact Nat.card_of_isEmpty
  have he : (∑ n ∈ Finset.range N, (Nat.card (CutGrade F N n) : ℝ) * x ^ n) =
      gradedPartial F N x := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hcard n (Finset.mem_range.mp hn)]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [hcard' n (fun h => hn (Finset.mem_range.mpr h)), Nat.cast_zero, zero_mul]

private def uncut {F : ℕ → Type} {N : ℕ} (t : Σ n, CutGrade F N n) : Σ n, F n :=
  ⟨t.1, t.2.val⟩

private theorem uncut_injective {F : ℕ → Type} {N : ℕ} :
    Function.Injective (@uncut F N) := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (Sigma.mk n) (Subtype.ext (Sigma.mk.inj_iff.mp h).2.eq)

private theorem card_le_multisetWeight {α : Type} {w : α → ℕ}
    (hw : ∀ a, 0 < w a) (s : Multiset α) : s.card ≤ multisetWeight w s := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetWeight]
  | cons a s ih =>
    have ha := hw a
    simp only [multisetWeight, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    omega

private theorem child_weight_lt {α : Type} {w : α → ℕ} (hw : ∀ a, 0 < w a)
    (s : Branches α) {a : α} (ha : a ∈ s.val) : w a < multisetWeight w s.val := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hs := s.property
  have h := card_le_multisetWeight hw t
  rw [ht, Multiset.card_cons] at hs
  rw [ht, multisetWeight, Multiset.map_cons, Multiset.sum_cons]
  change _ ≤ (t.map w).sum at h
  omega

private def cutBranch {F : ℕ → Type} {N : ℕ} (s : Branches (Σ n, F n))
    (h : ∀ a ∈ s.val, a.1 < N) : Branches (Σ n, CutGrade F N n) :=
  ⟨s.val.pmap (fun a ha => ⟨a.1, ⟨a.2, ha⟩⟩) h, by simpa using s.property⟩

private theorem cutBranch_map {F : ℕ → Type} {N : ℕ} (s : Branches (Σ n, F n))
    (h : ∀ a ∈ s.val, a.1 < N) : (cutBranch s h).val.map uncut = s.val := by
  rw [cutBranch, Multiset.map_pmap]
  change Multiset.pmap (p := fun a : Σ n, F n => a.1 < N) (fun a _ => id a) s.val h = s.val
  rw [Multiset.pmap_eq_map, Multiset.map_id]

private theorem cutBranch_weight {F : ℕ → Type} {N : ℕ} (s : Branches (Σ n, F n))
    (h : ∀ a ∈ s.val, a.1 < N) :
    multisetWeight Sigma.fst (cutBranch s h).val = multisetWeight Sigma.fst s.val := by
  conv_rhs => rw [← cutBranch_map s h]
  simp only [multisetWeight, Multiset.map_map]
  rfl

private theorem summable_multisetWeight {α : Type} {w : α → ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x < 1) (hw : ∀ a, 0 < w a) (hs : Summable (fun a => x ^ w a)) :
    Summable (fun s : Multiset α => x ^ multisetWeight w s) := by
  classical
  let u (k : ℕ) := x ^ (k - 1)
  have hu : Summable u := (summable_nat_add_iff 1).mp (by
    simpa [u] using summable_geometric_of_lt_one hx hx1)
  let g (p : α × ℕ) : ℝ := if p.2 = 0 then 0 else (x ^ w p.1) ^ p.2
  have hg (p : α × ℕ) : 0 ≤ g p :=
    ite_nonneg le_rfl (pow_nonneg (pow_nonneg hx _) _)
  have hsum : Summable g := by
    have hp := hs.mul_of_nonneg hu (fun _ => pow_nonneg hx _) (fun _ => pow_nonneg hx _)
    apply hp.of_nonneg_of_le hg
    rintro ⟨a, k⟩
    cases k with
    | zero => simpa [g, u] using (pow_nonneg hx (w a))
    | succ k =>
      have hpow : x ^ w a ≤ x := by
        simpa only [pow_one] using pow_le_pow_of_le_one hx hx1.le (hw a)
      simp only [g, u, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hx _) hpow _) (pow_nonneg hx _)
  have hsets := summable_finsetProd_of_summable_nonneg hg hsum
  apply (hsets.comp_injective ((Finsupp.graph_injective α ℕ).comp
    Multiset.toFinsupp.injective)).congr
  intro s
  let d := Multiset.toFinsupp s
  change (∏ p ∈ d.graph, g p) = _
  rw [Finsupp.graph, Finset.prod_map]
  have he : (∏ a ∈ d.support, g (a, d a)) = ∏ a ∈ d.support, (x ^ w a) ^ d a :=
    Finset.prod_congr rfl fun a ha => ite_eq_right (Finsupp.mem_support_iff.mp ha)
  change (∏ a ∈ d.support, g (a, d a)) = _
  rw [he]
  apply Complex.ofReal_injective
  push_cast
  simpa only [monomial, Finsupp.prod, d, Multiset.toFinsupp_toMultiset]
    using monomial_multisetWeight w (x : ℂ) d

private theorem cutBranches_evaluation (F : ℕ → Type) [∀ n, Finite (F n)]
    (hpos : ∀ t : Σ n, F n, 0 < t.1) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun s : Branches (Σ n, CutGrade F N n) => x ^ multisetWeight Sigma.fst s.val)
      (Real.exp (gradedPartial F N x + ∑' k, rootCycleTerm (gradedPartial F N) x k)
        - 1 - gradedPartial F N x) := by
  have hcut : gradedSeries (CutGrade F N) = gradedPartial F N := by
    funext y
    exact (cutGrade_hasSum F N y).tsum_eq
  have hs := (cutGrade_hasSum F N x).summable
  have ht := hasSum_gradedSeries hx hs
  have hm : Summable (fun s : Multiset (Σ n, CutGrade F N n) =>
      x ^ multisetWeight Sigma.fst s) :=
    summable_multisetWeight hx hx1 (fun t => hpos (uncut t)) ht.summable
  have hb : Summable (fun s : Branches (Σ n, CutGrade F N n) =>
      x ^ multisetWeight Sigma.fst s.val) := hm.subtype (fun s => 2 ≤ s.card)
  obtain ⟨_, he⟩ := rootMultisets_evaluation (F := CutGrade F N) (fun t => hpos (uncut t))
    hx hx1 hs (hasSum_rootMultisets ht hb.hasSum)
  rw [hcut] at he
  have hval : (∑' s : Branches (Σ n, CutGrade F N n), x ^ multisetWeight Sigma.fst s.val) =
      Real.exp (gradedPartial F N x + ∑' k, rootCycleTerm (gradedPartial F N) x k) -
        1 - gradedPartial F N x := by linarith
  exact hval ▸ hb.hasSum

private theorem cut_total_nonleaf_evaluation {F : ℕ → Type} [∀ n, Finite (F n)]
    (f : (Σ n, F n) → GradedHierarchy) (hf : Function.Injective f)
    (hweight : ∀ t, (f t).1 = t.1) {a : Σ n, F n}
    (ha : f a = ⟨1, ⟨_, LeafGrading.leaf⟩⟩) {N : ℕ} (hN : 1 < N) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun t : {t : Σ n, CutGrade F N n // 2 ≤ t.1} => x ^ t.val.1)
      (gradedPartial F N x - x) := by
  have ha₁ : a.1 = 1 := (hweight a).symm.trans (congrArg Sigma.fst ha)
  let ac : Σ n, CutGrade F N n := ⟨a.1, ⟨a.2, ha₁ ▸ hN⟩⟩
  have hw (t : Σ n, CutGrade F N n) : (f (uncut t)).1 = t.1 := hweight _
  have hs := hasSum_gradedSeries hx (cutGrade_hasSum F N x).summable
  unfold gradedSeries at hs
  rw [(cutGrade_hasSum F N x).tsum_eq] at hs
  have ht := hasSum_nonleaf (hf.comp uncut_injective) (a := ac) ha
    (hs.congr_fun fun t => congrArg (fun n : ℕ => x ^ n) (hw t))
  let e := Equiv.subtypeEquivRight (fun t : Σ n, CutGrade F N n =>
    show (2 ≤ t.1) ↔ (2 ≤ (f (uncut t)).1) by rw [hw])
  apply (e.hasSum_iff.mpr ht).congr_fun
  intro t
  change x ^ t.val.1 = x ^ (f (uncut t.val)).1
  rw [hw]

/-- Bounding the finite total series by all multisets of the strictly smaller grades. -/
theorem hierarchy_partial_step {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    gradedPartial HierarchyClass (N + 1) x ≤
      x + Real.exp (gradedPartial HierarchyClass N x +
        ∑' k, rootCycleTerm (gradedPartial HierarchyClass N) x k) -
        1 - gradedPartial HierarchyClass N x := by
  let source := {t : Σ n, CutGrade HierarchyClass (N + 1) n // 2 ≤ t.1}
  let e (t : source) := hierarchyBranches.symm ⟨uncut t.val, t.property⟩
  have hw (t : source) : multisetWeight Sigma.fst (e t).val = t.val.1 := by
    have h := congrArg (fun a : {a : GradedHierarchy // 2 ≤ a.1} => a.val.1)
      (hierarchyBranches.apply_symm_apply ⟨uncut t.val, t.property⟩)
    exact h
  let lift (t : source) : Branches (Σ n, CutGrade HierarchyClass N n) :=
    cutBranch (e t) (fun a ha => by
      have h := child_weight_lt (fun a : GradedHierarchy => a.2.property.positive) (e t) ha
      rw [hw] at h
      exact h.trans_le (Nat.lt_succ_iff.mp t.val.2.property))
  have hi : Function.Injective lift := by
    intro a b h
    have h' := congrArg (fun s : Branches (Σ n, CutGrade HierarchyClass N n) =>
      s.val.map (@uncut HierarchyClass N)) h
    simp only [lift, cutBranch_map] at h'
    have he := hierarchyBranches.symm.injective (Subtype.ext h')
    exact Subtype.ext (uncut_injective (congrArg Subtype.val he))
  have hs := cut_total_nonleaf_evaluation id Function.injective_id (fun _ => rfl)
    (a := ⟨1, ⟨_, LeafGrading.leaf⟩⟩) rfl (by omega : 1 < N + 1) hx
  have hb := cutBranches_evaluation HierarchyClass (fun a => a.2.property.positive) N hx hx1
  have hle := hasSum_le_inj lift hi (fun _ _ => pow_nonneg hx _) (fun t =>
    le_of_eq (congrArg (fun n : ℕ => x ^ n) ((cutBranch_weight _ _).trans (hw t))).symm) hs hb
  linarith

/-- The finite avoiding series is bounded by the multiset series on its previous
grades with one forbidden root removed. All occurrences of each child are kept. -/
theorem avoiding_hierarchy_partial_step {m : ℕ} (p : HierarchyClass m) (hm : 2 ≤ m)
    {N : ℕ} (hN : m ≤ N) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    gradedPartial (AvoidingHierarchy p.val) (N + 1) x ≤
      x - x ^ m + Real.exp (gradedPartial (AvoidingHierarchy p.val) N x +
        ∑' k, rootCycleTerm (gradedPartial (AvoidingHierarchy p.val) N) x k) -
        1 - gradedPartial (AvoidingHierarchy p.val) N x := by
  let F := AvoidingHierarchy p.val
  let source := {t : Σ n, CutGrade F (N + 1) n // 2 ≤ t.1}
  let e (t : source) := (avoidingBranches p.val).symm ⟨uncut t.val, t.property⟩
  have hw (t : source) : multisetWeight Sigma.fst (e t).val.val = t.val.1 := by
    have h := congrArg (fun a : {a : GradedAvoider p.val // 2 ≤ a.1} => a.val.1)
      ((avoidingBranches p.val).apply_symm_apply ⟨uncut t.val, t.property⟩)
    exact h
  have hpos (a : Σ n, F n) : 0 < a.1 := a.2.val.property.positive
  obtain ⟨bad, hbad, hbadw⟩ := exists_forbiddenBranches p hm
  let badCut : Branches (Σ n, CutGrade F N n) :=
    cutBranch bad (fun a ha => by
      have h := child_weight_lt hpos bad ha
      rw [hbadw] at h
      exact h.trans_le hN)
  let lift (t : source) : {s : Branches (Σ n, CutGrade F N n) // s ≠ badCut} :=
    ⟨cutBranch (e t).val (fun a ha => by
      have h := child_weight_lt hpos (e t).val ha
      rw [hw] at h
      exact h.trans_le (Nat.lt_succ_iff.mp t.val.2.property)), by
      intro h
      have he := congrArg (fun s : Branches (Σ n, CutGrade F N n) => s.val.map (@uncut F N)) h
      simp only [badCut, cutBranch_map] at he
      exact (e t).property ((congrArg (hierarchyCode ∘ graftHierarchy forgetAvoidance)
        (Subtype.ext he)).trans hbad)⟩
  have hi : Function.Injective lift := by
    intro a b h
    have h' := congrArg (fun s : {s : Branches (Σ n, CutGrade F N n) // s ≠ badCut} =>
      s.val.val.map (@uncut F N)) h
    simp only [lift, cutBranch_map] at h'
    have he := (avoidingBranches p.val).symm.injective (Subtype.ext (Subtype.ext h'))
    exact Subtype.ext (uncut_injective (congrArg Subtype.val he))
  have hl : ¬ CodeOccurs p.val (Encodable.encode (0 : Multiset ℕ)) := by
    rw [codeOccurs_encode]
    rintro (he | ⟨_, hc, _⟩)
    · have h := p.property.unique (he ▸ LeafGrading.leaf)
      omega
    · simp at hc
  have hs := cut_total_nonleaf_evaluation (@forgetAvoidance p.val) forgetAvoidance_injective
    (fun _ => rfl) (a := ⟨1, ⟨⟨_, LeafGrading.leaf⟩, hl⟩⟩) rfl (by omega : 1 < N + 1) hx
  have hb := hasSum_except badCut (cutBranches_evaluation F hpos N hx hx1)
  have hle := hasSum_le_inj lift hi (fun _ _ => pow_nonneg hx _) (fun t =>
    le_of_eq (congrArg (fun n : ℕ => x ^ n) ((cutBranch_weight _ _).trans (hw t))).symm) hs hb
  rw [show multisetWeight Sigma.fst badCut.val = m from
    (cutBranch_weight _ _).trans hbadw] at hle
  linarith

#print axioms hierarchy_root_series
#print axioms avoiding_hierarchy_root_series

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
