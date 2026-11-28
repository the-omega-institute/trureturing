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
  refine ⟨multisetWeight (Sigma.fst ∘ e) s.val,
    ⟨Encodable.encode (s.val.map (hierarchyCode ∘ e)), ?_⟩⟩
  have h := LeafGrading.node_fintype (I := s.val)
    (by simpa using s.property) (fun a => hierarchyCode (e a)) (fun a => (e a).1)
    (fun a => (e a).2.property)
  simpa only [Multiset.map_univ, Finset.sum_eq_multiset_sum, multisetWeight] using h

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
      | leaf => omega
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
        rw [graftHierarchy_code, branchesOf, Multiset.map_map, he]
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
        haveI : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hk)
        obtain ⟨j, hji⟩ := exists_ne i
        have hsum : ∑ x : Fin k, (if x = i then weights i else 0) < ∑ x, weights x := by
          apply Finset.sum_lt_sum
          · intro x _
            split <;> simp
          · exact ⟨j, Finset.mem_univ j, by simpa [hji] using (graded j).positive⟩
        simpa using hsum
      rcases LeafGrading.eq_or_lt_of_occurs (.node hk codes weights graded) (graded i) ho
        with he | hgt
      · have heq := (graded i).unique (he ▸ LeafGrading.node hk codes weights graded)
        omega
      · omega
    let s := branchesOf hk (fun i => ⟨weights i, ⟨⟨codes i, graded i⟩, hav i⟩⟩)
    refine ⟨s, ?_, ?_⟩
    · rw [graftHierarchy_code, branchesOf, Multiset.map_map]
      rfl
    · exact multisetWeight_univ Sigma.fst _

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
