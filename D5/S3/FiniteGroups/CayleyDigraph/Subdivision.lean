/- GID: D5/S3/FiniteGroups/CayleyDigraph/Subdivision
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CayleyDigraph/Subdivision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With injective path codes, subdivision forces every Cayley digraph automorphism to be a left translation. -/

import D5.S3.FiniteGroups.SuccessorQuotient
import OmegaBuild.Commands

/-! The core of the digraph is a copy of the group. There is a directed path
from each core vertex for each right-multiplication label, including two labels
for the identity. Subdivision assigns lengths to these paths and gives them
explicit internal vertices that can carry weights. Distinct lengths allow
automorphisms to recover the labels. Frucht's graph realization theorem
supplies the classical existence context. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CayleyDigraph.Subdivision

open SuccessorQuotient (relationAut)

variable {H : Type*}

/-- The extra label and the ordinary identity label both act as the identity. -/
def labelValue [One H] (label : Option H) : H := label.getD 1

/-- Internal positions count down to zero, which is one arrow from the target core. -/
inductive Vertex (code : Option H → ℕ) where
  | core (g : H)
  | internal (g : H) (label : Option H) (position : Fin (code label + 1))

variable {code : Option H → ℕ}

instance [One H] : Inhabited (Vertex code) := ⟨.core 1⟩

instance [Finite H] : Finite (Vertex code) := by
  let encode : Vertex code → H ⊕ (H × Σ l : Option H, Fin (code l + 1))
    | .core g => .inl g
    | .internal g l i => .inr (g, ⟨l, i⟩)
  apply Finite.of_injective encode
  intro v w h
  cases v <;> cases w <;> simp_all [encode]

/-- The first internal vertex of the path from g with the given label. -/
def entry (g : H) (label : Option H) : Vertex code :=
  .internal g label (Fin.last (code label))

/-- The unique successor of an internal vertex. -/
def advance [Mul H] [One H] (g : H) (label : Option H)
    (position : Fin (code label + 1)) : Vertex code :=
  if position.val = 0 then .core (g * labelValue label)
  else .internal g label ⟨position.val - 1, by have := position.isLt; omega⟩

/-- Arrows start a labeled path at a core or advance one step along the current path. -/
def adj [Mul H] [One H] : Vertex code → Vertex code → Prop
  | .core g, w => ∃ label, w = entry g label
  | .internal g label position, w => w = advance g label position

theorem adj_irrefl [Mul H] [One H] (v : Vertex code) : ¬ adj v v := by
  revert v
  rintro (g | ⟨g, label, i⟩) h
  · obtain ⟨label, hh⟩ := h
    cases hh
  · change Vertex.internal g label i = advance g label i at h
    by_cases hi : i.val = 0
    · simp [advance, hi] at h
    · have he : i.val = i.val - 1 := by
        simpa [advance, hi, Fin.ext_iff] using h
      omega

variable [Group H]

private theorem reach_chain (g : H) (label : Option H) (j : Fin (code label + 1))
    (i : ℕ) (hi : i ≤ j.val) :
    Relation.ReflTransGen adj (.internal g label j)
      (.internal g label ⟨i, hi.trans_lt j.isLt⟩ : Vertex code) := by
  generalize hm : j.val - i = n
  induction n generalizing j with
  | zero =>
    have he : j.val = i := by omega
    have same := congrArg (Vertex.internal g label) (Fin.ext he :
      j = ⟨i, hi.trans_lt j.isLt⟩)
    rw [← same]
  | succ n ih =>
    have hj : j.val ≠ 0 := by omega
    let prev : Fin (code label + 1) := ⟨j.val - 1, (Nat.sub_le ..).trans_lt j.isLt⟩
    have hip : i ≤ prev.val := by change i ≤ j.val - 1; omega
    have hn : prev.val - i = n := by change j.val - 1 - i = n; omega
    have edge : adj (.internal g label j : Vertex code) (.internal g label prev) := by
      change Vertex.internal g label prev = advance g label j
      simp [advance, hj, prev]
    exact (ih prev hip hn).head edge

private theorem reach_finish (g : H) (label : Option H) (j : Fin (code label + 1)) :
    Relation.ReflTransGen adj (.internal g label j : Vertex code)
      (.core (g * labelValue label)) := by
  refine (reach_chain g label j 0 (Nat.zero_le _)).tail ?_
  simp [adj, advance]

private theorem reach_cores (g h : H) :
    Relation.ReflTransGen adj (.core g : Vertex code) (.core h) := by
  have edge : adj (.core g : Vertex code) (entry g (some (g⁻¹ * h))) :=
    ⟨some (g⁻¹ * h), rfl⟩
  have path := reach_finish g (some (g⁻¹ * h)) (Fin.last (code (some (g⁻¹ * h))))
  simpa [labelValue] using path.head edge

private theorem reach_vertices (v w : Vertex code) : Relation.ReflTransGen adj v w := by
  obtain ⟨g, fromV⟩ : ∃ g, Relation.ReflTransGen adj v (.core g) := by
    cases v with
    | core g => exact ⟨g, .refl⟩
    | internal g label i => exact ⟨_, reach_finish g label i⟩
  cases w with
  | core h => exact fromV.trans (reach_cores g h)
  | internal h label i =>
    have edge : adj (.core h : Vertex code) (entry h label) := ⟨label, rfl⟩
    exact (fromV.trans (reach_cores g h)).trans
      ((reach_chain h label (Fin.last (code label)) i.val (Nat.le_of_lt_succ i.isLt)).head edge)

theorem stronglyConnected (v w : Vertex code) : Relation.TransGen adj v w := by
  cases v with
  | core g =>
    have edge : adj (.core g : Vertex code) (entry g none) := ⟨none, rfl⟩
    exact Relation.TransGen.head' edge (reach_vertices (entry g none) w)
  | internal g label i =>
    have edge : adj (.internal g label i : Vertex code) (advance g label i) := rfl
    exact Relation.TransGen.head' edge (reach_vertices (advance g label i) w)

private def branching (v : Vertex code) : Prop :=
  ∃ x y, adj v x ∧ adj v y ∧ x ≠ y

private theorem core_branching (g : H) : branching (.core g : Vertex code) := by
  refine ⟨entry g none, entry g (some 1), ⟨none, rfl⟩, ⟨some 1, rfl⟩, ?_⟩
  simp [entry]

private theorem internal_not_branching (g : H) (label : Option H)
    (i : Fin (code label + 1)) : ¬ branching (.internal g label i : Vertex code) := by
  rintro ⟨x, y, (hx : x = _), (hy : y = _), hxy⟩
  exact hxy (hx.trans hy.symm)

private theorem map_branching (σ : relationAut (adj (code := code))) {v : Vertex code}
    (h : branching v) : branching (σ.val v) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  exact ⟨σ.val x, σ.val y, (σ.property v x).mpr hx, (σ.property v y).mpr hy,
    fun he => hxy (σ.val.injective he)⟩

private theorem branching_map_iff (σ : relationAut (adj (code := code))) (v : Vertex code) :
    branching (σ.val v) ↔ branching v := by
  refine ⟨fun h => ?_, map_branching σ⟩
  have back := map_branching σ⁻¹ h
  change branching (σ.val.symm (σ.val v)) at back
  simpa only [Equiv.symm_apply_apply] using back

/-- An intrinsic observation of the number of arrows to the first branching vertex. -/
private def firstBranch : ℕ → Vertex code → Prop
  | 0, v => branching v
  | n + 1, v => ¬ branching v ∧ ∃ w, adj v w ∧ firstBranch n w

private theorem firstBranch_map (σ : relationAut (adj (code := code))) (n : ℕ)
    {v : Vertex code} (h : firstBranch n v) : firstBranch n (σ.val v) := by
  induction n generalizing v with
  | zero => exact map_branching σ h
  | succ n ih =>
    obtain ⟨hn, w, hvw, hw⟩ := h
    exact ⟨fun hb => hn ((branching_map_iff σ v).mp hb), σ.val w,
      (σ.property v w).mpr hvw, ih hw⟩

private theorem firstBranch_core (n : ℕ) (g : H) :
    firstBranch n (.core g : Vertex code) ↔ n = 0 := by
  cases n <;> simp [firstBranch, core_branching g]

private theorem firstBranch_internal (n : ℕ) (g : H) (label : Option H)
    (i : Fin (code label + 1)) :
    firstBranch n (.internal g label i : Vertex code) ↔ n = i.val + 1 := by
  induction n generalizing i with
  | zero => simp [firstBranch, internal_not_branching]
  | succ n ih =>
    have step : firstBranch (n + 1) (.internal g label i : Vertex code) ↔
        firstBranch n (advance g label i) := by
      simp [firstBranch, internal_not_branching, adj]
    rw [step]
    by_cases hi : i.val = 0
    · simp [advance, hi, firstBranch_core]
    · simp only [advance, ite_eq_right hi, ih]
      omega

private def origin : Vertex code → H
  | .core g => g
  | .internal g _ _ => g

private def coreImage (σ : relationAut (adj (code := code))) (g : H) : H :=
  origin (σ.val (.core g))

private theorem map_core (σ : relationAut (adj (code := code))) (g : H) :
    σ.val (.core g) = .core (coreImage σ g) := by
  have h := map_branching σ (core_branching g)
  unfold coreImage
  cases he : σ.val (.core g) with
  | core x => rfl
  | internal x label i =>
    exact False.elim (internal_not_branching x label i (he ▸ h))

private theorem map_entry (hcode : Function.Injective code)
    (σ : relationAut (adj (code := code))) (g : H) (label : Option H) :
    σ.val (entry g label) = entry (coreImage σ g) label := by
  have edge := (σ.property (.core g) (entry g label)).mpr ⟨label, rfl⟩
  rw [map_core] at edge
  obtain ⟨other, he⟩ := edge
  have start : firstBranch (code label + 1) (entry g label : Vertex code) :=
    (firstBranch_internal _ _ _ _).mpr rfl
  have finish := firstBranch_map σ _ start
  rw [he] at finish
  have hl := (firstBranch_internal _ _ _ _).mp finish
  obtain rfl : label = other := hcode (Nat.add_right_cancel hl)
  exact he

private theorem map_advance (σ : relationAut (adj (code := code))) {g h : H}
    {label : Option H} {i : Fin (code label + 1)}
    (he : σ.val (.internal g label i) = .internal h label i) :
    σ.val (advance g label i) = advance h label i := by
  have edge := (σ.property (.internal g label i) (advance g label i)).mpr rfl
  rw [he] at edge
  exact edge

private theorem map_internal (hcode : Function.Injective code)
    (σ : relationAut (adj (code := code))) (g : H) (label : Option H)
    (i : Fin (code label + 1)) :
    σ.val (.internal g label i) = .internal (coreImage σ g) label i := by
  have aux (n : ℕ) (hn : n ≤ code label) :
      σ.val (.internal g label ⟨code label - n, by omega⟩) =
        .internal (coreImage σ g) label ⟨code label - n, by omega⟩ := by
    induction n with
    | zero => simpa [entry, Fin.last] using map_entry hcode σ g label
    | succ n ih =>
      have hprev : n ≤ code label := by omega
      have hpos : code label - n ≠ 0 := by omega
      have hadd : code label - n - 1 = code label - (n + 1) := by omega
      simpa [advance, hpos, hadd] using map_advance σ (ih hprev)
  have hi : code label - (code label - i.val) = i.val := by have := i.isLt; omega
  simpa [hi] using aux (code label - i.val) (by omega)

private theorem coreImage_mul_label (hcode : Function.Injective code)
    (σ : relationAut (adj (code := code))) (g : H)
    (label : Option H) : coreImage σ (g * labelValue label) = coreImage σ g * labelValue label := by
  let i : Fin (code label + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have he := map_advance σ (map_internal hcode σ g label i)
  have hcore : σ.val (.core (g * labelValue label)) =
      .core (coreImage σ g * labelValue label) := by
    simpa [advance, i] using he
  rw [map_core] at hcore
  exact Vertex.core.inj hcore

private theorem coreImage_eq (hcode : Function.Injective code)
    (σ : relationAut (adj (code := code))) (g : H) :
    coreImage σ g = coreImage σ 1 * g := by
  simpa [labelValue] using coreImage_mul_label hcode σ 1 (some g)

/-- Left multiplication changes the starting group element and keeps path coordinates. -/
def translateVertex (a : H) : Vertex code → Vertex code
  | .core g => .core (a * g)
  | .internal g label i => .internal (a * g) label i

private def translatePerm (a : H) : Equiv.Perm (Vertex code) where
  toFun := translateVertex a
  invFun := translateVertex a⁻¹
  left_inv v := by cases v <;> simp [translateVertex]
  right_inv v := by cases v <;> simp [translateVertex]

private theorem translate_adj (a : H) {v w : Vertex code} (h : adj v w) :
    adj (translateVertex a v) (translateVertex a w) := by
  cases v with
  | core g =>
    obtain ⟨label, rfl⟩ := h
    exact ⟨label, rfl⟩
  | internal g label i =>
    change w = advance g label i at h
    subst w
    change translateVertex a (advance g label i) = advance (a * g) label i
    by_cases hi : i.val = 0 <;> simp [advance, hi, translateVertex, mul_assoc]

/-- The actual left-translation automorphism of the subdivided Cayley digraph. -/
def leftTranslation (a : H) : relationAut (adj (code := code)) :=
  ⟨translatePerm a, by
    intro v w
    refine ⟨fun h => ?_, translate_adj a⟩
    have back := translate_adj a⁻¹ h
    change adj ((translatePerm a).symm ((translatePerm a) v))
      ((translatePerm a).symm ((translatePerm a) w)) at back
    simpa only [Equiv.symm_apply_apply] using back⟩

/-- Every relation automorphism is the left translation determined by the image of core 1. -/
def autEquiv (hcode : Function.Injective code) : H ≃* relationAut (adj (code := code)) where
  toFun := leftTranslation
  invFun σ := coreImage σ 1
  left_inv a := mul_one a
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    change translateVertex (coreImage σ 1) v = σ.val v
    cases v with
    | core g => rw [map_core, coreImage_eq hcode σ g]; rfl
    | internal g label i => rw [map_internal hcode, coreImage_eq hcode σ g]; rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    change translateVertex (a * b) v = translateVertex a (translateVertex b v)
    cases v <;> simp [translateVertex, mul_assoc]

end D5.S3.FiniteGroups.CayleyDigraph.Subdivision
