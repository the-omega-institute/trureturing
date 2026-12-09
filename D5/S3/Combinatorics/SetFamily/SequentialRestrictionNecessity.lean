/- GID: D5/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/SequentialRestrictionNecessity
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Universal sequential preservation characterizes finite connected covers. -/

/- Source: Atserias--Kolaitis, ICDT 2026, Theorems 14--15 and Corollary 16,
   DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0.
   The arbitrary-scope restriction-system formulation uses a Boolean separator. -/

import D5.S3.Combinatorics.SetFamily.SequentialRestriction
import D5.S3.ConceptDynamics.SpacetimeWorld.NaturalJoin
import Mathlib.Data.Set.UnionLift

/-! Operational necessity for sequential preservation on arbitrary scope families. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity

open Set SequentialRestriction WeakGammaCycleCover
open D5.S3.ConceptDynamics.SpacetimeWorld

universe u v

/-- Every bounded sequential evaluation preserves every input and agrees with
the next input on the complete overlap, under all original attachments. -/
def UniversalSequentialPreservation {V : Type u} (H : Set (Set V)) : Prop :=
  ∀ (R : RestrictionSystem.{u, v} V) (n : ℕ) (X : ℕ → Set V)
    (r : ∀ i, i < n → R.Data (X i)),
    (∀ i < n, X i ∈ H) →
    (∀ (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < n), i < k →
      R.restrict inter_subset_left (r i hi) = R.restrict inter_subset_right (r k hk)) →
    (∀ t, 1 ≤ t → t < n → (X t ∩ prefixUnion X t).Nonempty) →
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (i : ℕ) (hij : i < j),
      R.restrict (scope_in_prefix X hij) (evaluate R X r j hj hjn) =
        r i (lt_of_lt_of_le hij hjn)) ∧
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n),
      R.restrict inter_subset_left (evaluate R X r j hj hjn.le) =
        R.restrict inter_subset_right (r j hjn))

private abbrev Tuple (A : Set (Fin 2)) := A → Bool

private abbrev restrictTuple {A B : Set (Fin 2)} (h : A ⊆ B) : Tuple B → Tuple A :=
  Set.domRestrict₂ (π := fun _ : Fin 2 => Bool) h

private def project {A B : Set (Fin 2)} (h : A ⊆ B) (r : Set (Tuple B)) :
    Set (Tuple A) := restrictTuple h '' r

private theorem glue {A B : Set (Fin 2)} (f : Tuple A) (g : Tuple B)
    (h : restrictTuple inter_subset_left f = restrictTuple inter_subset_right g) :
    ∃ w : Tuple (A ∪ B), restrictTuple subset_union_left w = f ∧
      restrictTuple subset_union_right w = g := by
  let S : Bool → Set (Fin 2) := fun b => if b then B else A
  let F : (b : Bool) → Tuple (S b)
    | false => f
    | true => g
  have agree : ∀ (i j : Bool) (x : Fin 2) (hi : x ∈ S i) (hj : x ∈ S j),
      F i ⟨x, hi⟩ = F j ⟨x, hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact congrFun h ⟨x, hi, hj⟩
    · exact (congrFun h ⟨x, hj, hi⟩).symm
    · rfl
  have cover : A ∪ B ⊆ ⋃ b, S b := by
    intro x hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨false, hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  refine ⟨Set.iUnionLift S F agree (A ∪ B) cover, ?_, ?_⟩
  · funext x
    exact Set.iUnionLift_mk (S := S) (f := F) (hf := agree) (hT := cover)
      (i := false) x (Or.inl x.property)
  · funext x
    exact Set.iUnionLift_mk (S := S) (f := F) (hf := agree) (hT := cover)
      (i := true) x (Or.inr x.property)

private theorem join_marginals (A B : Set (Fin 2)) (r : Set (Tuple A))
    (s : Set (Tuple B)) (h : project inter_subset_left r = project inter_subset_right s) :
    project subset_union_left (NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool) A B r s) = r ∧
      project subset_union_right
        (NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool) A B r s) = s := by
  have maps := (NaturalJoin.naturalJoin_greatest (V := fun _ : Fin 2 => Bool) A B r s).1
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.1 hw
    · intro f hf
      have : restrictTuple inter_subset_left f ∈ project inter_subset_right s := by
        rw [← h]
        exact ⟨f, hf, rfl⟩
      obtain ⟨g, hg, hgf⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hgf.symm
      refine ⟨w, ⟨?_, ?_⟩, hwf⟩
      · change restrictTuple subset_union_left w ∈ r
        rwa [hwf]
      · change restrictTuple subset_union_right w ∈ s
        rwa [hwg]
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact maps.2 hw
    · intro g hg
      have : restrictTuple inter_subset_right g ∈ project inter_subset_left r := by
        rw [h]
        exact ⟨g, hg, rfl⟩
      obtain ⟨f, hf, hfg⟩ := this
      obtain ⟨w, hwf, hwg⟩ := glue f g hfg
      refine ⟨w, ⟨?_, ?_⟩, hwg⟩
      · change restrictTuple subset_union_left w ∈ r
        rwa [hwf]
      · change restrictTuple subset_union_right w ∈ s
        rwa [hwg]

private def trace {V : Type u} (c : Fin 2 → V) (A : Set V) : Set (Fin 2) :=
  {i | c i ∈ A}

private theorem trace_mono {V : Type u} (c : Fin 2 → V) {A B : Set V} (h : A ⊆ B) :
    trace c A ⊆ trace c B := fun _ hx => h hx

private def relationSystem {V : Type u} (c : Fin 2 → V) : RestrictionSystem.{u, v} V where
  Data A := ULift.{v} (Set (Tuple (trace c A)))
  restrict h r := ⟨project (trace_mono c h) r.down⟩
  restrict_id A r := by
    apply ULift.ext
    have hid : restrictTuple (trace_mono c (Subset.refl A)) =
        (id : Tuple (trace c A) → Tuple (trace c A)) := by
      funext f x
      simp only [restrictTuple, Set.domRestrict₂_def, id_eq]
    change project (trace_mono c (Subset.refl A)) r.down = r.down
    simpa only [project, hid] using Set.image_id r.down
  restrict_comp hAB hBC r := by
    apply ULift.ext
    change restrictTuple _ '' (restrictTuple _ '' r.down) =
      restrictTuple _ '' r.down
    rw [Set.image_image]
    rfl
  merge A B r s := ⟨NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool)
    (trace c A) (trace c B) r.down s.down⟩
  merge_law A B r s h := by
    obtain ⟨hl, hr⟩ := join_marginals (trace c A) (trace c B) r.down s.down
      (congrArg ULift.down h)
    exact ⟨ULift.ext hl, ULift.ext hr⟩

private theorem project_full {A B : Set (Fin 2)} (h : A ⊆ B) :
    project h Set.univ = Set.univ := by
  exact Set.image_univ_of_surjective
    ((Set.inclusion_injective h).surjective_comp_right (γ := Bool))

private def diagonal (A : Set (Fin 2)) : Set (Tuple A) :=
  Set.range (fun b : Bool => fun _ : A => b)

private theorem project_diagonal {A B : Set (Fin 2)} (h : A ⊆ B) :
    project h (diagonal B) = diagonal A := by
  rw [project, diagonal, ← Set.range_comp]
  rfl

private theorem diagonal_full {A : Set (Fin 2)} (h : A.Subsingleton) :
    diagonal A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro f
  by_cases he : A.Nonempty
  · obtain ⟨i, hi⟩ := he
    refine ⟨f ⟨i, hi⟩, ?_⟩
    funext x
    exact congrArg f (Subtype.ext (h hi x.property))
  · refine ⟨false, ?_⟩
    funext x
    exact (he ⟨x.val, x.property⟩).elim

private theorem evaluate_full {V : Type u} (c : Fin 2 → V) {n : ℕ}
    (X : ℕ → Set V) (r : ∀ i, i < n → (relationSystem.{u, v} c).Data (X i))
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hr : ∀ (i : ℕ) (hi : i < n), i < j → (r i hi).down = Set.univ) :
    (evaluate (relationSystem c) X r j hj hjn).down = Set.univ := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => exact hr 0 (by omega) (by omega)
    | succ j =>
      change NaturalJoin.naturalJoin (V := fun _ : Fin 2 => Bool) _ _ _ _ = Set.univ
      rw [ih (by omega) (by omega) (fun i hi hij => hr i hi (by omega)),
        hr (j + 1) (by omega) (by omega)]
      ext f
      simp [NaturalJoin.naturalJoin]

private def rotate (k i : ℕ) : ℕ :=
  if i + 2 < k then i + 2 else if i + 1 < k then 0 else 1

private theorem rotate_lt {k i : ℕ} (hk : 3 ≤ k) (hi : i < k) : rotate k i < k := by
  unfold rotate
  split_ifs <;> omega

private theorem rotate_ne_one {k i : ℕ} (hi : i + 1 < k) : rotate k i ≠ 1 := by
  unfold rotate
  split_ifs <;> omega

private theorem cycle_obstructs {V : Type u} (H : Set (Set V))
    (hcycle : WeakGammaCycle H) : ¬ UniversalSequentialPreservation.{u, v} H := by
  classical
  obtain ⟨k, hk, Y, a, hY, _hYi, _hai, hinc, hex0, hex1⟩ := hcycle
  let c : Fin 2 → V := fun i => if i = 0 then a 0 else a 1
  let X : ℕ → Set V := fun i => Y (rotate k i)
  let R := relationSystem.{u, v} c
  let r : ∀ i, i < k → R.Data (X i) :=
    fun i _ => ⟨if i + 1 < k then Set.univ else diagonal (trace c (X i))⟩
  have rotfirst : rotate k 0 = 2 := by simp [rotate, show 2 < k by omega]
  have rotpen : rotate k (k - 2) = 0 := by
    simp [rotate, show ¬ k - 2 + 2 < k by omega, show k - 2 + 1 < k by omega]
  have rotlast : rotate k (k - 1) = 1 := by
    simp [rotate, show ¬ k - 1 + 2 < k by omega, show ¬ k - 1 + 1 < k by omega]
  have hsmall (i : ℕ) (hi : i + 1 < k) : (trace c (X i)).Subsingleton := by
    have hidx := rotate_lt hk (show i < k by omega)
    have hne := rotate_ne_one hi
    have hex : ¬ (a 0 ∈ X i ∧ a 1 ∈ X i) := by
      intro hh
      by_cases hz : rotate k i = 0
      · exact hex1 0 (by omega) (by omega) (by omega) (by simpa [X, hz] using hh.2)
      · exact hex0 (rotate k i) hidx hz hne hh.1
    intro p hp q hq
    have hp' : p = 0 ∨ p = 1 := by omega
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · rfl
    · exact (hex ⟨by simpa [trace, c] using hp, by simpa [trace, c] using hq⟩).elim
    · exact (hex ⟨by simpa [trace, c] using hq, by simpa [trace, c] using hp⟩).elim
    · rfl
  have hfull (i : ℕ) (hi : i < k) (he : i + 1 < k) : (r i hi).down = Set.univ := by
    simp only [r, ite_eq_left he]
  have hpair : ∀ (i : ℕ) (hi : i < k) (l : ℕ) (hl : l < k), i < l →
      R.restrict inter_subset_left (r i hi) = R.restrict inter_subset_right (r l hl) := by
    intro i hi l hl hil
    apply ULift.ext
    change project _ (r i hi).down = project _ (r l hl).down
    rw [hfull i hi (by omega), project_full]
    by_cases he : l + 1 < k
    · rw [hfull l hl he, project_full]
    · change Set.univ = project _ (if l + 1 < k then _ else _)
      rw [ite_eq_right he, project_diagonal, diagonal_full]
      intro p hp q hq
      exact hsmall i (by omega) (trace_mono c inter_subset_left hp)
        (trace_mono c inter_subset_left hq)
  have hattach : ∀ t, 1 ≤ t → t < k → (X t ∩ prefixUnion X t).Nonempty := by
    intro t ht htk
    have prev : t - 1 < t := by omega
    have htprev : t - 1 + 2 = t + 1 := by omega
    by_cases he : t + 2 < k
    · have hxprev : X (t - 1) = Y (t + 1) := by
        simp [X, rotate, htprev, show t + 1 < k by omega]
      have hxt : X t = Y (t + 2) := by simp [X, rotate, he]
      obtain ⟨hl, hr⟩ := hinc (t + 1) (by omega)
      refine ⟨a (t + 1), ?_, scope_in_prefix X prev ?_⟩
      · simpa [hxt, Nat.mod_eq_of_lt he] using hr
      · simpa [hxprev] using hl
    · by_cases he' : t + 1 < k
      · have htlast : t + 1 = k - 1 := by omega
        have hxprev : X (t - 1) = Y (k - 1) := by
          simp [X, rotate, htprev, htlast, show 0 < k by omega]
        have hxt : X t = Y 0 := by simp [X, rotate, he, he']
        obtain ⟨hl, hr⟩ := hinc (k - 1) (by omega)
        refine ⟨a (k - 1), ?_, scope_in_prefix X prev ?_⟩
        · simpa [hxt, Nat.sub_add_cancel (show 1 ≤ k by omega)] using hr
        · simpa [hxprev] using hl
      · have htlast : t = k - 1 := by omega
        have htpen : t - 1 = k - 2 := by omega
        have hxprev : X (t - 1) = Y 0 := by simp [X, htpen, rotpen]
        have hxt : X t = Y 1 := by simp [X, htlast, rotlast]
        obtain ⟨hl, hr⟩ := hinc 0 (by omega)
        refine ⟨a 0, ?_, scope_in_prefix X prev ?_⟩
        · simpa [hxt, Nat.mod_eq_of_lt (show 1 < k by omega)] using hr
        · simpa [hxprev] using hl
  have ha0 : a 0 ∈ prefixUnion X (k - 1) ∩ X (k - 1) := by
    constructor
    · apply scope_in_prefix X (show k - 2 < k - 1 by omega)
      simpa [X, rotpen] using (hinc 0 (by omega)).1
    · simpa [X, rotlast, Nat.mod_eq_of_lt (show 1 < k by omega)]
        using (hinc 0 (by omega)).2
  have ha1 : a 1 ∈ prefixUnion X (k - 1) ∩ X (k - 1) := by
    constructor
    · apply scope_in_prefix X (show 0 < k - 1 by omega)
      simpa [X, rotfirst, Nat.mod_eq_of_lt (show 2 < k by omega)]
        using (hinc 1 (by omega)).2
    · simpa [X, rotlast] using (hinc 1 (by omega)).1
  intro hU
  have hQ := (hU R k X r (fun i hi => hY _ (rotate_lt hk hi)) hpair hattach).2
    (k - 1) (by omega) (by omega)
  have hev := evaluate_full c X r (k - 1) (by omega) (by omega)
    (fun i hi hij => hfull i hi (by omega))
  have hlast : ¬ k - 1 + 1 < k := by omega
  have heq := congrArg ULift.down hQ
  change project _ (evaluate R X r (k - 1) (by omega) (by omega)).down =
    project _ (r (k - 1) (by omega)).down at heq
  rw [hev, project_full] at heq
  change Set.univ = project _ (if k - 1 + 1 < k then _ else _) at heq
  rw [ite_eq_right hlast, project_diagonal] at heq
  let L := trace c (prefixUnion X (k - 1) ∩ X (k - 1))
  have hzero : (0 : Fin 2) ∈ L := by simpa [L, trace, c] using ha0
  have hone : (1 : Fin 2) ∈ L := by simpa [L, trace, c] using ha1
  let f : Tuple L := fun i => if i.val = 0 then false else true
  have hf : f ∈ diagonal L := heq ▸ Set.mem_univ f
  obtain ⟨b, hb⟩ := hf
  have h0 := congrFun hb ⟨0, hzero⟩
  have h1 := congrFun hb ⟨1, hone⟩
  have : (false : Bool) = true := by simpa [f] using h0.symm.trans h1
  cases this

/-- The original all-attachment universal operational contract is equivalent to
the finite connected single-member cover property, in every data universe. -/
theorem universalSequentialPreservation_iff_finiteConnectedCover {V : Type u}
    (H : Set (Set V)) :
    UniversalSequentialPreservation.{u, v} H ↔ FiniteConnectedCoverProperty H := by
  constructor
  · intro hU
    apply (no_weakGammaCycle_iff_finiteConnectedCover H).mp
    intro hc
    exact cycle_obstructs H hc hU
  · intro hcover R n X r hX hpair hattach
    exact sequential_preservation R H
      ((no_weakGammaCycle_iff_finiteConnectedCover H).mpr hcover) n X r hX hpair
      (fun t ht htn => hattach t ht (by omega))

end D5.S3.Combinatorics.SetFamily.SequentialRestrictionNecessity
