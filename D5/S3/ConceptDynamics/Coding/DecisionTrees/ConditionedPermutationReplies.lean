/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationReplies
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationReplies
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact row slack for replies preserving conditioned permutation answers. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationRecovery
import Mathlib.GroupTheory.Perm.Finite

/-! Omega original.

Normalize the demonstration by a color-preserving swap. A further prescribed
image is then possible exactly when the residual color set can spare a row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies

open ConditionedPermutationRecovery
open Finset

universe u v
variable {I : Type u} {Y : Type v} (R : Problem I Y)

/-- Permutations with the initial observation and the second image fixed. -/
def Fiber (p q : Equiv.Perm I) : Prop :=
  Legal R q ∧ Conditioned R p q ∧ q R.b = p R.b

/-- One prescribed reply retains every answer of the fixed-second-image fiber.
The left answer is constant on this fiber. -/
def Retains (p : Equiv.Perm I) (j r : I) : Prop :=
  ∀ q, Fiber R p q → ∃ q', Fiber R p q' ∧ q' j = r ∧ R.G (q' R.c) = R.G (q R.c)

variable [Fintype I] [DecidableEq I]

/-- Rows not used by the first, second or demonstration addresses of the reference. -/
def available (p : Equiv.Perm I) : Finset I :=
  {p R.a, p R.b, p R.t}ᶜ

/-- The candidate right colors after reserving these three images and enforcing legality. -/
def colors [DecidableEq Y] (p : Equiv.Perm I) : Finset Y :=
  ((available R p).filter fun x => R.F (p R.b) ≠ R.G x).image R.G

private theorem mem_available {p : Equiv.Perm I} {x : I} :
    x ∈ available R p ↔ x ≠ p R.a ∧ x ≠ p R.b ∧ x ≠ p R.t := by
  simp [available]

omit [Fintype I] in
private theorem normalize (p q : Equiv.Perm I) (hq : Fiber R p q) :
    ∃ q', Fiber R p q' ∧ q' R.t = p R.t ∧ ∀ i, R.G (q' i) = R.G (q i) := by
  obtain ⟨hl, ⟨ha, ht⟩, hb⟩ := hq
  by_cases he : q R.t = p R.t
  · exact ⟨q, ⟨hl, ⟨ha, ht⟩, hb⟩, he, fun _ => rfl⟩
  have hta : R.t ≠ R.a := fun e => he (by simpa [e] using ha)
  have htb : R.t ≠ R.b := fun e => he (by simpa [e] using hb)
  let s := Equiv.swap (q R.t) (p R.t)
  let q' := q.trans s
  have keepsColor (x : I) : R.G (s x) = R.G x := by
    simp [s, Equiv.swap_apply_def]
    split <;> rename_i h
    · exact (congrArg R.G h).symm ▸ ht.symm
    · split <;> rename_i h'
      · exact (congrArg R.G h').symm ▸ ht
      · rfl
  have qa : q' R.a = p R.a := by
    change s (q R.a) = p R.a
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => hta (q.injective (e.symm.trans ha.symm))) (fun e => hta (p.injective e.symm))
  have qb : q' R.b = p R.b := by
    change s (q R.b) = p R.b
    rw [hb]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => htb (q.injective (e.symm.trans hb.symm))) (fun e => htb (p.injective e.symm))
  have qt : q' R.t = p R.t := Equiv.swap_apply_left _ _
  have qc : R.G (q' R.c) = R.G (q R.c) := keepsColor _
  exact ⟨q', ⟨⟨by simpa [qa, qt, ← ht, ← ha] using hl.1,
    by simpa [qb, qc, ← hb] using hl.2⟩, ⟨qa, congrArg R.G qt⟩, qb⟩, qt, fun i => keepsColor (q i)⟩

private theorem on_available {p : Equiv.Perm I} {i : I}
    (ha : i ≠ R.a) (hb : i ≠ R.b) (ht : i ≠ R.t) : p i ∈ available R p :=
  mem_available R |>.mpr ⟨fun h => ha (p.injective h),
    fun h => hb (p.injective h), fun h => ht (p.injective h)⟩

private theorem patch (p : Equiv.Perm I) (hp : Legal R p)
    {j x r : I} (ja : j ≠ R.a) (jb : j ≠ R.b) (jc : j ≠ R.c) (jt : j ≠ R.t)
    (hx : x ∈ available R p) (hr : r ∈ available R p) (hxr : x ≠ r)
    (legal : R.F (p R.b) ≠ R.G x) :
    ∃ q, Fiber R p q ∧ q j = r ∧ q R.c = x := by
  let S := available R p
  let src : Bool → S := fun b => if b then
    ⟨p j, on_available R ja jb jt⟩ else
    ⟨p R.c, on_available R R.ac.symm R.bc.symm R.tc.symm⟩
  let dst : Bool → S := fun b => if b then ⟨r, hr⟩ else ⟨x, hx⟩
  have hf : Function.Injective src := by
    intro a b he
    cases a <;> cases b <;> simp [src] at he ⊢
    all_goals exact (jc (by first | exact he | exact he.symm)).elim
  have hg : Function.Injective dst := by
    intro a b he
    cases a <;> cases b <;> simp [dst] at he ⊢
    all_goals exact (hxr (by first | exact he | exact he.symm)).elim
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair src dst hf hg
  let q := p.trans e.ofSubtype
  have keep {i : I} (h : p i ∉ S) : q i = p i :=
    Equiv.Perm.ofSubtype_apply_of_not_mem e h
  have qa := keep (i := R.a) (by simp [S, available])
  have qb := keep (i := R.b) (by simp [S, available])
  have qt := keep (i := R.t) (by simp [S, available])
  have qj : q j = r := by
    change e.ofSubtype (p j) = r
    rw [Equiv.Perm.ofSubtype_apply_of_mem e (on_available R ja jb jt)]
    exact congrArg Subtype.val (he true)
  have qc : q R.c = x := by
    change e.ofSubtype (p R.c) = x
    rw [Equiv.Perm.ofSubtype_apply_of_mem e (on_available R R.ac.symm R.bc.symm R.tc.symm)]
    exact congrArg Subtype.val (he false)
  exact ⟨q, ⟨⟨by simpa [qa, qt] using hp.1, by rwa [qb, qc]⟩, ⟨qa, congrArg R.G qt⟩, qb⟩, qj, qc⟩

variable [DecidableEq Y]

private theorem seen_iff_available (p : Equiv.Perm I) {d : Y} {j : I}
    (hp : Legal R p) (ja : j ≠ R.a) (jb : j ≠ R.b) (jc : j ≠ R.c) (jt : j ≠ R.t) :
    (∃ q, Fiber R p q ∧ R.G (q R.c) = d) ↔ d ∈ colors R p := by
  constructor
  · rintro ⟨q, hq, hd⟩
    obtain ⟨q', hq', qt, hc⟩ := normalize R p q hq
    have hA := on_available R (p := q') R.ac.symm R.bc.symm R.tc.symm
    rw [mem_available, hq'.2.1.1, hq'.2.2, qt] at hA
    exact mem_image.mpr ⟨q' R.c, mem_filter.mpr ⟨(mem_available R).mpr hA, by simpa [hq'.2.2] using hq'.1.2⟩, (hc R.c).trans hd⟩
  · intro hd
    obtain ⟨x, hx, he⟩ := mem_image.mp hd
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    by_cases hxj : x = p j
    · obtain ⟨q, hq, _, hc⟩ := patch R p hp ja jb jc jt hx
        (on_available R R.ac.symm R.bc.symm R.tc.symm)
        (fun h => jc (p.injective (hxj.symm.trans h))) hg
      exact ⟨q, hq, (congrArg R.G hc).trans he⟩
    · obtain ⟨q, hq, _, hc⟩ := patch R p hp ja jb jc jt hx
        (on_available R ja jb jt) hxj hg
      exact ⟨q, hq, (congrArg R.G hc).trans he⟩

private theorem removable (p : Equiv.Perm I)
    (h : (colors R p).card < (available R p).card) :
    ∃ r ∈ available R p, ∀ d ∈ colors R p,
      ∃ x ∈ available R p, x ≠ r ∧ R.F (p R.b) ≠ R.G x ∧ R.G x = d := by
  let A := (available R p).filter fun x => R.F (p R.b) ≠ R.G x
  by_cases hA : A.card < (available R p).card
  · obtain ⟨r, hr, hn⟩ := exists_mem_notMem_of_card_lt_card hA
    refine ⟨r, hr, fun d hd => ?_⟩
    obtain ⟨x, hx, he⟩ := mem_image.mp hd
    exact ⟨x, (mem_filter.mp hx).1, fun e => hn (e ▸ hx), (mem_filter.mp hx).2, he⟩
  · have eq : A = available R p := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    change (A.image R.G).card < (available R p).card at h
    have hs : (A.image R.G).card < A.card := by simpa [eq] using h
    obtain ⟨r, hr, x, hx, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hs
    refine ⟨r, (mem_filter.mp hr).1, fun d hd => ?_⟩
    obtain ⟨z, hz, hzd⟩ := mem_image.mp hd
    by_cases hz' : z = r
    · exact ⟨x, (mem_filter.mp hx).1, hne.symm, (mem_filter.mp hx).2, he.symm.trans (hz' ▸ hzd)⟩
    · exact ⟨z, (mem_filter.mp hz).1, hz', (mem_filter.mp hz).2, hzd⟩

/-- At the first or demonstration address one reply retains all answers. For any
other address outside the two answer addresses, this holds exactly when the
number of realizable right colors is strictly less than the available rows. -/
theorem full_reply_iff (p : Equiv.Perm I) (hp : Legal R p)
    (j : I) (jb : j ≠ R.b) (jc : j ≠ R.c) :
    (∃ r, Retains R p j r) ↔
      j = R.a ∨ j = R.t ∨ (colors R p).card < (available R p).card := by
  by_cases ja : j = R.a
  · subst j
    simpa only [true_or, iff_true] using
      (show ∃ r, Retains R p R.a r from ⟨p R.a, fun q hq => ⟨q, hq, hq.2.1.1, rfl⟩⟩)
  by_cases jt : j = R.t
  · subst j
    simpa only [true_or, or_true, iff_true] using
      (show ∃ r, Retains R p R.t r from ⟨p R.t, fun q hq => by
        obtain ⟨q', hq', ht, hc⟩ := normalize R p q hq
        exact ⟨q', hq', ht, hc R.c⟩⟩)
  simp only [ja, jt, false_or]
  have seen (d : Y) := seen_iff_available R p (d := d) hp ja jb jc jt
  constructor
  · rintro ⟨r, hr⟩
    by_contra! h
    let A := (available R p).filter fun x => R.F (p R.b) ≠ R.G x
    have himage : (colors R p).card ≤ A.card := card_image_le
    have hfilter : A.card ≤ (available R p).card := card_filter_le _ _
    have eq : A = available R p :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have inj : Set.InjOn R.G (available R p) := by
      rw [← eq]
      exact injOn_of_card_image_eq (show (colors R p).card = A.card by omega)
    have attainable (x : I) (hx : x ∈ available R p) :
        ∃ q, Fiber R p q ∧ R.G (q R.c) = R.G x :=
      (seen _).mpr (mem_image.mpr ⟨x, (by simpa [eq] using hx : x ∈ A), rfl⟩)
    have pr : Fiber R p p := ⟨hp, ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨q₀, hq₀, hq₀j, _⟩ := hr p pr
    obtain ⟨n₀, hn₀, nt₀, nc₀⟩ := normalize R p q₀ hq₀
    have hnJ := on_available R (p := n₀) ja jb jt
    rw [mem_available, hn₀.2.1.1, hn₀.2.2, nt₀] at hnJ
    obtain ⟨q, hq, he⟩ := attainable _ ((mem_available R).mpr hnJ)
    obtain ⟨q', hq', qj, qc⟩ := hr q hq
    obtain ⟨n, hn, nt, nc⟩ := normalize R p q' hq'
    have hJ := on_available R (p := n) ja jb jt
    have hC := on_available R (p := n) R.ac.symm R.bc.symm R.tc.symm
    rw [mem_available, hn.2.1.1, hn.2.2, nt] at hJ hC
    have hcolor : R.G (n R.c) = R.G (n j) := calc
      _ = R.G (q' R.c) := nc R.c
      _ = R.G (n₀ j) := qc.trans he
      _ = R.G r := (nc₀ j).trans (congrArg R.G hq₀j)
      _ = R.G (n j) := ((nc j).trans (congrArg R.G qj)).symm
    exact jc (n.injective (inj ((mem_available R).mpr hC) ((mem_available R).mpr hJ) hcolor)).symm
  · intro h
    obtain ⟨r, hr, hkeep⟩ := removable R p h
    refine ⟨r, fun q hq => ?_⟩
    obtain ⟨x, hx, hxr, hg, he⟩ := hkeep _ ((seen _).mp ⟨q, hq, rfl⟩)
    obtain ⟨q', hq', hj, hc⟩ := patch R p hp ja jb jc jt hx hr hxr hg
    exact ⟨q', hq', hj, (congrArg R.G hc).trans he⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.ConditionedPermutationReplies
