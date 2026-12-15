/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/PartitionRecurrence
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalization, the root partition recurrence and the Hasse branches. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.Series
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.ChildFactorization
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.Grading

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V : Type*} [Fintype V] [PartialOrder V]

def shift : ℕ ↪ ℕ := shiftEmbedding.toEmbedding

private theorem shift_range : Set.range shift = {k : ℕ | 0 < k} := by
  ext k
  constructor
  · rintro ⟨j,rfl⟩
    exact Nat.succ_pos j
  · intro hk
    change 0 < k at hk
    exact ⟨k-1, by change (k-1).succ = k; omega⟩

def positivePred (label : V ≃ Fin (Fintype.card V)) (f : V → ℕ) : Prop :=
  Valid label f ∧ ∀ v, 1 ≤ f v

private theorem positive_series_rename (label : V ≃ Fin (Fintype.card V)) :
    series (positivePred label) = MvPowerSeries.rename shift (partitionSeries label) := by
  classical
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d ∈ Set.range (Finsupp.embDomain shift)
  · obtain ⟨a,rfl⟩ := hd
    rw [MvPowerSeries.coeff_embDomain_rename]
    have eqv : Weighted (positivePred label) (a.embDomain shift) ≃
        Assignments label (a.embDomain shiftEmbedding.toEmbedding) := by
      apply Equiv.subtypeEquivRight
      intro g
      constructor
      · intro h
        exact ⟨h.1.1,h.2⟩
      · intro h
        refine ⟨⟨h.1,?_⟩,h.2⟩
        intro v
        have hs := mem_weight_support g v
        rw [h.2,Finsupp.support_embDomain] at hs
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hs
        rw [← hj]
        exact Nat.succ_pos j
    have eqv' := Equiv.ofBijective (mapAssignment label a shiftEmbedding)
      ⟨mapAssignment_injective label a shiftEmbedding,mapAssignment_surjective label a shiftEmbedding⟩
    change (Nat.card (Weighted (positivePred label) (a.embDomain shift)) : ℚ) =
      (Nat.card (Assignments label a) : ℚ)
    exact_mod_cast Nat.card_congr (eqv.trans eqv'.symm)
  · rw [MvPowerSeries.coeff_rename_eq_zero]
    · have he : IsEmpty (Weighted (positivePred label) d) := by
        constructor
        intro f
        apply hd
        apply (mem_range_embDomain_iff shift d).mpr
        intro k hk
        rw [shift_range]
        change 0 < k
        have hh : weight f.1 k ≠ 0 := by
          rw [f.2.2]
          exact Finsupp.mem_support_iff.mp hk
        rw [weight_apply] at hh
        obtain ⟨⟨⟨v,hv⟩⟩,_⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hh)
        rw [← hv]
        exact f.2.1.2 v
      change (Nat.card (Weighted (positivePred label) d) : ℚ) = 0
      simp
    · rwa [show Finsupp.mapDomain shift = (Finsupp.embDomain shift : (ℕ →₀ ℕ) → ℕ →₀ ℕ)
        from funext (fun a => (Finsupp.embDomain_eq_mapDomain shift a).symm)]

private theorem shift_slice (f : MvPowerSeries ℕ ℚ) (k : ℕ) :
    headSlice (MvPowerSeries.rename shift f) k = if k = 0 then f else 0 := by
  apply MvPowerSeries.ext
  intro d
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left rfl]
    change MvPowerSeries.coeff (degreeHead 0 d) (MvPowerSeries.rename shift f) = _
    rw [degreeHead,Finsupp.single_zero,zero_add]
    exact MvPowerSeries.coeff_embDomain_rename shift f d
  · rw [ite_eq_right hk,map_zero]
    change MvPowerSeries.coeff (degreeHead k d) (MvPowerSeries.rename shift f) = 0
    apply MvPowerSeries.coeff_rename_eq_zero
    rw [show Finsupp.mapDomain shift = (Finsupp.embDomain shift : (ℕ →₀ ℕ) → ℕ →₀ ℕ)
      from funext (fun a => (Finsupp.embDomain_eq_mapDomain shift a).symm)]
    rintro ⟨a,ha⟩
    have hz : a.embDomain shift 0 = 0 :=
      Finsupp.embDomain_of_notMem_range shift _ 0 (by rw [shift_range]; simp)
    have he : degreeHead k d 0 = k := by
      have htail : d.embDomain shift 0 = 0 :=
        Finsupp.embDomain_of_notMem_range shift _ 0 (by rw [shift_range]; simp)
      change Finsupp.single 0 k 0 + d.embDomain shift 0 = _
      simp [htail]
    rw [ha,he] at hz
    exact hk hz

private theorem ambientSplit_shift (f : MvPowerSeries ℕ ℚ) :
    ambientSplit (MvPowerSeries.rename shift f) = PowerSeries.C f := by
  apply PowerSeries.ext
  intro k
  rw [ambientSplit_coeff,shift_slice,PowerSeries.coeff_C]

private theorem ambientSplit_X_zero :
    ambientSplit (MvPowerSeries.X (R := ℚ) 0) = PowerSeries.X := by
  change optionEquivLeft ℕ ℚ (killCompl optionNat.toEmbedding
    (MvPowerSeries.X (optionNat.toEmbedding none))) = _
  rw [killCompl_X,optionEquivLeft_X_none]

private theorem ambient_prepend (f : QSym) :
    PowerSeries.map qsRing.val.toRingHom (prepend f : PowerSeries QSym) = ambientSplit f.1 := by
  change PowerSeries.map qsRing.val.toRingHom (prependFun f : PowerSeries QSym) = _
  rw [prepend_to_power,headPower_to_ambient]

private theorem ambientSplit_rooted {U : Type*} [Fintype U] (t : QSym)
    (P : (U → ℕ) → Prop) (strict : U → ℕ)
    (ht : t.1 = series (rootedPred P strict)) :
    ambientSplit t.1 = PowerSeries.C t.1 +
      PowerSeries.X * ambientSplit (series (thresholdPred P strict)) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    rw [map_add,PowerSeries.coeff_C,ite_eq_left rfl]
    have hz : PowerSeries.coeff 0
        (PowerSeries.X * ambientSplit (series (thresholdPred P strict))) = 0 := by
      simp
    rw [hz,add_zero]
    have h := congrArg (PowerSeries.coeff 0) (ambient_prepend t)
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,prepend_constant] at h
    exact h.symm
  · rw [map_add,PowerSeries.coeff_C,ite_eq_right hn,zero_add]
    rw [← ambientSplit_X_zero, ← map_mul]
    rw [ambientSplit_coeff,ambientSplit_coeff]
    apply MvPowerSeries.ext
    intro d
    change MvPowerSeries.coeff (degreeHead n d) t.1 =
      MvPowerSeries.coeff (degreeHead n d)
        (MvPowerSeries.X 0 * series (thresholdPred P strict))
    rw [ht]
    apply coeff_rooted_positive
    rw [degreeHead]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same]
    exact (Nat.pos_of_ne_zero hn).trans_le (Nat.le_add_right _ _)

def thresholdOfMark (strict : Bool) : ℕ := if strict then 1 else 0

private theorem child_ambient (label : V ≃ Fin (Fintype.card V)) (strict : Bool) :
    ambientSplit (series (thresholdPred (Valid label) (fun _ => thresholdOfMark strict))) =
      PowerSeries.map qsRing.val.toRingHom (childPoly strict (enumerator label) : PowerSeries QSym) := by
  cases strict with
  | false =>
    have h : thresholdPred (Valid label) (fun _ => thresholdOfMark false) = Valid label := by
      funext f
      apply propext
      simp [thresholdPred,thresholdOfMark]
    rw [h]
    have ht : series (Valid label) = (enumerator label).1 := rfl
    rw [ht]
    simpa [childPoly] using (ambient_prepend (enumerator label)).symm
  | true =>
    change ambientSplit (series (positivePred label)) =
      PowerSeries.map qsRing.val.toRingHom (childPoly true (enumerator label) : PowerSeries QSym)
    rw [positive_series_rename,ambientSplit_shift]
    simp [childPoly,Polynomial.coe_C]
    rfl

theorem root_factorization {W : Type*} [Fintype W] [PartialOrder W]
    (a : V ≃ Fin (Fintype.card V)) (b : W ≃ Fin (Fintype.card W))
    (sa sb : Bool) (t : QSym)
    (ht : t.1 = series (rootedPred (sumPred (Valid a) (Valid b))
      (Sum.elim (fun _ => thresholdOfMark sa) (fun _ => thresholdOfMark sb)))) :
    prepend t = Polynomial.C t + Polynomial.X *
      (childPoly sa (enumerator a) * childPoly sb (enumerator b)) := by
  apply Polynomial.coe_injective
  apply PowerSeries.map_injective qsRing.val.toRingHom Subtype.val_injective
  rw [ambient_prepend, ambientSplit_rooted _ _ _ ht]
  have h :
      thresholdPred (sumPred (Valid a) (Valid b))
        (Sum.elim (fun _ => thresholdOfMark sa) (fun _ => thresholdOfMark sb)) =
      sumPred (thresholdPred (Valid a) (fun _ => thresholdOfMark sa))
        (thresholdPred (Valid b) (fun _ => thresholdOfMark sb)) := by
    funext f
    apply propext
    simp only [thresholdPred,sumPred,Sum.forall,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
    tauto
  rw [h,series_sum,map_mul,child_ambient,child_ambient]
  simp [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V : Type*} [Fintype V] [PartialOrder V]

private theorem valid_assignment_exists (label : V ≃ Fin (Fintype.card V)) :
    ∃ f : V → ℕ, Valid label f := by
  classical
  let lower (v : V) := Finset.univ.filter (fun u => u < v)
  refine ⟨fun v => (lower v).card,?_⟩
  intro a b hab
  have hsub : lower a ⊆ lower b := by
    intro u hu
    have h : u < a := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,h.trans hab.1⟩
  have hstrict : lower a ⊂ lower b := by
    apply (Finset.ssubset_iff_of_subset hsub).mpr
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,hab.1⟩,
      fun ha => (lt_irrefl a) (Finset.mem_filter.mp ha).2⟩
  exact ⟨(Finset.card_lt_card hstrict).le,fun _ => Finset.card_lt_card hstrict⟩

private theorem least_assignment (label : V ≃ Fin (Fintype.card V)) :
    ∃ f : V → ℕ, Valid label f ∧ ∀ g : V → ℕ, Valid label g → ∀ v, f v ≤ g v := by
  classical
  have hex (v : V) : ∃ k : ℕ, ∃ g : V → ℕ, Valid label g ∧ g v = k := by
    obtain ⟨g,hg⟩ := valid_assignment_exists label
    exact ⟨g v,g,hg,rfl⟩
  let f (v : V) := Nat.find (hex v)
  have hleast (g : V → ℕ) (hg : Valid label g) (v : V) : f v ≤ g v :=
    Nat.find_min' (hex v) ⟨g,hg,rfl⟩
  refine ⟨f,?_,hleast⟩
  intro a b hab
  obtain ⟨g,hg,hb⟩ := Nat.find_spec (hex b)
  have hba : g b = f b := hb
  have hga := hleast g hg a
  have he := hg a b hab
  rw [hba] at he
  exact ⟨hga.trans he.1,fun hlt => hga.trans_lt (he.2 hlt)⟩

omit [PartialOrder V] in
private theorem weight_value_sum (f : V → ℕ) : Finsupp.weight id (weight f) = ∑ v, f v := by
  simp [weight, map_sum,Finsupp.weight_single]

theorem coefficient_one (label : V ≃ Fin (Fintype.card V)) :
    ∃ m : ℕ →₀ ℕ, coeff m (enumerator label).1 = 1 := by
  classical
  obtain ⟨f,hf,hmin⟩ := least_assignment label
  refine ⟨weight f, ?_⟩
  change (Nat.card (Assignments label (weight f)) : ℚ) = 1
  have hc : Nat.card (Assignments label (weight f)) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨f,hf,rfl⟩,fun a => ?_⟩
    apply Subtype.ext
    funext v
    have hh := congrArg (Finsupp.weight id) a.2.2
    rw [weight_value_sum,weight_value_sum] at hh
    have hle (u : V) := hmin a.1 a.2.1 u
    apply le_antisymm _ (hle v)
    by_contra ht
    have hlt : f v < a.1 v := lt_of_not_ge ht
    have hsum := Finset.sum_lt_sum (fun u _ => hle u) ⟨v,Finset.mem_univ v,hlt⟩
    omega
  exact_mod_cast hc

private theorem scalar_of_unit {u : QSym} (hu : IsUnit u) :
    u = algebraMap ℚ QSym (MvPowerSeries.coeff 0 u.1) := by
  have hb : sizeBound u = 0 := by
    by_contra h
    exact not_unit_of_positive_bound (by omega : 0 < sizeBound u) hu
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff d u.1 =
    MvPowerSeries.coeff d (MvPowerSeries.C (MvPowerSeries.coeff 0 u.1))
  by_cases hzero : d = 0
  · subst d
    simp
  · rw [MvPowerSeries.coeff_C_of_ne_zero hzero]
    apply bound_spec
    rw [hb]
    exact Nat.pos_of_ne_zero (fun h => hzero ((Finsupp.degree_eq_zero_iff d).mp h))

theorem enumerators_eq_of_associated {W : Type*} [Fintype W] [PartialOrder W]
    (a : V ≃ Fin (Fintype.card V)) (b : W ≃ Fin (Fintype.card W))
    (h : Associated (enumerator a) (enumerator b)) :
    enumerator a = enumerator b := by
  obtain ⟨u,hu⟩ := h
  let c := MvPowerSeries.coeff 0 (u : QSym).1
  have hscalar : (u : QSym) = algebraMap ℚ QSym c := scalar_of_unit u.isUnit
  rw [hscalar] at hu
  have hcoef (d : ℕ →₀ ℕ) :
      MvPowerSeries.coeff d (enumerator a).1 * c =
        MvPowerSeries.coeff d (enumerator b).1 := by
    have hh := congrArg (fun q : QSym => MvPowerSeries.coeff d q.1) hu
    change MvPowerSeries.coeff d ((enumerator a).1 * MvPowerSeries.C c) = _ at hh
    rwa [MvPowerSeries.coeff_mul_C] at hh
  obtain ⟨i,hi⟩ := coefficient_one a
  obtain ⟨j,hj⟩ := coefficient_one b
  have hx := hcoef i
  have hy := hcoef j
  rw [hi,one_mul] at hx
  rw [hj,hx] at hy
  change (Nat.card (Assignments a j) : ℚ) * (Nat.card (Assignments b i) : ℚ) = 1 at hy
  have hz : Nat.card (Assignments a j) * Nat.card (Assignments b i) = 1 := by exact_mod_cast hy
  have hb : Nat.card (Assignments b i) = 1 :=
    Nat.eq_one_of_dvd_one ⟨Nat.card (Assignments a j), by rw [mul_comm,hz]⟩
  have hc : c = 1 := by
    apply hx.trans
    change (Nat.card (Assignments b i) : ℚ) = 1
    exact_mod_cast hb
  rw [hc,map_one,mul_one] at hu
  exact hu

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Set SimpleGraph

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V : Type*} [PartialOrder V] [Fintype V]

theorem unique_minimum_is_least {r : V}
    (_hr : ∀ v, ¬ v < r)
    (hu : ∀ x : V, (∀ v, ¬ v < x) → x = r) :
    ∀ x, r ≤ x := by
  classical
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx : ∀ v : V, ¬ v < x
    · rw [hu x hx]
    · push Not at hx
      obtain ⟨v,hv⟩ := hx
      exact (ih v hv).trans hv.le

private theorem downward_path {a b : V} (hab : a ≤ b) :
    ∃ p : (SimpleGraph.hasse V).Walk b a, p.IsPath ∧
      ∀ v ∈ p.support, a ≤ v ∧ v ≤ b := by
  classical
  let : LocallyFiniteOrder V := Fintype.toLocallyFiniteOrder
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    rcases hab.eq_or_lt with rfl | hab'
    · refine ⟨.nil, .nil, ?_⟩
      intro v hv
      simp only [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨c,hac,hcb⟩ := exists_le_covBy_of_lt hab'
      obtain ⟨p,hp,hs⟩ := ih c hcb.lt hac
      have hh : (SimpleGraph.hasse V).Adj b c := Or.inr hcb
      have hnot : b ∉ p.support := fun hm => hcb.lt.not_ge (hs b hm).2
      refine ⟨.cons hh p, hp.cons hnot, ?_⟩
      intro v hv
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨hab'.le,le_rfl⟩
      · exact ⟨(hs v hv).1,(hs v hv).2.trans hcb.lt.le⟩

private theorem upward_path {a b : V} (hab : a ≤ b) :
    ∃ p : (SimpleGraph.hasse V).Walk a b, p.IsPath ∧
      ∀ v ∈ p.support, a ≤ v ∧ v ≤ b := by
  obtain ⟨p,hp,hs⟩ := downward_path hab
  refine ⟨p.reverse,hp.reverse,?_⟩
  intro v hv
  rw [Walk.support_reverse,List.mem_reverse] at hv
  exact hs v hv

private theorem cover_children_separated {r u v x : V} (hG : (SimpleGraph.hasse V).IsAcyclic)
    (hu : r ⋖ u) (hv : r ⋖ v) (hux : u ≤ x) (hvx : v ≤ x) : u = v := by
  obtain ⟨p,hp,hsp⟩ := upward_path hux
  obtain ⟨q,hq,hsq⟩ := upward_path hvx
  have hpn : r ∉ p.support := fun hr => hu.lt.not_ge (hsp r hr).1
  have hqn : r ∉ q.support := fun hr => hv.lt.not_ge (hsq r hr).1
  have hup : (SimpleGraph.hasse V).Adj r u := Or.inl hu
  have hvq : (SimpleGraph.hasse V).Adj r v := Or.inl hv
  have he := (hG.subsingleton_path r x).elim ⟨.cons hup p,hp.cons hpn⟩ ⟨.cons hvq q,hq.cons hqn⟩
  have hsecond := congrArg (fun p : (SimpleGraph.hasse V).Path r x => p.1.snd) he
  simpa only [Walk.snd_cons] using hsecond

private theorem cover_root_or_branch {r : V} (hr : ∀ v, r ≤ v) (x : V) :
    r = x ∨ ∃ c, r ⋖ c ∧ c ≤ x := by
  classical
  let : LocallyFiniteOrder V := Fintype.toLocallyFiniteOrder
  exact (hr x).eq_or_lt.imp_right exists_covBy_le_of_lt

omit [Fintype V] in
private theorem covBy_iff_target {a b : V} :
    a ⋖ b ↔ a < b ∧ ¬ ∃ c : V, a < c ∧ c < b := by
  constructor
  · intro h
    exact ⟨h.lt,fun ⟨c,hac,hcb⟩ => h.2 hac hcb⟩
  · intro ⟨hab,h⟩
    refine ⟨hab,?_⟩
    intro c hac hcb
    exact h ⟨c,hac,hcb⟩

omit [Fintype V] in
theorem covBy_upper_iff {c : V} {x y : Ici c} :
    x ⋖ y ↔ (x : V) ⋖ (y : V) := by
  constructor
  · intro h
    refine ⟨h.lt,?_⟩
    intro z hxz hzy
    let j : Ici c := ⟨z,x.2.trans hxz.le⟩
    exact h.2 (show x < j from hxz) (show j < y from hzy)
  · intro h
    exact ⟨h.lt,fun _ hxz hzy => h.2 hxz hzy⟩

theorem coverGraph_upper_isTree {c : V} (hG : (SimpleGraph.hasse V).IsAcyclic) :
    (SimpleGraph.hasse (Ici c)).IsTree := by
  classical
  let : Fintype (Ici c) := Fintype.ofFinite _
  refine ⟨?_,?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let root : Ici c := ⟨c,le_rfl⟩
    refine ⟨root,fun x => ?_⟩
    obtain ⟨p,_,_⟩ := upward_path (show root ≤ x from x.2)
    exact p.reachable
  · have he : SimpleGraph.hasse (Ici c) = (SimpleGraph.hasse V).induce (Ici c) := by
      ext x y
      change (x ⋖ y ∨ y ⋖ x) ↔ (x.val ⋖ y.val ∨ y.val ⋖ x.val)
      exact or_congr covBy_upper_iff covBy_upper_iff
    rw [he]
    exact hG.induce _

omit [Fintype V] in
def upper_cover_equiv {c : V} (x : Ici c) :
    {y : Ici c // x ⋖ y} ≃ {y : V // (x : V) ⋖ y} where
  toFun y := ⟨y.1.1,covBy_upper_iff.mp y.2⟩
  invFun y := ⟨⟨y.1,x.2.trans y.2.le⟩,covBy_upper_iff.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
theorem two_children_cover_all {r : V} (h : Nat.card {v : V // r ⋖ v} = 2) :
    ∃ u v : V, r ⋖ u ∧ r ⋖ v ∧ u ≠ v ∧ ∀ c, r ⋖ c → c = u ∨ c = v := by
  obtain ⟨u,v,hn,he⟩ := Nat.card_eq_two_iff.mp h
  refine ⟨u.1,v.1,u.2,v.2,fun h => hn (Subtype.ext h),?_⟩
  intro c hc
  have hh : (⟨c,hc⟩ : {v : V // r ⋖ v}) ∈ ({u,v} : Set {v : V // r ⋖ v}) := by
    rw [he]
    exact Set.mem_univ _
  rcases Set.mem_insert_iff.mp hh with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val (Set.mem_singleton_iff.mp h))

theorem isSingleton_if_no_children {r : V} (hr : ∀ x, r ≤ x)
    (h : Nat.card {v : V // r ⋖ v} = 0) : ∀ x, x = r := by
  intro x
  rcases cover_root_or_branch hr x with h | ⟨c,hc,_⟩
  · exact h.symm
  · have hp : 0 < Nat.card {v : V // r ⋖ v} := Nat.card_pos_iff.mpr
      ⟨⟨⟨c,hc⟩⟩,inferInstance⟩
    omega

theorem root_branches_cover {r u v : V} (hr : ∀ x, r ≤ x)
    (h : ∀ c, r ⋖ c → c = u ∨ c = v) : ∀ x, x = r ∨ u ≤ x ∨ v ≤ x := by
  intro x
  rcases cover_root_or_branch hr x with h | ⟨c,hc,hcx⟩
  · exact Or.inl h.symm
  · rcases h c hc with rfl | rfl
    · exact Or.inr (Or.inl hcx)
    · exact Or.inr (Or.inr hcx)

theorem exists_ordered_renumbering {A L : Type*} [Fintype A] [LinearOrder L]
    (f : A → L) (hf : Function.Injective f) :
    ∃ label : A ≃ Fin (Fintype.card A), ∀ x y, label x < label y ↔ f x < f y := by
  classical
  let s := Finset.univ.image f
  let g (a : A) : s := ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact hf (congrArg Subtype.val h)
    · intro b
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp b.2
      exact ⟨a,Subtype.ext ha⟩
  let e := Equiv.ofBijective g hg
  have hc : s.card = Fintype.card A := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).symm
  let iso := (s.orderIsoOfFin hc).symm
  refine ⟨e.trans iso.toEquiv,fun x y => ?_⟩
  change iso (e x) < iso (e y) ↔ f x < f y
  rw [iso.lt_iff_lt]
  rfl

theorem valid_covBy (label : V ≃ Fin (Fintype.card V)) (f : V → ℕ) :
    Valid label f ↔ ∀ a b : V, a ⋖ b →
      f a ≤ f b ∧ (label b < label a → f a < f b) := by
  unfold Valid
  simp only [covBy_iff_target]

theorem valid_monotone {label : V ≃ Fin (Fintype.card V)} {f : V → ℕ} (hf : Valid label f) :
    Monotone f := by
  classical
  let : LocallyFiniteOrder V := Fintype.toLocallyFiniteOrder
  exact (monotone_iff_forall_covBy f).mpr
    (fun a b hab => ((valid_covBy label f).mp hf a b hab).1)

def rootBranchMap (r u v : V) : Option (Ici u ⊕ Ici v) → V
  | none => r
  | Option.some (Sum.inl x) => x.1
  | Option.some (Sum.inr x) => x.1

theorem branch_incomparable {r u v : V} (hG : (SimpleGraph.hasse V).IsAcyclic)
    (hu : r ⋖ u) (hv : r ⋖ v) (hne : u ≠ v)
    (a : Ici u) (b : Ici v) : ¬((a : V) ≤ b) ∧ ¬((b : V) ≤ a) := by
  constructor
  · intro h
    exact hne (cover_children_separated hG hu hv (a.2.trans h) b.2)
  · intro h
    exact hne (cover_children_separated hG hu hv a.2 (b.2.trans h))

theorem rootBranchMap_bijective {r u v : V} (hG : (SimpleGraph.hasse V).IsAcyclic)
    (hr : ∀ x, r ≤ x) (hu : r ⋖ u) (hv : r ⋖ v) (hne : u ≠ v)
    (hchildren : ∀ c, r ⋖ c → c = u ∨ c = v) :
    Function.Bijective (rootBranchMap r u v) := by
  constructor
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        cases b with
        | inl b =>
          change r = b.val at h
          exact False.elim (hu.lt.not_ge (by rw [h]; exact b.2))
        | inr b =>
          change r = b.val at h
          exact False.elim (hv.lt.not_ge (by rw [h]; exact b.2))
    | some a =>
      cases b with
      | none =>
        cases a with
        | inl a =>
          change a.val = r at h
          exact False.elim (hu.lt.not_ge (by rw [← h]; exact a.2))
        | inr a =>
          change a.val = r at h
          exact False.elim (hv.lt.not_ge (by rw [← h]; exact a.2))
      | some b =>
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg (fun a => some (Sum.inl a)) (Subtype.ext h)
          | inr b => exact False.elim ((branch_incomparable hG hu hv hne a b).1 h.le)
        | inr a =>
          cases b with
          | inl b => exact False.elim ((branch_incomparable hG hu hv hne b a).2 h.le)
          | inr b => exact congrArg (fun a => some (Sum.inr a)) (Subtype.ext h)
  · intro x
    rcases root_branches_cover hr hchildren x with rfl | hx | hx
    · exact ⟨none,rfl⟩
    · exact ⟨some (Sum.inl ⟨x,hx⟩),rfl⟩
    · exact ⟨some (Sum.inr ⟨x,hx⟩),rfl⟩

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
