/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/Series
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded quasisymmetric series and partition coefficients. -/


import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPowerSeries.Equiv
section

open MvPowerSeries Finsupp

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

def IsQuasisymmetric (f : MvPowerSeries ℕ ℚ) : Prop :=
  ∀ e : ℕ ↪o ℕ, killCompl e.toEmbedding f = f

def IsBounded (f : MvPowerSeries ℕ ℚ) : Prop :=
  ∃ n : ℕ, ∀ d : ℕ →₀ ℕ, n < d.degree → coeff d f = 0

def qsRing : Subalgebra ℚ (MvPowerSeries ℕ ℚ) where
  carrier := {f | IsQuasisymmetric f ∧ IsBounded f}
  zero_mem' := ⟨fun e => map_zero _, ⟨0, fun d _ => map_zero _⟩⟩
  one_mem' := by
    refine ⟨fun e => map_one _, ⟨0, fun d hd => ?_⟩⟩
    have h : d ≠ 0 := by rintro rfl; simp at hd
    simp [coeff_one, h]
  add_mem' := by
    intro f g ⟨hf, n, hn⟩ ⟨hg, m, hm⟩
    refine ⟨fun e => by rw [map_add, hf e, hg e], ⟨max n m, fun d hd => ?_⟩⟩
    rw [map_add, hn d (lt_of_le_of_lt (le_max_left _ _) hd),
      hm d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]
  mul_mem' := by
    intro f g ⟨hf,n,hn⟩ ⟨hg,m,hm⟩
    refine ⟨fun e => by rw [map_mul, hf e, hg e], ⟨n+m, fun d hd => ?_⟩⟩
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hdegrees : ij.1.degree + ij.2.degree = d.degree := by
      rw [← hsum, map_add]
    by_cases hi : n < ij.1.degree
    · rw [hn _ hi, zero_mul]
    · rw [hm _ (by omega), mul_zero]
  algebraMap_mem' r := by
    change IsQuasisymmetric (C r : MvPowerSeries ℕ ℚ) ∧ IsBounded (C r)
    refine ⟨fun e => killCompl_C (e := e.toEmbedding) r, ⟨0, fun d hd => ?_⟩⟩
    have h : d ≠ 0 := by rintro rfl; simp at hd
    exact coeff_C_of_ne_zero h r

abbrev QSym := qsRing

noncomputable def degreeHead (k : ℕ) (d : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 k + d.embDomain ⟨Nat.succ, Nat.succ_injective⟩

def fixHead (e : ℕ ↪o ℕ) : ℕ ↪o ℕ := by
  let f : ℕ → ℕ := fun x => match x with
    | 0 => 0
    | i+1 => (e i).succ
  have hf : StrictMono f := by
    intro i j hij
    cases i with
    | zero => cases j <;> simp_all [f]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Nat.succ_lt_succ (e.strictMono (Nat.lt_of_succ_lt_succ hij))
  exact OrderEmbedding.ofStrictMono f hf

@[simp] theorem fixHead_zero (e : ℕ ↪o ℕ) : fixHead e 0 = 0 := rfl

@[simp] theorem fixHead_succ (e : ℕ ↪o ℕ) (i : ℕ) :
    fixHead e i.succ = (e i).succ := rfl

private theorem degreeHead_embed (k : ℕ) (d : ℕ →₀ ℕ) (e : ℕ ↪o ℕ) :
    (degreeHead k d).embDomain (fixHead e).toEmbedding =
      degreeHead k (d.embDomain e.toEmbedding) := by
  rw [degreeHead, degreeHead, embDomain_add, embDomain_single, ← embDomain_trans_apply,
    ← embDomain_trans_apply]
  change single (fixHead e 0) k + _ = _
  rw [fixHead_zero]
  congr 1

noncomputable def headSlice (f : MvPowerSeries ℕ ℚ) (k : ℕ) : MvPowerSeries ℕ ℚ :=
  fun d => coeff (degreeHead k d) f

private theorem headSlice_qs {f : MvPowerSeries ℕ ℚ} (hf : IsQuasisymmetric f) (k : ℕ) :
    IsQuasisymmetric (headSlice f k) := by
  intro e
  ext d
  rw [coeff_killCompl]
  change coeff (degreeHead k (d.embDomain e.toEmbedding)) f =
    coeff (degreeHead k d) f
  rw [← degreeHead_embed, ← coeff_killCompl, hf (fixHead e)]

theorem degreeHead_degree (k : ℕ) (d : ℕ →₀ ℕ) :
    (degreeHead k d).degree = k + d.degree := by
  rw [degreeHead, map_add, degree_single, embDomain_eq_mapDomain, degree_mapDomain]

private theorem headSlice_bounded {f : MvPowerSeries ℕ ℚ} (hf : IsBounded f) (k : ℕ) :
    IsBounded (headSlice f k) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, fun d hd => ?_⟩
  change coeff (degreeHead k d) f = 0
  apply hn
  rw [degreeHead_degree]
  omega

noncomputable def headQs (f : QSym) (k : ℕ) : QSym :=
  ⟨headSlice f.1 k, headSlice_qs f.2.1 k, headSlice_bounded f.2.2 k⟩

def optionNat : Option ℕ ≃ ℕ where
  toFun := fun
    | none => 0
    | Option.some n => n.succ
  invFun := fun
    | 0 => none
    | n+1 => Option.some n
  left_inv := by rintro (_ | n) <;> rfl
  right_inv := by rintro (_ | n) <;> rfl

noncomputable def ambientSplit :
    MvPowerSeries ℕ ℚ →ₐ[ℚ] PowerSeries (MvPowerSeries ℕ ℚ) :=
  (optionEquivLeft ℕ ℚ).toAlgHom.comp (killCompl optionNat.toEmbedding)

theorem ambientSplit_coeff (f : MvPowerSeries ℕ ℚ) (k : ℕ) :
    PowerSeries.coeff k (ambientSplit f) = headSlice f k := by
  apply MvPowerSeries.ext
  intro d
  change coeff d (PowerSeries.coeff k
    (optionEquivLeft ℕ ℚ (killCompl optionNat.toEmbedding f))) = _
  rw [coeff_coeff_optionEquivLeft, coeff_killCompl]
  change coeff ((d.optionElim k).embDomain optionNat.toEmbedding) f =
    coeff (degreeHead k d) f
  apply congrArg (fun x => coeff x f)
  apply Finsupp.ext
  intro i
  cases i with
  | zero =>
    change (d.optionElim k).embDomain optionNat.toEmbedding
      (optionNat.toEmbedding none) = _
    rw [embDomain_apply_self]
    have hz : (d.embDomain ⟨Nat.succ, Nat.succ_injective⟩) 0 = 0 := by
      apply embDomain_of_notMem_range
      rintro ⟨j,hj⟩
      exact Nat.succ_ne_zero j hj
    simp [degreeHead,hz]
  | succ i =>
    change (d.optionElim k).embDomain optionNat.toEmbedding
      (optionNat.toEmbedding (Option.some i)) = _
    rw [embDomain_apply_self]
    have hs : (d.embDomain ⟨Nat.succ, Nat.succ_injective⟩) i.succ = d i :=
      embDomain_apply_self ⟨Nat.succ, Nat.succ_injective⟩ d i
    simp [degreeHead,hs]

noncomputable def headPower (f : QSym) : PowerSeries QSym :=
  PowerSeries.mk (headQs f)

theorem headPower_to_ambient (f : QSym) :
    PowerSeries.map qsRing.val.toRingHom (headPower f) = ambientSplit f.1 := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map, headPower, PowerSeries.coeff_mk, ambientSplit_coeff]
  rfl

noncomputable def headPowerHom : QSym →+* PowerSeries QSym where
  toFun := headPower
  map_one' := by
    apply PowerSeries.map_injective qsRing.val.toRingHom Subtype.val_injective
    rw [headPower_to_ambient, map_one]
    exact map_one ambientSplit
  map_mul' f g := by
    apply PowerSeries.map_injective qsRing.val.toRingHom Subtype.val_injective
    rw [headPower_to_ambient, map_mul, headPower_to_ambient, headPower_to_ambient]
    exact map_mul ambientSplit f.1 g.1
  map_zero' := by
    apply PowerSeries.map_injective qsRing.val.toRingHom Subtype.val_injective
    rw [headPower_to_ambient, map_zero]
    exact map_zero ambientSplit
  map_add' f g := by
    apply PowerSeries.map_injective qsRing.val.toRingHom Subtype.val_injective
    rw [headPower_to_ambient, map_add, headPower_to_ambient, headPower_to_ambient]
    exact map_add ambientSplit f.1 g.1

noncomputable def sizeBound (f : QSym) : ℕ := by
  classical
  exact Nat.find f.2.2

private theorem coeff_eq_zero_above (f : QSym) {n : ℕ} (hn : (sizeBound f) < n) :
    PowerSeries.coeff n (headPower f) = 0 := by
  classical
  rw [headPower, PowerSeries.coeff_mk]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  change coeff (degreeHead n d) f.1 = 0
  have hb := Nat.find_spec f.2.2
  exact hb _ (by rw [degreeHead_degree]; unfold sizeBound at hn; omega)

noncomputable def prependFun (f : QSym) : Polynomial QSym :=
  PowerSeries.trunc ((sizeBound f) + 1) (headPower f)

theorem prepend_to_power (f : QSym) :
    (prependFun f : PowerSeries QSym) = headPower f := by
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, prependFun, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_above f (by omega)).symm

noncomputable def prepend : QSym →+* Polynomial QSym where
  toFun := prependFun
  map_zero' := by
    apply Polynomial.coe_injective
    rw [prepend_to_power, Polynomial.coe_zero]
    exact map_zero headPowerHom
  map_one' := by
    apply Polynomial.coe_injective
    rw [prepend_to_power, Polynomial.coe_one]
    exact map_one headPowerHom
  map_add' f g := by
    apply Polynomial.coe_injective
    rw [prepend_to_power, Polynomial.coe_add, prepend_to_power, prepend_to_power]
    exact map_add headPowerHom f g
  map_mul' f g := by
    apply Polynomial.coe_injective
    rw [prepend_to_power, Polynomial.coe_mul, prepend_to_power, prepend_to_power]
    exact map_mul headPowerHom f g

def shiftEmbedding : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono Nat.succ
  (fun _ _ h => Nat.succ_lt_succ h)

theorem prepend_constant (f : QSym) : (prepend f).coeff 0 = f := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  change coeff d ((prependFun f).coeff 0).1 = _
  rw [← Polynomial.coeff_coe, prepend_to_power, headPower, PowerSeries.coeff_mk]
  change coeff (degreeHead 0 d) f.1 = _
  rw [degreeHead, single_zero, zero_add]
  change coeff (d.embDomain shiftEmbedding.toEmbedding) f.1 = _
  rw [← coeff_killCompl, f.2.1 shiftEmbedding]

theorem prepend_coeff (f : QSym) (k : ℕ) :
    (prepend f).coeff k = headQs f k := by
  change (prependFun f).coeff k = _
  rw [← Polynomial.coeff_coe, prepend_to_power, headPower, PowerSeries.coeff_mk]

theorem degreeHead_tail (d : ℕ →₀ ℕ) :
    degreeHead (d 0) (d.comapDomain Nat.succ Nat.succ_injective.injOn) = d := by
  apply Finsupp.ext
  intro i
  rw [degreeHead, Finsupp.add_apply]
  cases i with
  | zero =>
    rw [single_eq_same, embDomain_of_notMem_range, add_zero]
    rintro ⟨j,hj⟩
    exact Nat.succ_ne_zero j hj
  | succ i =>
    rw [single_eq_of_ne (Nat.succ_ne_zero i)]
    have he := embDomain_apply_self (M := ℕ) ⟨Nat.succ, Nat.succ_injective⟩
      (d.comapDomain Nat.succ Nat.succ_injective.injOn) i
    change (d.comapDomain Nat.succ Nat.succ_injective.injOn).embDomain
      ⟨Nat.succ, Nat.succ_injective⟩ i.succ = _ at he
    rw [zero_add, he, comapDomain_apply]

def shiftBy (k : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => k+n) (fun _ _ h => Nat.add_lt_add_left h k)

theorem prepend_natDegree_pos {f : QSym}
    (h : ∃ d : ℕ →₀ ℕ, d ≠ 0 ∧ coeff d f.1 ≠ 0) :
    0 < (prepend f).natDegree := by
  classical
  obtain ⟨d, hd, hcoeff⟩ := h
  have hs : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  let first := d.support.min' hs
  have hr : d ∈ Set.range (embDomain (shiftBy first).toEmbedding) := by
    apply (mem_range_embDomain_iff _ _).2
    intro i hi
    have hle : first ≤ i := Finset.min'_le _ _ hi
    exact ⟨i-first, by change first + (i-first) = i; omega⟩
  obtain ⟨m, hm⟩ := hr
  have hm0 : m 0 ≠ 0 := by
    have hf : d first ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hs)
    have he := embDomain_apply_self (shiftBy first).toEmbedding m 0
    change (m.embDomain (shiftBy first).toEmbedding) first = m 0 at he
    rw [hm] at he
    rwa [← he]
  let tail := m.comapDomain Nat.succ Nat.succ_injective.injOn
  have hshift : coeff m f.1 = coeff d f.1 := by
    rw [← hm, ← coeff_killCompl, f.2.1 (shiftBy first)]
  have hhead : (prepend f).coeff (m 0) ≠ 0 := by
    intro hz
    rw [prepend_coeff] at hz
    have hzero := congrArg (fun g : QSym => coeff tail g.1) hz
    change coeff (degreeHead (m 0) tail) f.1 = coeff tail 0 at hzero
    rw [degreeHead_tail, hshift, map_zero] at hzero
    exact hcoeff hzero
  exact Nat.pos_of_ne_zero hm0 |>.trans_le (Polynomial.le_natDegree_of_ne_zero hhead)

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

variable {V : Type*} [Fintype V] [PartialOrder V]

def Valid (label : V ≃ Fin (Fintype.card V)) (f : V → ℕ) : Prop :=
  ∀ a b : V, (a < b ∧ ¬ ∃ c : V, a < c ∧ c < b) →
    f a ≤ f b ∧ (label b < label a → f a < f b)

noncomputable def weight (f : V → ℕ) : ℕ →₀ ℕ :=
  ∑ v : V, Finsupp.single (f v) 1

omit [PartialOrder V] in
private theorem weight_degree (f : V → ℕ) : (weight f).degree = Fintype.card V := by
  simp [weight, map_sum, degree_single]

omit [PartialOrder V] in
theorem weight_apply (f : V → ℕ) (i : ℕ) :
    weight f i = Nat.card {v : V // f v = i} := by
  classical
  let ev : (ℕ →₀ ℕ) →+ ℕ := Finsupp.applyAddHom i
  change ev (∑ v, Finsupp.single (f v) 1) = _
  rw [map_sum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [ev, Finsupp.single_apply, eq_comm]

omit [PartialOrder V] in
private theorem weight_comp (f : V → ℕ) (e : ℕ ↪ ℕ) :
    weight (e ∘ f) = (weight f).embDomain e := by
  change (∑ v : V, Finsupp.single (e (f v)) 1) =
    (weight f).embDomain e
  rw [weight, embDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum]
  simp [Finsupp.mapDomain_single]

private theorem valid_comp_iff (label : V ≃ Fin (Fintype.card V)) (f : V → ℕ)
    (e : ℕ ↪o ℕ) : Valid label (e ∘ f) ↔ Valid label f := by
  simp [Valid]

omit [PartialOrder V] in
theorem mem_weight_support (f : V → ℕ) (v : V) : f v ∈ (weight f).support := by
  rw [Finsupp.mem_support_iff, weight_apply]
  exact (Nat.card_pos_iff.mpr ⟨⟨⟨v,rfl⟩⟩, inferInstance⟩).ne'

def Assignments (label : V ≃ Fin (Fintype.card V)) (d : ℕ →₀ ℕ) :=
  {f : V → ℕ // Valid label f ∧ weight f = d}

instance (label : V ≃ Fin (Fintype.card V)) (d : ℕ →₀ ℕ) :
    Finite (Assignments label d) := by
  let narrow (a : Assignments label d) (v : V) : d.support :=
    ⟨a.1 v, (congrArg (fun s : ℕ →₀ ℕ => a.1 v ∈ s.support) a.2.2).mp
      (mem_weight_support a.1 v)⟩
  apply Finite.of_injective narrow
  intro a b h
  apply Subtype.ext
  funext v
  exact congrArg (fun g : V → d.support => (g v : ℕ)) h

theorem target_card_eq (label : V ≃ Fin (Fintype.card V)) (d : ℕ →₀ ℕ) :
    Nat.card (Assignments label d) =
      Nat.card {f : V → ℕ // Valid label f ∧
        ∀ i : ℕ, Nat.card {v : V // f v = i} = d i} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  simp only [and_congr_right_iff]
  intro _
  constructor
  · intro h i
    simpa [weight_apply] using congrArg (fun d : ℕ →₀ ℕ => d i) h
  · intro h
    ext i
    rw [weight_apply, h]

noncomputable def partitionSeries (label : V ≃ Fin (Fintype.card V)) :
    MvPowerSeries ℕ ℚ :=
  fun d => Nat.card (Assignments label d)

theorem partitionSeries_homogeneous (label : V ≃ Fin (Fintype.card V)) :
    (partitionSeries label).IsHomogeneous (Fintype.card V) := by
  intro d hd
  change (Finsupp.weight (fun _ : ℕ => (1 : ℕ))) d = _
  rw [← Finsupp.degree_eq_weight_one]
  by_contra h
  have he : IsEmpty (Assignments label d) := ⟨fun a => h
    (by rw [← a.2.2, weight_degree])⟩
  apply hd
  change (Nat.card (Assignments label d) : ℚ) = 0
  simp

def mapAssignment (label : V ≃ Fin (Fintype.card V)) (d : ℕ →₀ ℕ)
    (e : ℕ ↪o ℕ) (a : Assignments label d) :
    Assignments label (d.embDomain e.toEmbedding) :=
  ⟨e ∘ a.1, (valid_comp_iff label a.1 e).mpr a.2.1, by
    change weight (e.toEmbedding ∘ a.1) = _
    exact (weight_comp a.1 e.toEmbedding).trans
      (congrArg (Finsupp.embDomain e.toEmbedding) a.2.2)⟩

theorem mapAssignment_injective (label : V ≃ Fin (Fintype.card V))
    (d : ℕ →₀ ℕ) (e : ℕ ↪o ℕ) : Function.Injective (mapAssignment label d e) := by
  intro a b h
  apply Subtype.ext
  funext v
  apply e.injective
  exact congrArg (fun a : Assignments label (d.embDomain e.toEmbedding) => a.1 v) h

theorem mapAssignment_surjective (label : V ≃ Fin (Fintype.card V))
    (d : ℕ →₀ ℕ) (e : ℕ ↪o ℕ) : Function.Surjective (mapAssignment label d e) := by
  intro a
  have hr (v : V) : ∃ y, e y = a.1 v := by
    have h := mem_weight_support a.1 v
    have he := congrArg Finsupp.support a.2.2
    rw [he, Finsupp.support_embDomain, Finset.mem_map] at h
    obtain ⟨y, _, hy⟩ := h
    exact ⟨y,hy⟩
  let pre : V → ℕ := fun v => (hr v).choose
  have hpre : e ∘ pre = a.1 := funext fun v => (hr v).choose_spec
  have hv : Valid label pre := (valid_comp_iff label pre e).mp (hpre ▸ a.2.1)
  have hd : weight pre = d := by
    apply Finsupp.embDomain_injective e.toEmbedding
    rw [← weight_comp pre e.toEmbedding]
    exact (congrArg weight hpre).trans a.2.2
  exact ⟨⟨pre,hv,hd⟩, Subtype.ext hpre⟩

private theorem partitionSeries_quasisymmetric (label : V ≃ Fin (Fintype.card V)) :
    IsQuasisymmetric (partitionSeries label) := by
  intro e
  apply MvPowerSeries.ext
  intro d
  rw [coeff_killCompl]
  have eqv := Equiv.ofBijective (mapAssignment label d e)
    ⟨mapAssignment_injective label d e, mapAssignment_surjective label d e⟩
  change (Nat.card (Assignments label (d.embDomain e.toEmbedding)) : ℚ) =
    (Nat.card (Assignments label d) : ℚ)
  exact_mod_cast (Nat.card_congr eqv).symm

noncomputable def enumerator (label : V ≃ Fin (Fintype.card V)) : QSym :=
  ⟨partitionSeries label, partitionSeries_quasisymmetric label,
    ⟨Fintype.card V, fun _ hd => MvPowerSeries.IsHomogeneous.coeff_eq_zero (partitionSeries_homogeneous label) hd.ne'⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

def Weighted {V : Type*} [Fintype V] (P : (V → ℕ) → Prop) (d : ℕ →₀ ℕ) :=
  {f : V → ℕ // P f ∧ weight f = d}

instance {V : Type*} [Fintype V] (P : (V → ℕ) → Prop) (d : ℕ →₀ ℕ) :
    Finite (Weighted P d) := by
  let embed (f : Weighted P d) (v : V) : d.support :=
    ⟨f.1 v, (congrArg (fun s : ℕ →₀ ℕ => f.1 v ∈ s.support) f.2.2).mp
      (mem_weight_support f.1 v)⟩
  apply Finite.of_injective embed
  intro a b h
  apply Subtype.ext
  funext v
  exact congrArg (fun g : V → d.support => (g v : ℕ)) h

noncomputable def series {V : Type*} [Fintype V] (P : (V → ℕ) → Prop) :
    MvPowerSeries ℕ ℚ :=
  fun d => Nat.card (Weighted P d)

private theorem weight_sum {U V : Type*} [Fintype U] [Fintype V] (f : U ⊕ V → ℕ) :
    weight f = weight (f ∘ Sum.inl) + weight (f ∘ Sum.inr) := by
  simp only [weight, Fintype.sum_sum_type, Function.comp_apply]

def sumPred {U V : Type*} (P : (U → ℕ) → Prop) (Q : (V → ℕ) → Prop)
    (f : U ⊕ V → ℕ) : Prop :=
  P (f ∘ Sum.inl) ∧ Q (f ∘ Sum.inr)

noncomputable def weightedSumEquiv {U V : Type*} [Fintype U] [Fintype V]
    (P : (U → ℕ) → Prop) (Q : (V → ℕ) → Prop) (d : ℕ →₀ ℕ) :
    Weighted (sumPred P Q) d ≃
      Σ ij : Finset.HasAntidiagonal.antidiagonal d, Weighted P ij.1.1 × Weighted Q ij.1.2 where
  toFun f := by
    let i := weight (f.1 ∘ Sum.inl)
    let j := weight (f.1 ∘ Sum.inr)
    have h : (i,j) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr ((weight_sum f.1).symm.trans f.2.2)
    exact ⟨⟨(i,j),h⟩, ⟨⟨f.1 ∘ Sum.inl,f.2.1.1,rfl⟩,⟨f.1 ∘ Sum.inr,f.2.1.2,rfl⟩⟩⟩
  invFun v := by
    let f := Sum.elim v.2.1.1 v.2.2.1
    have ha : f ∘ Sum.inl = v.2.1.1 := rfl
    have hb : f ∘ Sum.inr = v.2.2.1 := rfl
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · exact ha.symm ▸ v.2.1.2.1
    · exact hb.symm ▸ v.2.2.2.1
    · rw [weight_sum,ha,hb,v.2.1.2.2,v.2.2.2.2]
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp v.1.2
  left_inv f := by
    apply Subtype.ext
    funext x
    cases x <;> rfl
  right_inv v := by
    obtain ⟨⟨⟨i,j⟩,h⟩,⟨⟨a,ha,hia⟩,⟨b,hb,hjb⟩⟩⟩ := v
    dsimp at hia hjb
    subst i
    subst j
    rfl

theorem series_sum {U V : Type*} [Fintype U] [Fintype V]
    (P : (U → ℕ) → Prop) (Q : (V → ℕ) → Prop) :
    series (sumPred P Q) = series P * series Q := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [coeff_mul]
  change (Nat.card (Weighted (sumPred P Q) d) : ℚ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
        (Nat.card (Weighted P ij.1) : ℚ) * (Nat.card (Weighted Q ij.2) : ℚ)
  rw [Nat.card_congr (weightedSumEquiv P Q d), Nat.card_sigma]
  push_cast
  simp_rw [Nat.card_prod, Nat.cast_mul]
  exact Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal d)
    (fun ij => (Nat.card (Weighted P ij.1) : ℚ) * (Nat.card (Weighted Q ij.2) : ℚ))


private theorem weight_option {V : Type*} [Fintype V] (f : Option V → ℕ) :
    weight f = Finsupp.single (f none) 1 + weight (f ∘ Option.some) := by
  simp only [weight, Fintype.sum_option, Function.comp_apply]

def atRootZero {V : Type*} (P : (V → ℕ) → Prop) (f : Option V → ℕ) : Prop :=
  f none = 0 ∧ P (f ∘ Option.some)

noncomputable def rootZeroEquiv {V : Type*} [Fintype V]
    (P : (V → ℕ) → Prop) (d : ℕ →₀ ℕ) (hd : Finsupp.single 0 1 ≤ d) :
    Weighted (atRootZero P) d ≃ Weighted P (d - Finsupp.single 0 1) where
  toFun f := by
    have hh : Finsupp.single 0 1 + weight (f.1 ∘ Option.some) = d := by
      rw [← f.2.1.1, ← weight_option, f.2.2]
    refine ⟨f.1 ∘ Option.some,f.2.1.2,?_⟩
    have hc := congrArg (fun exponents : ℕ →₀ ℕ => exponents - Finsupp.single 0 1) hh
    simpa only [add_tsub_cancel_left] using hc
  invFun f := by
    let g : Option V → ℕ := fun
      | none => 0
      | Option.some v => f.1 v
    refine ⟨g,⟨rfl,f.2.1⟩,?_⟩
    rw [weight_option]
    change Finsupp.single 0 1 + weight f.1 = _
    rw [f.2.2, add_tsub_cancel_of_le hd]
  left_inv f := by
    apply Subtype.ext
    funext v
    cases v with
    | none => exact f.2.1.1.symm
    | some v => rfl
  right_inv f := by
    apply Subtype.ext
    rfl

private theorem series_root_zero {V : Type*} [Fintype V] (P : (V → ℕ) → Prop) :
    series (atRootZero P) = MvPowerSeries.X 0 * series P := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  by_cases hd : Finsupp.single 0 1 ≤ d
  · rw [ite_eq_left hd, one_mul]
    change (Nat.card (Weighted (atRootZero P) d) : ℚ) =
      (Nat.card (Weighted P (d - Finsupp.single 0 1)) : ℚ)
    exact_mod_cast Nat.card_congr (rootZeroEquiv P d hd)
  · rw [ite_eq_right hd]
    have hEmpty : IsEmpty (Weighted (atRootZero P) d) := by
      refine ⟨fun f => hd ?_⟩
      have hh : Finsupp.single 0 1 + weight (f.1 ∘ Option.some) = d := by
        rw [← f.2.1.1, ← weight_option, f.2.2]
      rw [← hh]
      exact le_add_right le_rfl
    change (Nat.card (Weighted (atRootZero P) d) : ℚ) = 0
    simp

def rootedPred {V : Type*} (P : (V → ℕ) → Prop) (strict : V → ℕ)
    (f : Option V → ℕ) : Prop :=
  P (f ∘ Option.some) ∧ ∀ v, f none + strict v ≤ f (Option.some v)

def thresholdPred {V : Type*} (P : (V → ℕ) → Prop) (strict : V → ℕ)
    (f : V → ℕ) : Prop :=
  P f ∧ ∀ v, strict v ≤ f v

private theorem root_zero_of_positive_coefficient {V : Type*} [Fintype V]
    {P : (V → ℕ) → Prop} {strict : V → ℕ} {d : ℕ →₀ ℕ}
    (hd : 0 < d 0) (f : Weighted (rootedPred P strict) d) : f.1 none = 0 := by
  have he := congrArg (fun exponents : ℕ →₀ ℕ => exponents 0) f.2.2
  rw [weight_apply] at he
  obtain ⟨⟨⟨v,hv⟩⟩,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card {v : Option V // f.1 v = 0}
    by rwa [he])
  cases v with
  | none => exact hv
  | some v =>
    have h := f.2.1.2 v
    omega

theorem coeff_rooted_positive {V : Type*} [Fintype V]
    (P : (V → ℕ) → Prop) (strict : V → ℕ) {d : ℕ →₀ ℕ}
    (hd : 0 < d 0) :
    coeff d (series (rootedPred P strict)) =
      coeff d (MvPowerSeries.X 0 * series (thresholdPred P strict)) := by
  rw [← series_root_zero]
  have eqv : Weighted (rootedPred P strict) d ≃ Weighted (atRootZero (thresholdPred P strict)) d := by
    apply Equiv.subtypeEquivRight
    intro f
    constructor
    · intro h
      have hz : f none = 0 := root_zero_of_positive_coefficient hd (⟨f,h⟩ :
        Weighted (rootedPred P strict) d)
      refine ⟨⟨hz, h.1.1, ?_⟩,h.2⟩
      intro v
      change strict v ≤ f (Option.some v)
      have hle := h.1.2 v
      change f none + strict v ≤ f (Option.some v) at hle
      rwa [hz, zero_add] at hle
    · intro h
      refine ⟨⟨h.1.2.1, ?_⟩,h.2⟩
      intro v
      have hz : f none = 0 := h.1.1
      rw [hz,zero_add]
      exact h.1.2.2 v
  change (Nat.card (Weighted (rootedPred P strict) d) : ℚ) =
    (Nat.card (Weighted (atRootZero (thresholdPred P strict)) d) : ℚ)
  exact_mod_cast Nat.card_congr eqv

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
