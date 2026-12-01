/- GID: D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even-multiplicity one-step descent for Conjecture 3.9. -/

import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import D5.S3.Combinatorics.SetFamily.IrredundantExchange

/-!
# Even-multiplicity descent for irreducible decompositions

Special gaps split into singleton or pair blocks by residue modulo half the
multiplicity. The finite exchange on these blocks gives a family whose
intersection is the original semigroup. A private gap witnesses the necessity
of each resulting factor.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent

open D5.S3.Combinatorics.SetFamily.IrredundantExchange

/-- An additive submonoid of the naturals with finite complement. -/
def Numerical (S : AddSubmonoid ℕ) : Prop :=
  ((S : Set ℕ)ᶜ).Finite

/-- Global irreducibility among numerical semigroups. -/
def Irreducible (S : AddSubmonoid ℕ) : Prop :=
  ∀ T U : AddSubmonoid ℕ, Numerical T → Numerical U → T ⊓ U = S → T = S ∨ U = S

/-- An intersection of globally irreducible numerical semigroups in which each
factor omits an element belonging to every other factor. -/
def Decomposition (S : AddSubmonoid ℕ) (C : Finset (AddSubmonoid ℕ)) : Prop :=
  (∀ T ∈ C, Numerical T ∧ Irreducible T) ∧
  (∀ n : ℕ, n ∈ S ↔ ∀ T ∈ C, n ∈ T) ∧
  ∀ T ∈ C, ∃ n : ℕ, n ∉ T ∧ ∀ U ∈ C, U ≠ T → n ∈ U

/-- A positive length attained by an irredundant decomposition of `S`. -/
def Length (S : AddSubmonoid ℕ) (j : ℕ) : Prop :=
  0 < j ∧ ∃ C : Finset (AddSubmonoid ℕ), C.card = j ∧ Decomposition S C

/-- The least positive element of the submonoid. -/
def Multiplicity (S : AddSubmonoid ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∈ S ∧ ∀ n : ℕ, 0 < n → n ∈ S → m ≤ n

private theorem exists_conductor {S : AddSubmonoid ℕ} (hS : Numerical S) :
    ∃ c : ℕ, ∀ n ≥ c, n ∈ S := by
  obtain ⟨b, hb⟩ := hS.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra hmem
  have hle : n ≤ b := hb hmem
  omega

private theorem numerical_mono {S T : AddSubmonoid ℕ} (hS : Numerical S) (hST : S ≤ T) :
    Numerical T :=
  hS.subset fun _ hn => fun hm => hn (hST hm)

/-- A maximal extension avoiding a gap is globally irreducible. -/
private theorem extend_avoiding (U : AddSubmonoid ℕ) (hU : Numerical U)
    {F : ℕ} (hF : F ∉ U) :
    ∃ T : AddSubmonoid ℕ, U ≤ T ∧ Numerical T ∧ Irreducible T ∧ F ∉ T := by
  obtain ⟨c, hc⟩ := exists_conductor hU
  let P : Set (AddSubmonoid ℕ) := {T | U ≤ T ∧ F ∉ T}
  let restriction (T : AddSubmonoid ℕ) : Set ℕ := Set.Iio c ∩ (T : Set ℕ)
  have hfin : P.Finite := by
    apply Set.Finite.of_finite_image (f := restriction)
    · exact (Set.finite_Iio c).powerset.subset (by
        rintro _ ⟨T, _, rfl⟩
        exact Set.inter_subset_left)
    · intro T hT V hV hEq
      ext n
      by_cases hn : n < c
      · have eq := Set.ext_iff.mp hEq n
        simpa [restriction, hn] using eq
      · exact iff_of_true (hT.1 (hc n (by omega))) (hV.1 (hc n (by omega)))
  obtain ⟨T, hT, hmax⟩ := hfin.exists_maximal ⟨U, le_rfl, hF⟩
  refine ⟨T, hT.1, numerical_mono hU hT.1, ?_, hT.2⟩
  intro V W _ _ hVW
  have hTV : T ≤ V := hVW ▸ inf_le_left
  have hTW : T ≤ W := hVW ▸ inf_le_right
  have hnot : F ∉ V ∨ F ∉ W := by
    by_cases hv : F ∈ V
    · exact Or.inr fun hw => hT.2 (hVW ▸ AddSubmonoid.mem_inf.mpr ⟨hv, hw⟩)
    · exact Or.inl hv
  rcases hnot with hV | hW
  · exact Or.inl (le_antisymm (hmax ⟨hT.1.trans hTV, hV⟩ hTV) hTV)
  · exact Or.inr (le_antisymm (hmax ⟨hT.1.trans hTW, hW⟩ hTW) hTW)

/-- Adjoining the difference requires only two translates when its double is present. -/
private theorem irreducible_omitting_pair (B : AddSubmonoid ℕ) (hB : Numerical B)
    {a b : ℕ} (hab : a < b) (ha : a ∉ B) (hb : b ∉ B)
    (htwice : (b - a) + (b - a) ∈ B) :
    ∃ T : AddSubmonoid ℕ, B ≤ T ∧ Numerical T ∧ Irreducible T ∧ a ∉ T ∧ b ∉ T := by
  let d := b - a
  let U : AddSubmonoid ℕ :=
    { carrier := {n | n ∈ B ∨ ∃ x ∈ B, n = x + d}
      zero_mem' := Or.inl B.zero_mem
      add_mem' := by
        change ∀ {x y : ℕ}, (_ ∨ _) → (_ ∨ _) → (_ ∨ _)
        rintro x y (hx | ⟨x', hx', rfl⟩) (hy | ⟨y', hy', rfl⟩)
        · exact Or.inl (B.add_mem hx hy)
        · exact Or.inr ⟨x + y', B.add_mem hx hy', by omega⟩
        · exact Or.inr ⟨x' + y, B.add_mem hx' hy, by omega⟩
        · left
          convert B.add_mem (B.add_mem hx' hy') htwice using 1
          dsimp [d]
          omega }
  have hBU : B ≤ U := fun _ hx => Or.inl hx
  have hdU : d ∈ U := Or.inr ⟨0, B.zero_mem, by simp⟩
  have hbU : b ∉ U := by
    change ¬ (b ∈ B ∨ ∃ x ∈ B, b = x + d)
    rintro (hb' | ⟨x, hx, hxeq⟩)
    · exact hb hb'
    · have hxa : x = a := by dsimp [d] at hxeq; omega
      exact ha (hxa ▸ hx)
  obtain ⟨T, hUT, hT, hi, hTb⟩ := extend_avoiding U (numerical_mono hB hBU) hbU
  refine ⟨T, hBU.trans hUT, hT, hi, ?_, hTb⟩
  intro hTa
  have heq : a + d = b := by dsimp [d]; omega
  exact hTb (heq ▸ T.add_mem hTa (hUT hdU))

/-- A gap whose adjunction preserves the additive monoid laws. -/
private def SpecialGap (S : AddSubmonoid ℕ) (g : ℕ) : Prop :=
  g ∉ S ∧ g + g ∈ S ∧ ∀ s ∈ S, 0 < s → g + s ∈ S

/-- Additive closure makes the greatest element of the difference a special gap. -/
private theorem specialGap_of_greatest_difference {S T : AddSubmonoid ℕ} {g : ℕ}
    (hST : S ≤ T) (hgT : g ∈ T) (hgS : g ∉ S)
    (hmax : ∀ n ∈ T, n ∉ S → n ≤ g) : SpecialGap S g := by
  have hlarge (a : ℕ) (haT : a ∈ T) (ha : g < a) : a ∈ S := by
    by_contra hn
    exact (Nat.not_le_of_gt ha) (hmax a haT hn)
  have hgpos : 0 < g := Nat.pos_of_ne_zero (fun h => hgS (h ▸ S.zero_mem))
  exact ⟨hgS, hlarge _ (T.add_mem hgT hgT) (by omega),
    fun s hs hspos => hlarge _ (T.add_mem hgT (hST hs)) (by omega)⟩

/-- The greatest element in an overmonoid outside a numerical monoid is a special gap. -/
private theorem exists_greatest_specialGap {S T : AddSubmonoid ℕ} (hS : Numerical S)
    (hST : S ≤ T) (hne : T ≠ S) :
    ∃ g : ℕ, g ∈ T ∧ SpecialGap S g ∧ ∀ n ∈ T, n ∉ S → n ≤ g := by
  classical
  obtain ⟨c, hc⟩ := exists_conductor hS
  have hout : ∃ n : ℕ, n ∈ T ∧ n ∉ S := by
    by_contra! h
    exact hne (le_antisymm h hST)
  obtain ⟨n, hnT, hnS⟩ := hout
  let P (a : ℕ) : Prop := a ∈ T ∧ a ∉ S
  let g := Nat.findGreatest P c
  have hbound (a : ℕ) (ha : a ∉ S) : a ≤ c := by
    by_contra! h
    exact ha (hc a h.le)
  have hg : P g := Nat.findGreatest_spec (hbound n hnS) ⟨hnT, hnS⟩
  have hmax (a : ℕ) (haT : a ∈ T) (haS : a ∉ S) : a ≤ g :=
    Nat.le_findGreatest (hbound a haS) (show P a from ⟨haT, haS⟩)
  exact ⟨g, hg.1, specialGap_of_greatest_difference hST hg.1 hg.2 hmax, hmax⟩

section SpecialGapCover

variable {V : Type*}

/-- An overmonoid family has intersection `S` exactly when it omits every special gap. -/
private theorem intersection_eq_iff_covers {S : AddSubmonoid ℕ} (hS : Numerical S)
    (I : V → AddSubmonoid ℕ) (hI : ∀ i, S ≤ I i) :
    iInf I = S ↔ ∀ g, SpecialGap S g → ∃ i, g ∉ I i := by
  classical
  constructor
  · intro heq g hg
    by_contra! h
    exact hg.1 (heq ▸ (AddSubmonoid.mem_iInf.mpr h : g ∈ iInf I))
  · intro hcover
    by_contra hne
    have hST : S ≤ iInf I := fun _ hn => AddSubmonoid.mem_iInf.mpr (fun i => hI i hn)
    obtain ⟨g, hgI, hgS, _⟩ := exists_greatest_specialGap hS hST hne
    obtain ⟨i, hi⟩ := hcover g hgS
    exact hi (AddSubmonoid.mem_iInf.mp hgI i)

/-- Each omission witness for a single deletion can be replaced by a special gap. -/
private theorem exists_private_specialGap {S : AddSubmonoid ℕ} (hS : Numerical S)
    (I : V → AddSubmonoid ℕ) (heq : iInf I = S) (i : V)
    (hprivate : ∃ n, n ∉ I i ∧ ∀ j, j ≠ i → n ∈ I j) :
    ∃ g, SpecialGap S g ∧ g ∉ I i ∧ ∀ j, j ≠ i → g ∈ I j := by
  let T := iInf (fun j : {j : V // j ≠ i} => I j.val)
  have hST : S ≤ T := fun n hn => AddSubmonoid.mem_iInf.mpr
    (fun j => AddSubmonoid.mem_iInf.mp (show n ∈ iInf I from heq.symm ▸ hn) j.val)
  obtain ⟨n, hn, hothers⟩ := hprivate
  have hnS : n ∉ S := fun h => hn (AddSubmonoid.mem_iInf.mp
    (show n ∈ iInf I from heq.symm ▸ h) i)
  have hnT : n ∈ T := AddSubmonoid.mem_iInf.mpr (fun j => hothers j.val j.property)
  have hne : T ≠ S := fun h => hnS (h ▸ hnT)
  obtain ⟨g, hgT, hgS, _⟩ := exists_greatest_specialGap hS hST hne
  have hgOthers (j : V) (hj : j ≠ i) : g ∈ I j :=
    AddSubmonoid.mem_iInf.mp hgT ⟨j, hj⟩
  refine ⟨g, hgS, ?_, hgOthers⟩
  intro hgi
  have hgAll : g ∈ iInf I := AddSubmonoid.mem_iInf.mpr (fun j => by
    by_cases hji : j = i
    · exact hji.symm ▸ hgi
    · exact hgOthers j hji)
  exact hgS.1 (heq ▸ hgAll)

private theorem decomposition_specialGap_cover {S : AddSubmonoid ℕ} (hS : Numerical S)
    (C : Finset (AddSubmonoid ℕ)) :
    Decomposition S C →
      (∀ i : C, S ≤ i.val) ∧
      (∀ g, SpecialGap S g → ∃ i : C, g ∉ i.val) ∧
      (∀ i : C, ∃ g, SpecialGap S g ∧ g ∉ i.val ∧ ∀ j : C, j ≠ i → g ∈ j.val) := by
  let I : C → AddSubmonoid ℕ := Subtype.val
  rintro ⟨_, hinter, hprivate⟩
  have heq : iInf I = S := by
    ext n
    exact ⟨fun h => (hinter n).mpr (fun T hT => AddSubmonoid.mem_iInf.mp h ⟨T, hT⟩),
      fun h => AddSubmonoid.mem_iInf.mpr (fun i => (hinter n).mp h i.val i.property)⟩
  have hI (i : C) : S ≤ i.val := fun n hn => (hinter n).mp hn i.val i.property
  refine ⟨hI, (intersection_eq_iff_covers hS I hI).mp heq, ?_⟩
  intro i
  obtain ⟨n, hn, hothers⟩ := hprivate i.val i.property
  exact exists_private_specialGap hS I heq i
    ⟨n, hn, fun j hj => hothers j.val j.property (fun h => hj (Subtype.ext h))⟩

end SpecialGapCover

/-- A family of singleton or ordered pair blocks suitable for the exchange theorem.
A singleton is represented by a repeated slot. -/
private structure GapPairing (S : AddSubmonoid ℕ) (E : Type*) where
  slot : E → Bool → ℕ
  special : ∀ e b, SpecialGap S (slot e b)
  covers : ∀ g, SpecialGap S g → ∃ e b, slot e b = g
  ordered : ∀ e, slot e false ≤ slot e true
  twice_sub_mem : ∀ e, 2 * (slot e true - slot e false) ∈ S

section ResiduePairing

variable {S : AddSubmonoid ℕ} {k : ℕ}

private theorem specialGap_residue_injective {m : ℕ} (hm : m ∈ S) :
    Function.Injective (fun g : {g : ℕ // SpecialGap S g} => g.val % m) := by
  have ordered {x y : ℕ} (hx : SpecialGap S x) (hy : SpecialGap S y)
      (hxy : x ≤ y) (hmod : x ≡ y [MOD m]) : x = y := by
    by_contra hne
    have hpos : 0 < y - x := Nat.sub_pos_of_lt (lt_of_le_of_ne hxy hne)
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy).mp hmod
    have hd : y - x ∈ S := by
      rw [hq, Nat.mul_comm]
      simpa [nsmul_eq_mul] using S.nsmul_mem hm q
    have hyS := hx.2.2 (y - x) hd hpos
    rw [Nat.add_sub_of_le hxy] at hyS
    exact hy.1 hyS
  intro x y hxy
  apply Subtype.ext
  rcases le_total x.val y.val with hle | hle
  · exact ordered x.property y.property hle hxy
  · exact (ordered y.property x.property hle hxy.symm).symm

private theorem two_mul_sub_mem_of_modEq (hm : 2 * k ∈ S) {x y : ℕ}
    (hxy : x ≤ y) (hmod : x ≡ y [MOD k]) : 2 * (y - x) ∈ S := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy).mp hmod
  rw [hq]
  simpa [nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using S.nsmul_mem hm q

/-- A nonempty residue class of special gaps modulo `k`. -/
private def ResidueLabel (S : AddSubmonoid ℕ) (k : ℕ) :=
  { r : Fin k // ∃ g, SpecialGap S g ∧ g % k = r.val }

private noncomputable instance residueLabelFintype : Fintype (ResidueLabel S k) :=
  letI : Finite (ResidueLabel S k) := Finite.of_injective Subtype.val Subtype.val_injective
  Fintype.ofFinite _

private theorem card_residueLabel_le : Fintype.card (ResidueLabel S k) ≤ k := by
  simpa using Fintype.card_le_of_injective
    (fun r : ResidueLabel S k => r.val) Subtype.val_injective

/-- The finite set of special gaps belonging to a label. -/
private noncomputable def residueFiber (hS : Numerical S) (r : ResidueLabel S k) : Finset ℕ := by
  classical
  exact (Finset.range (exists_conductor hS).choose).filter
    (fun g => SpecialGap S g ∧ g % k = r.val.val)

@[simp] private theorem mem_residueFiber (hS : Numerical S) (r : ResidueLabel S k) {g : ℕ} :
    g ∈ residueFiber hS r ↔ SpecialGap S g ∧ g % k = r.val.val := by
  classical
  simp only [residueFiber, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact Nat.lt_of_not_ge (fun hge => h.1.1 ((exists_conductor hS).choose_spec g hge))

private theorem residueFiber_nonempty (hS : Numerical S) (r : ResidueLabel S k) :
    (residueFiber hS r).Nonempty := by
  obtain ⟨g, hg, hmod⟩ := r.property
  exact ⟨g, (mem_residueFiber hS r).mpr ⟨hg, hmod⟩⟩

private theorem card_residueFiber_le_two (hS : Numerical S) (hm : 2 * k ∈ S)
    (r : ResidueLabel S k) : (residueFiber hS r).card ≤ 2 := by
  have hk : 0 < k := Nat.zero_lt_of_lt r.val.isLt
  have hlt (g : ℕ) : (g % (2 * k)) / k < 2 := by
    exact (Nat.div_lt_iff_lt_mul hk).mpr (Nat.mod_lt g (by omega))
  let half (g : residueFiber hS r) : Fin 2 := ⟨(g.val % (2 * k)) / k, hlt g.val⟩
  have hrem (g : ℕ) : g % (2 * k) % k = g % k :=
    Nat.mod_mod_of_dvd g (dvd_mul_left k 2)
  have hinj : Function.Injective half := by
    intro x y hxy
    have hquot : (x.val % (2 * k)) / k = (y.val % (2 * k)) / k :=
      congrArg Fin.val hxy
    have hx := (mem_residueFiber hS r).mp x.property
    have hy := (mem_residueFiber hS r).mp y.property
    have hmod : x.val % (2 * k) = y.val % (2 * k) := by
      calc
        x.val % (2 * k) =
            (x.val % (2 * k)) % k + k * ((x.val % (2 * k)) / k) :=
          (Nat.mod_add_div _ _).symm
        _ = (y.val % (2 * k)) % k + k * ((y.val % (2 * k)) / k) := by
          rw [hrem, hrem, hx.2, hy.2, hquot]
        _ = y.val % (2 * k) := Nat.mod_add_div _ _
    let sx : {g : ℕ // SpecialGap S g} := ⟨x.val, hx.1⟩
    let sy : {g : ℕ // SpecialGap S g} := ⟨y.val, hy.1⟩
    have hs : sx = sy := specialGap_residue_injective hm hmod
    exact Subtype.ext (congrArg (fun g : {g : ℕ // SpecialGap S g} => g.val) hs)
  simpa using Fintype.card_le_of_injective half hinj

/-- A singleton repeats its only gap. A pair uses the lower gap at `false`. -/
private noncomputable def residueSlot (hS : Numerical S) (r : ResidueLabel S k) : Bool → ℕ
  | false => (residueFiber hS r).min' (residueFiber_nonempty hS r)
  | true => (residueFiber hS r).max' (residueFiber_nonempty hS r)

private theorem residueSlot_mem (hS : Numerical S) (r : ResidueLabel S k) (b : Bool) :
    residueSlot hS r b ∈ residueFiber hS r := by
  cases b
  · exact Finset.min'_mem _ _
  · exact Finset.max'_mem _ _

private theorem residueSlot_ordered (hS : Numerical S) (r : ResidueLabel S k) :
    residueSlot hS r false ≤ residueSlot hS r true :=
  Finset.min'_le_max' _ (residueFiber_nonempty hS r)

private theorem mem_residueFiber_iff_slot (hS : Numerical S) (hm : 2 * k ∈ S)
    (r : ResidueLabel S k) {g : ℕ} :
    g ∈ residueFiber hS r ↔ ∃ b, residueSlot hS r b = g := by
  refine ⟨fun hg => ?_, ?_⟩
  · by_contra! hn
    have hmin : residueSlot hS r false ≤ g := Finset.min'_le _ _ hg
    have hmax : g ≤ residueSlot hS r true := Finset.le_max' _ _ hg
    have hne : residueSlot hS r false ≠ residueSlot hS r true := by
      have := hn false
      omega
    have hsubset : {residueSlot hS r false, g, residueSlot hS r true} ⊆ residueFiber hS r := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact residueSlot_mem hS r false
      · exact hg
      · exact residueSlot_mem hS r true
    have hcard : ({residueSlot hS r false, g, residueSlot hS r true} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hn false, hne]),
        Finset.card_pair (Ne.symm (hn true))]
    have hlo := Finset.card_le_card hsubset
    have hhi := card_residueFiber_le_two hS hm r
    omega
  · rintro ⟨b, rfl⟩
    exact residueSlot_mem hS r b

/-- The nonempty residue classes partition the special gaps and have at most two slots. -/
private noncomputable def residuePairing (hS : Numerical S) (hk : 0 < k) (hm : 2 * k ∈ S) :
    GapPairing S (ResidueLabel S k) where
  slot := residueSlot hS
  special r b := ((mem_residueFiber hS r).mp (residueSlot_mem hS r b)).1
  covers g hg := by
    let r : ResidueLabel S k := ⟨⟨g % k, Nat.mod_lt _ hk⟩, g, hg, rfl⟩
    obtain ⟨b, hb⟩ := (mem_residueFiber_iff_slot hS hm r).mp
      ((mem_residueFiber hS r).mpr ⟨hg, rfl⟩)
    exact ⟨r, b, hb⟩
  ordered := residueSlot_ordered hS
  twice_sub_mem r := by
    have hx := ((mem_residueFiber hS r).mp (residueSlot_mem hS r false)).2
    have hy := ((mem_residueFiber hS r).mp (residueSlot_mem hS r true)).2
    exact two_mul_sub_mem_of_modEq hm (residueSlot_ordered hS r) (hx.trans hy.symm)

end ResiduePairing

section GapExchange

variable {S : AddSubmonoid ℕ} {E V : Type*}

/-- Omissions are membership failures in the original factors at the designated slots. -/
private def omits (P : GapPairing S E) (I : V → AddSubmonoid ℕ) : Omits E V :=
  fun e b i => P.slot e b ∉ I i

/-- A mask records exactly the slot omissions of an irreducible numerical overmonoid. -/
private def realized (P : GapPairing S E) (U : E → Bool → Prop) : Prop :=
  ∃ T : AddSubmonoid ℕ, S ≤ T ∧ Numerical T ∧ Irreducible T ∧
    ∀ e b, U e b ↔ P.slot e b ∉ T

private theorem canReplace (P : GapPairing S E) (hS : Numerical S)
    (I : V → AddSubmonoid ℕ) (hI : ∀ i, S ≤ I i) :
    CanReplace (omits P I) (realized P) := by
  intro f i j hi hj
  let R := I i ⊓ I j
  have hSR : S ≤ R := le_inf (hI i) (hI j)
  have hR : Numerical R := numerical_mono hS hSR
  have hx : P.slot f false ∉ R := fun hx => hi (AddSubmonoid.mem_inf.mp hx).1
  have hy : P.slot f true ∉ R := fun hy => hj (AddSubmonoid.mem_inf.mp hy).2
  have hex : ∃ T : AddSubmonoid ℕ, R ≤ T ∧ Numerical T ∧ Irreducible T ∧
      P.slot f false ∉ T ∧ P.slot f true ∉ T := by
    rcases eq_or_lt_of_le (P.ordered f) with heq | hlt
    · obtain ⟨T, hRT, hT, hirr, hg⟩ := extend_avoiding R hR hx
      exact ⟨T, hRT, hT, hirr, hg, heq ▸ hg⟩
    · apply irreducible_omitting_pair R hR hlt hx hy
      simpa only [Nat.two_mul] using hSR (P.twice_sub_mem f)
  obtain ⟨T, hRT, hT, hirr, hxT, hyT⟩ := hex
  refine ⟨fun e b => P.slot e b ∉ T, ⟨T, hSR.trans hRT, hT, hirr, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
  · intro b
    cases b
    · exact hxT
    · exact hyT
  · intro e b h
    by_cases hi' : P.slot e b ∈ I i
    · exact Or.inr (fun hj' => h (hRT (AddSubmonoid.mem_inf.mpr ⟨hi', hj'⟩)))
    · exact Or.inl hi'

private theorem omits_cover (P : GapPairing S E) {I : V → AddSubmonoid ℕ}
    (hcover : ∀ g, SpecialGap S g → ∃ i, g ∉ I i) :
    ∀ e b, ∃ i, omits P I e b i :=
  fun e b => hcover _ (P.special e b)

private theorem omits_private (P : GapPairing S E) {I : V → AddSubmonoid ℕ}
    (hprivate : ∀ i, ∃ g, SpecialGap S g ∧ g ∉ I i ∧ ∀ j, j ≠ i → g ∈ I j) :
    ∀ i, ∃ e b, omits P I e b i ∧ ∀ j, omits P I e b j → j = i := by
  intro i
  obtain ⟨g, hgS, hgi, hothers⟩ := hprivate i
  obtain ⟨e, b, he⟩ := P.covers g hgS
  refine ⟨e, b, show P.slot e b ∉ I i from he.symm ▸ hgi, ?_⟩
  intro j hj
  by_contra hne
  exact hj (he.symm ▸ hothers j hne)

end GapExchange

/-- Set-valued decomposition length equals indexed length when each factor has
an element omitted by it alone. Such witnesses force the index map to be injective. -/
private theorem length_of_indexed {ι : Type} [Fintype ι]
    (S : AddSubmonoid ℕ) (T : ι → AddSubmonoid ℕ) (hpos : 0 < Fintype.card ι)
    (htype : ∀ i, Numerical (T i) ∧ Irreducible (T i))
    (hintersection : ∀ n : ℕ, n ∈ S ↔ ∀ i, n ∈ T i)
    (hprivate : ∀ i, ∃ n : ℕ, n ∉ T i ∧ ∀ j, j ≠ i → n ∈ T j) :
    Length S (Fintype.card ι) := by
  classical
  have hinj : Function.Injective T := by
    intro i j hij
    by_contra hne
    obtain ⟨n, hn, hpriv⟩ := hprivate i
    exact hn (hij ▸ hpriv j (Ne.symm hne))
  refine ⟨hpos, Finset.univ.image T, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact htype i
  · intro n
    rw [hintersection n]
    constructor
    · intro hn U hU
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
      exact hn i
    · intro hn i
      exact hn (T i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨n, hn, hpriv⟩ := hprivate i
    refine ⟨n, hn, ?_⟩
    intro W hW hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
    exact hpriv j (fun hji => hne (congrArg T hji))

/-- Choose a numerical semigroup realizing each selected mask and assemble the
retained and new factors with the exact indexed cardinality. -/
private theorem length_of_exchange {S : AddSubmonoid ℕ} (hS : Numerical S)
    (C : Finset (AddSubmonoid ℕ)) (hC : Decomposition S C)
    {E : Type} [Fintype E] (P : GapPairing S E)
    (hsize : Fintype.card E < C.card) (htwo : 1 < C.card) :
    Length S (C.card - 1) := by
  classical
  let gap := P.slot
  obtain ⟨hold, hcover, hprivate⟩ := decomposition_specialGap_cover hS C hC
  let I : C → AddSubmonoid ℕ := Subtype.val
  obtain ⟨owners, removed, masks, hcount, hreal, hcov, hkeep, hreplace⟩ :=
    irredundant_exchange (omits P I) (realized P) (by simpa using hsize)
      (omits_cover P hcover) (omits_private P hprivate) (canReplace P hS I hold)
  let replacement (f : E) : AddSubmonoid ℕ := (hreal f).choose
  have hrepl (f : E) : S ≤ replacement f ∧ Numerical (replacement f) ∧
      Irreducible (replacement f) ∧ ∀ e s, masks f e s ↔ gap e s ∉ replacement f :=
    (hreal f).choose_spec
  let kept := (Finset.univ : Finset C) \ removed
  let added := internal owners removed
  let T : (kept ⊕ added) → AddSubmonoid ℕ :=
    Sum.elim (fun i => i.val.val) (fun f => replacement f.val)
  have hkept (i : kept) : i.val ∉ removed := (Finset.mem_sdiff.mp i.property).2
  have hadded (f : added) : Inside owners removed f.val := (mem_internal owners).mp f.property
  have hcontain : ∀ i, S ≤ T i := by
    intro i
    cases i with
    | inl i => exact hold i.val
    | inr f => exact (hrepl f.val).1
  have htypes : ∀ i, Numerical (T i) ∧ Irreducible (T i) := by
    intro i
    cases i with
    | inl i => exact hC.1 i.val.val i.val.property
    | inr f => exact ⟨(hrepl f.val).2.1, (hrepl f.val).2.2.1⟩
  have hnewSpecialCover : ∀ g, SpecialGap S g → ∃ i, g ∉ T i := by
    intro g hg
    obtain ⟨e, s, heq⟩ := P.covers g hg
    rcases hcov e s with ⟨i, hi, hmiss⟩ | ⟨f, hf, hmiss⟩
    · exact ⟨Sum.inl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩, heq ▸ hmiss⟩
    · exact ⟨Sum.inr ⟨f, (mem_internal owners).mpr hf⟩,
        heq ▸ ((hrepl f).2.2.2 e s |>.mp hmiss)⟩
  have hnewEq := (intersection_eq_iff_covers hS T hcontain).mpr hnewSpecialCover
  have hnewIntersection (n : ℕ) : n ∈ S ↔ ∀ i, n ∈ T i := by
    rw [← hnewEq, AddSubmonoid.mem_iInf]
  have hnewPrivateWitness : ∀ i, ∃ n : ℕ, n ∉ T i ∧ ∀ j, j ≠ i → n ∈ T j := by
    intro i
    cases i with
    | inl i =>
      obtain ⟨e, s, hn, hunique, hothers⟩ := hkeep i.val (hkept i)
      refine ⟨gap e s, hn, ?_⟩
      intro j hne
      by_contra hmiss
      cases j with
      | inl j =>
        exact hne (congrArg Sum.inl (Subtype.ext (hunique j.val (hkept j) hmiss)))
      | inr f =>
        exact hothers f.val (hadded f) ((hrepl f.val).2.2.2 e s |>.mpr hmiss)
    | inr f =>
      obtain ⟨e, s, hn, hkeeps, hothers⟩ := hreplace f.val (hadded f)
      refine ⟨gap e s, (hrepl f.val).2.2.2 e s |>.mp hn, ?_⟩
      intro j hne
      by_contra hmiss
      cases j with
      | inl i => exact hkeeps i.val (hkept i) hmiss
      | inr g =>
        exact hothers g.val (hadded g) (fun heq => hne (congrArg Sum.inr (Subtype.ext heq)))
          ((hrepl g.val).2.2.2 e s |>.mpr hmiss)
  have hcard : Fintype.card (kept ⊕ added) = C.card - 1 := by
    have hcount' : (Fintype.card C - removed.card) + added.card + 1 = C.card := by
      simpa only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, added]
        using hcount
    have hkeptCard : kept.card = Fintype.card C - removed.card := by
      simp only [kept, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    rw [← hkeptCard] at hcount'
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  exact hcard ▸ length_of_indexed S T (by omega) htypes hnewIntersection hnewPrivateWitness

/-- García-Sánchez–O'Neill, Conjecture 3.9 (arXiv:2602.00404v1). -/
theorem conjecture_3_9 (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite)
    {k j : ℕ} (hm : Multiplicity S (2 * k)) (hLower : k < j) (_hUpper : j < 2 * k)
    (hj : Length S j) : Length S (j - 1) := by
  obtain ⟨_, C, hcard, hC⟩ := hj
  have hk : 0 < k := by
    have := hm.1
    omega
  have hsize : Fintype.card (ResidueLabel S k) < C.card := by
    rw [hcard]
    exact card_residueLabel_le.trans_lt hLower
  exact hcard ▸ length_of_exchange hS C hC (residuePairing hS hk hm.2.1) hsize (by omega)

end D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
