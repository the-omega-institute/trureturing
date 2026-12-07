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
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find

/-!
# Even-multiplicity descent for irreducible decompositions

Special gaps split into singleton or pair blocks by residue modulo half the
multiplicity. The finite exchange on these blocks gives a family whose
intersection is the original semigroup. A private gap witnesses the necessity
of each resulting factor.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent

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

/-- A maximal extension avoiding a gap is globally irreducible. -/
private theorem extend_avoiding (U : AddSubmonoid ℕ) (hU : Numerical U)
    {F : ℕ} (hF : F ∉ U) :
    ∃ T : AddSubmonoid ℕ, U ≤ T ∧ Numerical T ∧ Irreducible T ∧ F ∉ T := by
  have exists_conductor {S : AddSubmonoid ℕ} (hS : Numerical S) :
      ∃ c : ℕ, ∀ n ≥ c, n ∈ S := by
    obtain ⟨b, hb⟩ := hS.bddAbove
    refine ⟨b + 1, fun n hn => ?_⟩
    by_contra hmem
    have hle : n ≤ b := hb hmem
    omega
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
  refine ⟨T, hT.1, hU.subset (Set.compl_subset_compl.mpr hT.1), ?_, hT.2⟩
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
  obtain ⟨T, hUT, hT, hi, hTb⟩ := extend_avoiding U (hB.subset (Set.compl_subset_compl.mpr hBU)) hbU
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
  have exists_conductor {S : AddSubmonoid ℕ} (hS : Numerical S) :
      ∃ c : ℕ, ∀ n ≥ c, n ∈ S := by
    obtain ⟨b, hb⟩ := hS.bddAbove
    refine ⟨b + 1, fun n hn => ?_⟩
    by_contra hmem
    have hle : n ≤ b := hb hmem
    omega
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

/-- A nonempty residue class of special gaps modulo `k`. -/
private def ResidueLabel (S : AddSubmonoid ℕ) (k : ℕ) :=
  { r : Fin k // ∃ g, SpecialGap S g ∧ g % k = r.val }

private noncomputable instance residueLabelFintype : Fintype (ResidueLabel S k) :=
  letI : Finite (ResidueLabel S k) := Finite.of_injective Subtype.val Subtype.val_injective
  Fintype.ofFinite _

/-- The finite set of special gaps belonging to a label. -/
private noncomputable def residueFiber (hS : Numerical S) (r : ResidueLabel S k) : Finset ℕ := by
  classical
  exact hS.toFinset.filter (fun g => SpecialGap S g ∧ g % k = r.val.val)

private theorem card_residueFiber_le_two (hS : Numerical S) (hm : 2 * k ∈ S)
    (r : ResidueLabel S k) : (residueFiber hS r).card ≤ 2 := by
  have mem_residueFiber {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) {g : ℕ} :
      g ∈ residueFiber hS r ↔ SpecialGap S g ∧ g % k = r.val.val := by
    simp only [residueFiber, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Set.Finite.mem_toFinset (hs := hS)).mpr h.1.1, h⟩⟩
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
private noncomputable def residueSlot (hS : Numerical S) (r : ResidueLabel S k) : Bool → ℕ := by
  have mem_residueFiber {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) {g : ℕ} :
      g ∈ residueFiber hS r ↔ SpecialGap S g ∧ g % k = r.val.val := by
    simp only [residueFiber, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Set.Finite.mem_toFinset (hs := hS)).mpr h.1.1, h⟩⟩
  have residueFiber_nonempty {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) :
      (residueFiber hS r).Nonempty := by
    obtain ⟨g, hg, hmod⟩ := r.property
    exact ⟨g, (mem_residueFiber hS r).mpr ⟨hg, hmod⟩⟩
  have hr := residueFiber_nonempty hS r
  exact fun
    | false => (residueFiber hS r).min' hr
    | true => (residueFiber hS r).max' hr

private theorem mem_residueFiber_iff_slot (hS : Numerical S) (hm : 2 * k ∈ S)
    (r : ResidueLabel S k) {g : ℕ} :
    g ∈ residueFiber hS r ↔ ∃ b, residueSlot hS r b = g := by
  have residueSlot_mem {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) (b : Bool) :
      residueSlot hS r b ∈ residueFiber hS r := by
    cases b
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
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

end ResiduePairing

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

section ResidueExchange

open Finset

variable {S : AddSubmonoid ℕ} {k : ℕ} {C : Finset (AddSubmonoid ℕ)}

/-- At each slot of an occupied residue class, an owner is an old factor. -/
private abbrev GapOwners (S : AddSubmonoid ℕ) (k : ℕ)
    (C : Finset (AddSubmonoid ℕ)) := ResidueLabel S k → Bool → C

private theorem exists_local_replacement (hS : Numerical S) (hm : 2 * k ∈ S)
    (hold : ∀ i : C, S ≤ i.val) {f : ResidueLabel S k} (i j : C)
    (hi : residueSlot hS f false ∉ i.val) (hj : residueSlot hS f true ∉ j.val) :
    ∃ T : AddSubmonoid ℕ, i.val ⊓ j.val ≤ T ∧ Numerical T ∧ Irreducible T ∧
      residueSlot hS f false ∉ T ∧ residueSlot hS f true ∉ T := by
  have two_mul_sub_mem_of_modEq {S : AddSubmonoid ℕ} {k : ℕ} (hm : 2 * k ∈ S) {x y : ℕ}
      (hxy : x ≤ y) (hmod : x ≡ y [MOD k]) : 2 * (y - x) ∈ S := by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy).mp hmod
    rw [hq]
    simpa [nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using S.nsmul_mem hm q
  have mem_residueFiber {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) {g : ℕ} :
      g ∈ residueFiber hS r ↔ SpecialGap S g ∧ g % k = r.val.val := by
    simp only [residueFiber, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Set.Finite.mem_toFinset (hs := hS)).mpr h.1.1, h⟩⟩
  have residueSlot_mem {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) (b : Bool) :
      residueSlot hS r b ∈ residueFiber hS r := by
    cases b
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  have residueFiber_nonempty {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) :
      (residueFiber hS r).Nonempty := by
    obtain ⟨g, hg, hmod⟩ := r.property
    exact ⟨g, (mem_residueFiber hS r).mpr ⟨hg, hmod⟩⟩
  have residueSlot_ordered {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) :
      residueSlot hS r false ≤ residueSlot hS r true := by
    exact Finset.min'_le_max' _ (residueFiber_nonempty hS r)
  let R := i.val ⊓ j.val
  have hSR : S ≤ R := le_inf (hold i) (hold j)
  have hR : Numerical R := hS.subset (Set.compl_subset_compl.mpr hSR)
  have hx : residueSlot hS f false ∉ R := fun hx => hi (AddSubmonoid.mem_inf.mp hx).1
  have hy : residueSlot hS f true ∉ R := fun hy => hj (AddSubmonoid.mem_inf.mp hy).2
  have hex : ∃ T : AddSubmonoid ℕ, R ≤ T ∧ Numerical T ∧ Irreducible T ∧
      residueSlot hS f false ∉ T ∧ residueSlot hS f true ∉ T := by
    rcases eq_or_lt_of_le (residueSlot_ordered hS f) with heq | hlt
    · obtain ⟨T, hRT, hT, hirr, hg⟩ := extend_avoiding R hR hx
      exact ⟨T, hRT, hT, hirr, hg, heq ▸ hg⟩
    · apply irreducible_omitting_pair R hR hlt hx hy
      have hxMod := ((mem_residueFiber hS f).mp (residueSlot_mem hS f false)).2
      have hyMod := ((mem_residueFiber hS f).mp (residueSlot_mem hS f true)).2
      simpa only [Nat.two_mul] using
        hSR (two_mul_sub_mem_of_modEq hm hlt.le (hxMod.trans hyMod.symm))
  exact hex

variable (o : GapOwners S k C)

private def Touch (B : Finset C) (e : ResidueLabel S k) : Prop := ∃ s, o e s ∈ B

/-- Both endpoints of an edge belong to the given vertex set. -/
private def Inside (B : Finset C) (e : ResidueLabel S k) : Prop := ∀ s, o e s ∈ B

private def Cross (B : Finset C) (e : ResidueLabel S k) : Prop := Touch o B e ∧ ¬ Inside o B e

private noncomputable def incident (B : Finset C) : Finset (ResidueLabel S k) := by
  classical exact univ.filter (Touch o B)

/-- The labelled edges with both endpoints in the given vertex set. -/
private noncomputable def internal (B : Finset C) : Finset (ResidueLabel S k) := by
  classical exact univ.filter (Inside o B)

/-- A nonempty vertex set whose every nontrivial cut is crossed needs at least
one fewer edge than vertices. This counts labelled edges, including multiplicities. -/
private theorem card_le_edges_add_one {A : Finset C} (hne : A.Nonempty) (F : Finset (ResidueLabel S k))
    (hcut : ∀ B, B.Nonempty → B ⊂ A → ∃ e ∈ F, Inside o A e ∧ Cross o B e) :
    A.card ≤ F.card + 1 := by
  classical
  have inside_mono (o : GapOwners S k C) {B C : Finset C} (hBC : B ⊆ C) {e : ResidueLabel S k}
      (he : Inside o B e) : Inside o C e := by
    exact fun s => hBC (he s)
  have cross_iff (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      Cross o B e ↔ ∃ s : Bool, o e s ∈ B ∧ o e (!s) ∉ B := by
    classical
    constructor
    · rintro ⟨⟨s, hs⟩, hn⟩
      refine ⟨s, hs, fun ht => hn ?_⟩
      cases s <;> intro t <;> cases t <;> assumption
    · rintro ⟨s, hs, hn⟩
      exact ⟨⟨s, hs⟩, fun h => hn (h (!s))⟩
  let seen : Finset C → Finset (ResidueLabel S k) := fun B => F.filter (Inside o B)
  have bound (n : ℕ) (B : Finset C) (hB : B ⊆ A) (hBn : B.Nonempty)
      (hn : A.card - B.card = n) : A.card + (seen B).card ≤ B.card + F.card := by
    induction n using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases hEq : B = A
      · subst B
        exact Nat.add_le_add_left (card_filter_le _ _) _
      have hbProper := Finset.ssubset_iff_subset_ne.mpr ⟨hB, hEq⟩
      obtain ⟨e, heF, heA, heB⟩ := hcut B hBn hbProper
      obtain ⟨s, hs, ht⟩ := (cross_iff o).mp heB
      let C := insert (o e (!s)) B
      have hBC : B ⊆ C := fun _ h => mem_insert_of_mem h
      have hC : C ⊆ A := insert_subset_iff.mpr ⟨heA (!s), hB⟩
      have hCn : C.Nonempty := ⟨_, mem_insert_self _ _⟩
      have hcardC : C.card = B.card + 1 := card_insert_of_notMem ht
      have hseen : seen B ⊂ seen C := by
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · refine ⟨e, mem_filter.mpr ⟨heF, ?_⟩, fun h => ht ((mem_filter.mp h).2 (!s))⟩
          cases s <;> intro t <;> cases t
          all_goals first | exact mem_insert_self _ _ | exact hBC hs
        · intro f hf
          exact mem_filter.mpr ⟨(mem_filter.mp hf).1, inside_mono o hBC (mem_filter.mp hf).2⟩
      have hcLe := card_le_card hC
      have hbLt := card_lt_card hbProper
      have hseenLt := card_lt_card hseen
      have hstep := ih (A.card - C.card) (by omega) C hC hCn rfl
      omega
  obtain ⟨v, hv⟩ := hne
  have h := bound (A.card - ({v} : Finset C).card) {v}
    (singleton_subset_iff.mpr hv) ⟨v, mem_singleton_self _⟩ rfl
  simp only [card_singleton] at h
  omega

variable {o}

private def Respects (hS : Numerical S) (o : GapOwners S k C) : Prop :=
  ∀ r b, residueSlot hS r b ∉ (o r b).val

/-- Moving a crossing endpoint out of a tight side contradicts minimal
incidence across all owner assignments. -/
private theorem support_on_side (hS : Numerical S) {A B : Finset C} {e : ResidueLabel S k} {s : Bool}
    (hown : Respects hS o) (hB : B ⊂ A)
    (hminimal : ∀ (p : GapOwners S k C), Respects hS p → ∀ B, B.card < A.card → B.card ≤ (incident p B).card)
    (hs : o e s ∈ B) (ht : o e (!s) ∉ B)
    (htight : (incident o B).card = B.card) :
    ∀ i, residueSlot hS e s ∉ i.val → i ∈ B := by
  classical
  have mem_incident (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ incident o B ↔ Touch o B e := by
    classical simp [incident]
  intro i hi
  by_contra hin
  let p : GapOwners S k C := fun f t => if f = e ∧ t = s then i else o f t
  have hp : Respects hS p := by
    intro f t
    by_cases h : f = e ∧ t = s
    · obtain ⟨rfl, rfl⟩ := h
      simpa [p] using hi
    · simpa [p, h] using hown f t
  have hle : incident p B ⊆ (incident o B).erase e := by
    intro f hf
    obtain ⟨t, ht'⟩ := (mem_incident p).mp hf
    have hne : f ≠ e := by
      rintro rfl
      by_cases hts : t = s
      · exact hin (by simpa [p, hts] using ht')
      · have htopp : t = !s := by cases s <;> cases t <;> simp_all
        exact ht (by simpa [p, hts, htopp] using ht')
    exact mem_erase.mpr ⟨hne, (mem_incident o).mpr ⟨t, by simpa [p, hne] using ht'⟩⟩
  have he : e ∈ incident o B := (mem_incident o).mpr ⟨s, hs⟩
  have hstrict := card_erase_lt_of_mem he
  have hleCard := card_le_card hle
  have hmin := hminimal p hp B (card_lt_card hB)
  omega

private def UniqueCross (B : Finset C) (f : ResidueLabel S k) : Prop :=
  Cross o B f ∧ ∀ e, Cross o B e → e = f

private theorem cut_card {A B : Finset C} {f : ResidueLabel S k}
    (hclosed : ∀ e, Touch o A e → Inside o A e) (hB : B ⊂ A) (hBn : B.Nonempty)
    (hminimal : ∀ C, C.card < A.card → C.card ≤ (incident o C).card)
    (hcard : (incident o A).card + 1 = A.card) (hcut : UniqueCross (o := o) B f) :
    (incident o B).card = B.card ∧ (internal o B).card + 1 = B.card := by
  classical
  have mem_incident (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ incident o B ↔ Touch o B e := by
    classical simp [incident]
  have mem_internal (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ internal o B ↔ Inside o B e := by
    classical simp [internal]
  have incident_split {o : GapOwners S k C} {A B : Finset C} (hB : B ⊆ A) :
      incident o B ∪ incident o (A \ B) = incident o A := by
    ext e
    simp only [mem_union, mem_incident, Touch, ← exists_or, mem_sdiff]
    exact exists_congr fun s => ⟨fun h => h.elim (@hB _) And.left,
      fun h => if hb : o e s ∈ B then Or.inl hb else Or.inr ⟨h, hb⟩⟩
  have cross_iff (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      Cross o B e ↔ ∃ s : Bool, o e s ∈ B ∧ o e (!s) ∉ B := by
    classical
    constructor
    · rintro ⟨⟨s, hs⟩, hn⟩
      refine ⟨s, hs, fun ht => hn ?_⟩
      cases s <;> intro t <;> cases t <;> assumption
    · rintro ⟨s, hs, hn⟩
      exact ⟨⟨s, hs⟩, fun h => hn (h (!s))⟩
  have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
  have hRest : A \ B ⊂ A := by
    obtain ⟨v, hv⟩ := hBn
    exact (Finset.ssubset_iff_of_subset sdiff_subset).mpr
      ⟨v, hsub hv, fun h => (mem_sdiff.mp h).2 hv⟩
  have hinter : incident o B ∩ incident o (A \ B) = {f} := by
    ext e
    rw [mem_singleton]
    constructor
    · intro he
      obtain ⟨s, hs⟩ := (mem_incident o).mp (mem_inter.mp he).1
      obtain ⟨t, ht⟩ := (mem_incident o).mp (mem_inter.mp he).2
      exact hcut.2 e ⟨⟨s, hs⟩, fun h => (mem_sdiff.mp ht).2 (h t)⟩
    · rintro rfl
      obtain ⟨s, hs, ht⟩ := (cross_iff o).mp hcut.1
      have hin := hclosed e ⟨s, hsub hs⟩
      exact mem_inter.mpr ⟨(mem_incident o).mpr ⟨s, hs⟩,
        (mem_incident o).mpr ⟨!s, mem_sdiff.mpr ⟨hin (!s), ht⟩⟩⟩
  have hsum := card_union_add_card_inter (incident o B) (incident o (A \ B))
  rw [incident_split hsub, hinter, card_singleton, hcard] at hsum
  have hpartition := card_sdiff_add_card_eq_card hsub
  have hminB := hminimal B (card_lt_card hB)
  have hminRest := hminimal (A \ B) (card_lt_card hRest)
  have hfilter : (incident o B).erase f = internal o B := by
    ext e
    simp only [mem_erase, mem_incident, mem_internal]
    constructor
    · rintro ⟨hne, ht⟩
      by_contra hn
      exact hne (hcut.2 e ⟨ht, hn⟩)
    · intro hi
      exact ⟨fun h => hcut.1.2 (h ▸ hi), ⟨false, hi false⟩⟩
  have herase := card_erase_add_one ((mem_incident o).mpr hcut.1.1)
  rw [hfilter] at herase
  omega

private theorem exists_closed_owners (hS : Numerical S)
    (hcover : ∀ (e : ResidueLabel S k) s, ∃ i : C, residueSlot hS e s ∉ i.val)
    (hcard : Fintype.card (ResidueLabel S k) < Fintype.card C) :
    ∃ (o : GapOwners S k C), Respects hS o ∧ ∃ A : Finset C, A.Nonempty ∧
      (internal o A).card + 1 = A.card ∧
      (incident o A).card + 1 = A.card ∧
      (∀ e, Touch o A e → Inside o A e) ∧
      (∀ B, B.Nonempty → B ⊂ A → ∃ e, Inside o A e ∧ Cross o B e) ∧
      (∀ (p : GapOwners S k C), Respects hS p → ∀ B : Finset C,
        B.card < A.card → B.card ≤ (incident p B).card) := by
  classical
  have mem_incident (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ incident o B ↔ Touch o B e := by
    classical simp [incident]
  have mem_internal (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ internal o B ↔ Inside o B e := by
    classical simp [internal]
  have internal_subset_incident (o : GapOwners S k C) (B : Finset C) : internal o B ⊆ incident o B := by
    exact fun _ he => (mem_incident o).mpr ⟨false, (mem_internal o).mp he false⟩
  have incident_split {o : GapOwners S k C} {A B : Finset C} (hB : B ⊆ A) :
      incident o B ∪ incident o (A \ B) = incident o A := by
    ext e
    simp only [mem_union, mem_incident, Touch, ← exists_or, mem_sdiff]
    exact exists_congr fun s => ⟨fun h => h.elim (@hB _) And.left,
      fun h => if hb : o e s ∈ B then Or.inl hb else Or.inr ⟨h, hb⟩⟩
  have cross_of_mem_inter {o : GapOwners S k C} {A B : Finset C} {e : ResidueLabel S k}
      (hB : B ⊆ A) (he : e ∈ incident o B ∩ incident o (A \ B)) :
      Cross o B e ∧ Inside o A e ∧ Cross o (A \ B) e := by
    obtain ⟨hs, ht⟩ := mem_inter.mp he
    obtain ⟨s, hs⟩ := (mem_incident o).mp hs
    obtain ⟨t, ht⟩ := (mem_incident o).mp ht
    exact ⟨⟨⟨s, hs⟩, fun h => (mem_sdiff.mp ht).2 (h t)⟩,
      by
        have hne : s ≠ t := fun h => (mem_sdiff.mp ht).2 (h ▸ hs)
        intro u
        cases s <;> cases t <;> cases u <;> first
          | contradiction
          | exact hB hs
          | exact (mem_sdiff.mp ht).1,
      ⟨⟨t, ht⟩, fun h => (mem_sdiff.mp (h s)).2 hs⟩⟩
  let P : Finset C → Prop := fun A =>
    ∃ (p : GapOwners S k C), Respects hS p ∧ (incident p A).card < A.card
  have hex : ∃ A, P A := by
    let p : GapOwners S k C := fun e s => (hcover e s).choose
    refine ⟨univ, p, fun e s => (hcover e s).choose_spec, ?_⟩
    have h := card_le_univ (incident p (univ : Finset C))
    simpa only [card_univ] using h.trans_lt hcard
  obtain ⟨A, ⟨o, ho, hdef⟩, hmin⟩ :=
    Set.exists_min_image {A | P A} Finset.card (Set.toFinite _) hex
  have hminimal (p : GapOwners S k C) (hp : Respects hS p) (B : Finset C)
      (hB : B.card < A.card) : B.card ≤ (incident p B).card := by
    by_contra! hn
    exact (Nat.not_le_of_gt hB) (hmin B ⟨p, hp, hn⟩)
  have hA : A.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hdef)
  have hcuts (B : Finset C) (hBn : B.Nonempty) (hB : B ⊂ A) :
      ∃ e, Inside o A e ∧ Cross o B e := by
    have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
    obtain ⟨v, hv⟩ := hBn
    have hRest : A \ B ⊂ A := (Finset.ssubset_iff_of_subset sdiff_subset).mpr
      ⟨v, hsub hv, fun h => (mem_sdiff.mp h).2 hv⟩
    have hbLo := hminimal o ho B (card_lt_card hB)
    have hcLo := hminimal o ho (A \ B) (card_lt_card hRest)
    have hsum := card_union_add_card_inter (incident o B) (incident o (A \ B))
    rw [incident_split hsub] at hsum
    have hpartition := card_sdiff_add_card_eq_card hsub
    have hpos : 0 < (incident o B ∩ incident o (A \ B)).card := by omega
    obtain ⟨e, he⟩ := card_pos.mp hpos
    have h := cross_of_mem_inter hsub he
    exact ⟨e, h.2.1, h.1⟩
  have hnum := card_le_edges_add_one o hA (internal o A) (by
    intro B hBn hB
    obtain ⟨e, heA, heB⟩ := hcuts B hBn hB
    exact ⟨e, (mem_internal o).mpr heA, heA, heB⟩)
  have hsub := internal_subset_incident o A
  have hle := card_le_card hsub
  have heq : internal o A = incident o A :=
    eq_of_subset_of_card_le hsub (by omega)
  have hclosed (e : ResidueLabel S k) (he : Touch o A e) : Inside o A e := by
    rw [← mem_internal o, heq]
    exact (mem_incident o).mpr he
  exact ⟨o, ho, A, hA, by omega, by omega, hclosed, hcuts, hminimal⟩

private theorem exists_rooted_cut {A : Finset C} {r : C} (hr : r ∈ A)
    (hclosed : ∀ e, Touch o A e → Inside o A e)
    (hcuts : ∀ B, B.Nonempty → B ⊂ A → ∃ e, Inside o A e ∧ Cross o B e)
    (hcard : (internal o A).card + 1 = A.card) {f : ResidueLabel S k} (hf : Inside o A f) :
    ∃ B, B.Nonempty ∧ B ⊂ A ∧ r ∉ B ∧ UniqueCross (o := o) B f := by
  classical
  have mem_internal (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ internal o B ↔ Inside o B e := by
    classical simp [internal]
  have cross_iff (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      Cross o B e ↔ ∃ s : Bool, o e s ∈ B ∧ o e (!s) ∉ B := by
    classical
    constructor
    · rintro ⟨⟨s, hs⟩, hn⟩
      refine ⟨s, hs, fun ht => hn ?_⟩
      cases s <;> intro t <;> cases t <;> assumption
    · rintro ⟨s, hs, hn⟩
      exact ⟨⟨s, hs⟩, fun h => hn (h (!s))⟩
  have cut_complement {o : GapOwners S k C} {A B : Finset C}
      (hclosed : ∀ e, Touch o A e → Inside o A e) (hB : B ⊆ A) {e : ResidueLabel S k} :
      Cross o B e ↔ Cross o (A \ B) e := by
    constructor
    · intro he
      obtain ⟨s, hs, ht⟩ := (cross_iff o).mp he
      have hA := hclosed e ⟨s, hB hs⟩
      refine (cross_iff o).mpr ⟨!s, mem_sdiff.mpr ⟨hA (!s), ht⟩, ?_⟩
      simpa using fun h : o e s ∈ A \ B => (mem_sdiff.mp h).2 hs
    · intro he
      obtain ⟨s, hs, ht⟩ := (cross_iff o).mp he
      have hA := hclosed e ⟨s, (mem_sdiff.mp hs).1⟩
      have htB : o e (!s) ∈ B := by
        by_contra hn
        exact ht (mem_sdiff.mpr ⟨hA (!s), hn⟩)
      refine (cross_iff o).mpr ⟨!s, htB, ?_⟩
      simpa using (mem_sdiff.mp hs).2
  have hmem := (mem_internal o).mpr hf
  have hn : ¬ ∀ B : Finset C, B.Nonempty → B ⊂ A →
      ∃ e ∈ (internal o A).erase f, Inside o A e ∧ Cross o B e := by
    intro h
    have hlo := card_le_edges_add_one o (show A.Nonempty from ⟨r, hr⟩) _ h
    have hstep := card_erase_add_one hmem
    omega
  push Not at hn
  obtain ⟨B, hBn, hB, hn⟩ := hn
  have hsub := (Finset.ssubset_iff_subset_ne.mp hB).1
  have hunique (e : ResidueLabel S k) (he : Cross o B e) : e = f := by
    by_contra hne
    obtain ⟨s, hs⟩ := he.1
    have heA := hclosed e ⟨s, hsub hs⟩
    exact hn e (mem_erase.mpr ⟨hne, (mem_internal o).mpr heA⟩) heA he
  obtain ⟨e, _, he⟩ := hcuts B hBn hB
  have hout : UniqueCross (o := o) B f := ⟨hunique e he ▸ he, hunique⟩
  by_cases hrB : r ∈ B
  · obtain ⟨v, hvA, hvB⟩ := (Finset.ssubset_iff_of_subset hsub).mp hB
    refine ⟨A \ B, ⟨v, mem_sdiff.mpr ⟨hvA, hvB⟩⟩,
      (Finset.ssubset_iff_of_subset sdiff_subset).mpr
        ⟨r, hr, fun h => (mem_sdiff.mp h).2 hrB⟩,
      fun h => (mem_sdiff.mp h).2 hrB, ?_⟩
    exact ⟨(cut_complement hclosed hsub).mp hout.1,
      fun e h => hout.2 e ((cut_complement hclosed hsub).mpr h)⟩
  · exact ⟨B, hBn, hB, hrB, hout⟩

private theorem subset_of_rooted_cuts {A B P : Finset C} {r : C} {t f : ResidueLabel S k}
    (hr : r ∈ A) (hrB : r ∉ B) (hrP : r ∉ P)
    (hB : B ⊆ A) (hP : P ⊆ A) (hBn : B.Nonempty)
    (hcuts : ∀ C, C.Nonempty → C ⊂ A → ∃ e, Inside o A e ∧ Cross o C e)
    (hcutB : UniqueCross (o := o) B f) (hcutP : UniqueCross (o := o) P t)
    (hfP : Inside o P f) : B ⊆ P := by
  classical
  have inside_mono (o : GapOwners S k C) {B C : Finset C} (hBC : B ⊆ C) {e : ResidueLabel S k}
      (he : Inside o B e) : Inside o C e := by
    exact fun s => hBC (he s)
  have hU : B ∪ P ⊆ A := union_subset hB hP
  have hUproper : B ∪ P ⊂ A :=
    (Finset.ssubset_iff_of_subset hU).mpr ⟨r, hr, by simp [hrB, hrP]⟩
  obtain ⟨e, _, he⟩ := hcuts (B ∪ P) (hBn.mono subset_union_left) hUproper
  have hnotB : ¬ Inside o B e := fun h => he.2 (inside_mono o subset_union_left h)
  have hnotP : ¬ Inside o P e := fun h => he.2 (inside_mono o subset_union_right h)
  obtain ⟨s, hs⟩ := he.1
  have htU : Cross o (B ∪ P) t := by
    rcases mem_union.mp hs with hs | hs
    · have hef := hcutB.2 e ⟨⟨s, hs⟩, hnotB⟩
      exact (hnotP (hef ▸ hfP)).elim
    · exact hcutP.2 e ⟨⟨s, hs⟩, hnotP⟩ ▸ he
  have htOutside (s : Bool) (hsP : o t s ∉ P) : o t s ∉ B := by
    intro hsB
    obtain ⟨v, hv⟩ := hcutP.1.1
    have hvs : v ≠ s := fun h => hsP (h ▸ hv)
    apply htU.2
    intro w
    cases s <;> cases v <;> cases w
    all_goals first | contradiction | exact mem_union_left _ hsB | exact mem_union_right _ hv
  intro x hx
  by_contra hxP
  have hdiff : B \ P ⊆ A := sdiff_subset.trans hB
  have hdproper : B \ P ⊂ A :=
    (Finset.ssubset_iff_of_subset hdiff).mpr
      ⟨r, hr, fun h => hrB (mem_sdiff.mp h).1⟩
  obtain ⟨e, _, he⟩ := hcuts (B \ P) ⟨x, mem_sdiff.mpr ⟨hx, hxP⟩⟩ hdproper
  obtain ⟨s, hs⟩ := he.1
  obtain ⟨hsB, hsP⟩ := mem_sdiff.mp hs
  have hef : e ≠ f := fun eq => hsP (eq ▸ hfP s)
  have het : e ≠ t := fun eq => (htOutside s (eq ▸ hsP)) (eq ▸ hsB)
  have heB : Inside o B e := by
    by_contra hn
    exact hef (hcutB.2 e ⟨⟨s, hsB⟩, hn⟩)
  have heP : ¬ Touch o P e := by
    intro htouch
    exact het (hcutP.2 e ⟨htouch, fun h => hsP (h s)⟩)
  exact he.2 (fun v => mem_sdiff.mpr ⟨heB v, fun hv => heP ⟨v, hv⟩⟩)

/-- García-Sánchez–O'Neill, Conjecture 3.9 (arXiv:2602.00404v1). -/
theorem conjecture_3_9 (S : AddSubmonoid ℕ) (hS : ((S : Set ℕ)ᶜ).Finite)
    {k j : ℕ} (hm : Multiplicity S (2 * k)) (hLower : k < j) (_hUpper : j < 2 * k)
    (hj : Length S j) : Length S (j - 1) := by
  classical
  obtain ⟨_, C, hcard, hC⟩ := hj
  have mem_residueFiber {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) {g : ℕ} :
      g ∈ residueFiber hS r ↔ SpecialGap S g ∧ g % k = r.val.val := by
    simp only [residueFiber, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Set.Finite.mem_toFinset (hs := hS)).mpr h.1.1, h⟩⟩
  have residueSlot_mem {S : AddSubmonoid ℕ} {k : ℕ} (hS : Numerical S) (r : ResidueLabel S k) (b : Bool) :
      residueSlot hS r b ∈ residueFiber hS r := by
    cases b
    · exact Finset.min'_mem _ _
    · exact Finset.max'_mem _ _
  have mem_internal (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      e ∈ internal o B ↔ Inside o B e := by
    classical simp [internal]
  have inside_mono (o : GapOwners S k C) {B C : Finset C} (hBC : B ⊆ C) {e : ResidueLabel S k}
      (he : Inside o B e) : Inside o C e := by
    exact fun s => hBC (he s)
  have cross_iff (o : GapOwners S k C) {B : Finset C} {e : ResidueLabel S k} :
      Cross o B e ↔ ∃ s : Bool, o e s ∈ B ∧ o e (!s) ∉ B := by
    classical
    constructor
    · rintro ⟨⟨s, hs⟩, hn⟩
      refine ⟨s, hs, fun ht => hn ?_⟩
      cases s <;> intro t <;> cases t <;> assumption
    · rintro ⟨s, hs, hn⟩
      exact ⟨⟨s, hs⟩, fun h => hn (h (!s))⟩
  have hk : 0 < k := by
    have := hm.1
    omega
  have hsize : Fintype.card (ResidueLabel S k) < Fintype.card C := by
    rw [Fintype.card_coe, hcard]
    have hlabels : Fintype.card (ResidueLabel S k) ≤ k := by
      simpa using Fintype.card_le_of_injective
        (fun r : ResidueLabel S k => r.val) Subtype.val_injective
    exact hlabels.trans_lt hLower
  obtain ⟨hold, hcover, hprivate⟩ := decomposition_specialGap_cover hS C hC
  let gap := residueSlot (k := k) hS
  have gaps_covered (e : ResidueLabel S k) (s : Bool) : ∃ i : C, gap e s ∉ i.val :=
    hcover _ ((mem_residueFiber hS e).mp (residueSlot_mem hS e s)).1

  -- Minimize incidence deficiency over choices of old factors omitting the actual gaps.
  obtain ⟨o, ho, A, hA, hcount, hinc, hclosed, hcuts, hminimal⟩ :=
    exists_closed_owners hS gaps_covered hsize
  obtain ⟨r, hr⟩ := hA
  have local_exists (f : ResidueLabel S k) :=
    exists_local_replacement hS hm.2.1 hold (o f false) (o f true) (ho f false) (ho f true)
  let replacement (f : ResidueLabel S k) : AddSubmonoid ℕ := (local_exists f).choose
  have replacement_omits (f : ResidueLabel S k) (s : Bool) : gap f s ∉ replacement f := by
    cases s
    · exact (local_exists f).choose_spec.2.2.2.1
    · exact (local_exists f).choose_spec.2.2.2.2
  have omitted_by_owner (f : ResidueLabel S k) (n : ℕ) (hn : n ∉ replacement f) :
      n ∉ (o f false).val ∨ n ∉ (o f true).val := by
    by_cases hnLeft : n ∈ (o f false).val
    · exact Or.inr fun hnRight => hn ((local_exists f).choose_spec.1 ⟨hnLeft, hnRight⟩)
    · exact Or.inl hnLeft

  -- Minimize again among the whole tree and rooted sides that still cover the special gaps.
  let Allowed (B : Finset C) := B = A ∨
    B.Nonempty ∧ B ⊂ A ∧ r ∉ B ∧ ∃ f, UniqueCross (o := o) B f
  let Covers (B : Finset C) : Prop :=
    ∀ e s, (∃ i ∉ B, gap e s ∉ i.val) ∨ (∃ f, Inside o B f ∧ gap e s ∉ replacement f)
  have whole_covers : Covers A := by
    intro e s
    by_cases h : o e s ∈ A
    · exact Or.inr ⟨e, hclosed e ⟨s, h⟩, replacement_omits e s⟩
    · exact Or.inl ⟨o e s, h, ho e s⟩
  obtain ⟨P, ⟨hAllowed, hvalid⟩, hmin⟩ :=
    Set.exists_min_image {B | Allowed B ∧ Covers B} Finset.card (Set.toFinite _)
      ⟨A, Or.inl rfl, whole_covers⟩
  have hlen : (internal o P).card + 1 = P.card := by
    rcases hAllowed with h | ⟨hn, ht, _, f, hf⟩
    · simpa [h] using hcount
    · exact (cut_card hclosed ht hn (hminimal o ho) hinc hf).2
  have kept_private (i : C) (hi : i ∉ P) :
      ∃ n, n ∉ i.val ∧ (∀ l : C, l ≠ i → n ∈ l.val) ∧
        ∀ f, Inside o P f → n ∈ replacement f := by
    obtain ⟨n, _, hn, hothers⟩ := hprivate i
    refine ⟨n, hn, hothers, fun f hf => ?_⟩
    by_contra hmiss
    have owner_ne (b : Bool) : o f b ≠ i := fun eq => hi (eq ▸ hf b)
    exact (omitted_by_owner f n hmiss).elim
      (fun h => h (hothers _ (owner_ne false))) (fun h => h (hothers _ (owner_ne true)))
  have replacement_private (f : ResidueLabel S k) (hf : Inside o P f) :
      ∃ n, n ∉ replacement f ∧ (∀ i : C, i ∉ P → n ∈ i.val) ∧
        ∀ g, Inside o P g → g ≠ f → n ∈ replacement g := by
    have hfA : Inside o A f := by
      rcases hAllowed with h | ⟨_, h, _, _, _⟩
      · simpa [h] using hf
      · exact inside_mono o (Finset.ssubset_iff_subset_ne.mp h).1 hf
    obtain ⟨B, hBn, hB, hrB, hcut⟩ := exists_rooted_cut hr hclosed hcuts hcount hfA
    have hBP : B ⊂ P := by
      have hsub : B ⊆ P := by
        rcases hAllowed with h | ⟨_, hP, hrP, t, ht⟩
        · exact h ▸ (Finset.ssubset_iff_subset_ne.mp hB).1
        · exact subset_of_rooted_cuts hr hrB hrP (Finset.ssubset_iff_subset_ne.mp hB).1
            (Finset.ssubset_iff_subset_ne.mp hP).1 hBn hcuts hcut ht hf
      obtain ⟨s, _, ht⟩ := (cross_iff o).mp hcut.1
      exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨_, hf (!s), ht⟩
    have hBsub := (Finset.ssubset_iff_subset_ne.mp hBP).1
    obtain ⟨s, hs, ht⟩ := (cross_iff o).mp hcut.1
    have htight := (cut_card hclosed hB hBn (hminimal o ho) hinc hcut).1
    have hsupport := support_on_side hS ho hB hminimal hs ht htight
    have hother (g : ResidueLabel S k) (hg : g ≠ f) (hu : gap f s ∉ replacement g) : Inside o B g := by
      have htouch : Touch o B g := by
        rcases omitted_by_owner g (gap f s) hu with h | h
        · exact ⟨false, hsupport _ h⟩
        · exact ⟨true, hsupport _ h⟩
      by_contra hn
      exact hg (hcut.2 g ⟨htouch, hn⟩)
    have hn : ¬ ∃ g, Inside o B g ∧ gap f s ∉ replacement g := by
      rintro ⟨g, hg, hUg⟩
      have hvalidB : Covers B := by
        intro e t
        by_cases he : o e t ∈ B
        · by_cases hin : Inside o B e
          · exact Or.inr ⟨e, hin, replacement_omits e t⟩
          · have hef := hcut.2 e ⟨⟨t, he⟩, hin⟩
            subst e
            have hts : t = s := by
              by_contra hne
              have hts : t = !s := by cases t <;> cases s <;> simp_all
              exact ht (hts ▸ he)
            exact Or.inr ⟨g, hg, hts ▸ hUg⟩
        · exact Or.inl ⟨o e t, he, ho e t⟩
      have hlo := hmin B ⟨Or.inr ⟨hBn, hB, hrB, f, hcut⟩, hvalidB⟩
      exact (Nat.not_le_of_gt (card_lt_card hBP)) hlo

    refine ⟨gap f s, replacement_omits f s, ?_, ?_⟩
    · intro i hi
      by_contra h
      exact hi (hBsub (hsupport i h))
    · intro g _ hne
      by_contra hu
      exact hn ⟨g, hother g hne hu, hu⟩

  let kept := (univ : Finset C) \ P
  let added := internal o P
  let T : (kept ⊕ added) → AddSubmonoid ℕ :=
    Sum.elim (fun i => i.val.val) (fun f => replacement f.val)
  have hcontain : ∀ a, S ≤ T a := by
    rintro (i | f)
    · exact hold i.val
    · exact (le_inf (hold (o f.val false)) (hold (o f.val true))).trans
        (local_exists f.val).choose_spec.1
  have htypes : ∀ a, Numerical (T a) ∧ Irreducible (T a) := by
    rintro (i | f)
    · exact hC.1 i.val.val i.val.property
    · exact ⟨(local_exists f.val).choose_spec.2.1, (local_exists f.val).choose_spec.2.2.1⟩
  have hnewCover : ∀ n, SpecialGap S n → ∃ a, n ∉ T a := by
    intro n hn
    let e : ResidueLabel S k := ⟨⟨n % k, Nat.mod_lt _ hk⟩, n, hn, rfl⟩
    obtain ⟨s, hs⟩ := (mem_residueFiber_iff_slot hS hm.2.1 e).mp
      ((mem_residueFiber hS e).mpr ⟨hn, rfl⟩)
    rw [← hs]
    rcases hvalid e s with ⟨i, hi, hmiss⟩ | ⟨f, hf, hmiss⟩
    · exact ⟨Sum.inl ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩, hmiss⟩
    · exact ⟨Sum.inr ⟨f, (mem_internal o).mpr hf⟩, hmiss⟩
  have hnewEq := (intersection_eq_iff_covers hS T hcontain).mpr hnewCover
  have hnewIntersection (n : ℕ) : n ∈ S ↔ ∀ a, n ∈ T a := by
    exact (SetLike.ext_iff.mp hnewEq n).symm.trans AddSubmonoid.mem_iInf
  have hnewPrivate : ∀ a, ∃ n, n ∉ T a ∧ ∀ b, b ≠ a → n ∈ T b := by
    rintro (i | f)
    · obtain ⟨n, hn, hkeep, hnew⟩ := kept_private i.val (mem_sdiff.mp i.property).2
      refine ⟨n, hn, ?_⟩
      rintro (l | g) hne
      · exact hkeep l.val (fun eq => hne (congrArg Sum.inl (Subtype.ext eq)))
      · exact hnew g.val ((mem_internal o).mp g.property)
    · obtain ⟨n, hn, hkeep, hnew⟩ := replacement_private f.val ((mem_internal o).mp f.property)
      refine ⟨n, hn, ?_⟩
      rintro (i | g) hne
      · exact hkeep i.val (mem_sdiff.mp i.property).2
      · exact hnew g.val ((mem_internal o).mp g.property)
          (fun eq => hne (congrArg Sum.inr (Subtype.ext eq)))
  have htotal := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ, Fintype.card_coe, hcard, ← hlen] at htotal
  have hnewCount : Fintype.card (kept ⊕ added) = j - 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    change ((univ : Finset C) \ P).card + (internal o P).card = j - 1
    omega
  exact hnewCount ▸ length_of_indexed S T (by omega) htypes hnewIntersection hnewPrivate

end ResidueExchange

end D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
