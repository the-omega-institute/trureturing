/- GID: D5/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/StableDoubleCoset
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Uniform selections in involution-stable double cosets. -/

import D5.S3.FiniteGroups.GeneralizedCayley.DoubleCosetRows
import Mathlib.SetTheory.Cardinal.NatCard

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function D5.S3.FiniteGroups.GeneralizedCayley.Selection

variable {G : Type*} [Fintype G] [Group G] {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

def RowSelection (H : Subgroup G) (j : G → G) (D A : Set G) (b : ℕ) : Prop :=
  ∃ S ⊆ A, Stable j S ∧ ∀ x ∈ D, (S ∩ rightCoset H x).ncard = b

def restrictInvol (j : G → G) {A : Set G} (hs : Stable j A) (x : A) : A :=
  ⟨j x.1, (hs _).2 x.2⟩

omit [Fintype G] [Group G] in
lemma restrictInvol_involutive {j : G → G} (hj : Involutive j) {A : Set G} (hs : Stable j A) :
    Involutive (restrictInvol j hs) :=
  fun x => Subtype.ext (hj x.1)

omit [Fintype G] in
include ha hH in
lemma stable_double_admissible {x : G} (hd : D H (iota α x) = D H x) :
    Stable (iota α) (D H x \ omega α) := by
  intro z
  have hf y (hy : y ∈ D H x \ omega α) : iota α y ∈ D H x \ omega α := by
    refine ⟨hd ▸ iota_in_double ha hH hy.1, ?_⟩
    intro hw
    have he := omega_fixed ha hw
    rw [iota_involutive ha y] at he
    exact hy.2 (he.symm ▸ hw)
  exact ⟨fun hz => (iota_involutive ha z) ▸ hf _ hz, hf z⟩

omit [Fintype G] in
lemma rowIndex_mem_coset {D A : Set G} (hAD : A ⊆ D) (a : A) (x : D) :
    rowIndex H D ⟨a.1, hAD a.2⟩ = rowIndex H D x ↔ a.1 ∈ rightCoset H x.1 := by
  rw [Subtype.ext_iff]
  exact cosetIndex_eq_iff _ _

omit [Fintype G] in
def stable_cell_equiv {D A : Set G} (hAD : A ⊆ D) (j : G → G)
    (hj : Involutive j) (hA : Stable j A) (x y : D) :
    {a : A // rowIndex H D ⟨a.1, hAD a.2⟩ = rowIndex H D x ∧
      rowIndex H D ⟨(restrictInvol j hA a).1, hAD (restrictInvol j hA a).2⟩ = rowIndex H D y} ≃
      ↥(A ∩ (rightCoset H x.1 ∩ j '' rightCoset H y.1)) := by
  have himage (a : G) : a ∈ j '' rightCoset H y.1 ↔ j a ∈ rightCoset H y.1 := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      rwa [hj v]
    · intro hv
      exact ⟨j a, hv, hj a⟩
  refine ⟨fun a => ⟨a.1.1, a.1.2,
    (rowIndex_mem_coset hAD _ x).1 a.2.1,
    (himage _).2 ((rowIndex_mem_coset hAD _ y).1 a.2.2)⟩,
    fun a => ⟨⟨a.1, a.2.1⟩, (rowIndex_mem_coset hAD _ x).2 a.2.2.1,
      (rowIndex_mem_coset hAD _ y).2 ((himage _).1 a.2.2.2)⟩,
    fun _ => rfl, fun _ => rfl⟩

include ha hH in
theorem select_stable_coset {x : G} (hd : D H (iota α x) = D H x) (b : ℕ)
    (hb : ∀ y ∈ D H x, b ≤ (rightCoset H y \ omega α).ncard)
    (hp : b % 2 = 0 ∨ Nat.card (Rows H (D H x)) % 2 = 0 ∨
      ∃ y ∈ D H x, y ∈ Omega α) :
    RowSelection H (iota α) (D H x) (D H x \ omega α) b := by
  classical
  let D₀ := D H x
  let A := D₀ \ omega α
  let R := Rows H D₀
  let n := Nat.card R
  let c := (rightCoset H x ∩ leftCoset H x).ncard
  let Y := diagonalCell α H x
  have hx : x ∈ D₀ := DoubleCoset.mem_doubleCoset_self H H x
  let x₀ : D₀ := ⟨x,hx⟩
  have hn : n ≠ 0 := (Finite.card_pos_iff.mpr (⟨rowIndex H D₀ x₀⟩ : Nonempty R)).ne'
  let : NeZero n := ⟨hn⟩
  let e : R ≃ ZMod n := Classical.choice (Finite.card_eq.mp (by
    change n = Nat.card (ZMod n)
    rw [Nat.card_eq_fintype_card, ZMod.card]))
  let row₀ (a : A) := rowIndex H D₀ ⟨a.1, a.2.1⟩
  let row (a : A) := e (row₀ a)
  let stable := stable_double_admissible ha hH hd
  let j := restrictInvol (iota α) stable
  let hj := restrictInvol_involutive (iota_involutive ha) stable
  let k := restrictInvol (iota α) (diagonal_stable ha (H := H) x)
  let hk := restrictInvol_involutive (iota_involutive ha) (diagonal_stable ha (H := H) x)
  have hc : 0 < c := (Set.ncard_pos (s := rightCoset H x ∩ leftCoset H x)).mpr ⟨x, rightCoset_self H x, 1, H.one_mem, mul_one x⟩
  let rep (v : ZMod n) : D₀ := Classical.choose (rowIndex_surj H D₀ (e.symm v))
  have hrep (v : ZMod n) : rowIndex H D₀ (rep v) = e.symm v :=
    Classical.choose_spec (rowIndex_surj H D₀ (e.symm v))
  have hrow (a : A) (v : ZMod n) : row a = v ↔ a.1 ∈ rightCoset H (rep v).1 := by
    rw [← rowIndex_mem_coset (A := A) (D := D₀) (fun _ h => h.1) a (rep v)]
    change e (row₀ a) = v ↔ row₀ a = _
    rw [hrep]
    exact e.eq_symm_apply.symm
  let cell (v w : ZMod n) :
      Cell j row v w ≃ ↥((rightCoset H (rep v).1 ∩ iota α '' rightCoset H (rep w).1) \ omega α) := by
    let f := stable_cell_equiv (H := H) (A := A) (D := D₀) (fun _ h => h.1)
      (iota α) (iota_involutive ha) stable (rep v) (rep w)
    refine (Equiv.subtypeEquivRight fun a => ?_).trans (f.trans ?_)
    · rw [hrow a v, hrow (j a) w,
        ← rowIndex_mem_coset (A := A) (D := D₀) (fun _ h => h.1) a (rep v),
        ← rowIndex_mem_coset (A := A) (D := D₀) (fun _ h => h.1) (j a) (rep w)]
    · refine Equiv.subtypeEquivRight fun a => ?_
      change ((a ∈ D₀ ∧ a ∉ omega α) ∧ (a ∈ rightCoset H (rep v).1 ∧
        a ∈ iota α '' rightCoset H (rep w).1)) ↔ _
      refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
      exact coset_in_double (rep v).2 h.1.1
  let labels (v w : ZMod n) (hne : v ≠ w) : Cell j row v w ≃ Fin c :=
    (cell v w).trans (Classical.choice (Finite.card_eq.mp (by
      rw [Nat.card_coe_set_eq, Nat.card_fin]
      apply offdiag_cell_card ha hH x _ _ (rep v).2 (hd.symm ▸ (rep w).2)
      intro he
      apply hne
      have he' : rowIndex H D₀ (rep v) = rowIndex H D₀ (rep w) := Subtype.ext he
      rw [hrep, hrep] at he'
      exact e.symm.injective he')))
  let cellDiag (v : ZMod n) : Cell j row v v ≃ ↥(diagonalCell α H (rep v).1) := cell v v
  let diagonal (v : ZMod n) : Cell j row v v ≃ Y :=
    (cellDiag v).trans (Classical.choose (diagonal_equiv ha hH x _ (rep v).2)).symm
  have hdiag (v : ZMod n) (a : Cell j row v v) :
      diagonal v (reverseCell hj row v v a) = k (diagonal v a) := by
    let f := Classical.choose (diagonal_equiv ha hH x _ (rep v).2)
    let h := Classical.choose_spec (diagonal_equiv ha hH x _ (rep v).2)
    apply f.injective
    change f (f.symm (cellDiag v (reverseCell hj row v v a))) =
      f (k (f.symm (cellDiag v a)))
    simp only [Equiv.apply_symm_apply]
    apply Subtype.ext
    change iota α a.1.1 = (f (k (f.symm (cellDiag v a)))).1
    have he := (h (f.symm (cellDiag v a))).2
    change (f (k (f.symm (cellDiag v a)))).1 = _ at he
    have he' := congrArg (fun z : diagonalCell α H (rep v).1 => iota α z.1)
      (f.apply_symm_apply (cellDiag v a))
    exact (he.trans he').symm
  have hbc : b ≤ (n - 1) * c + Nat.card Y := by
    let f := rowEquiv hj row c labels diagonal (e (rowIndex H D₀ x₀))
    have he : Nat.card {a : A // row a = e (rowIndex H D₀ x₀)} =
        (rightCoset H x \ omega α).ncard := by
      rw [← Nat.card_coe_set_eq]
      apply Nat.card_congr
      have hh (a : A) : row a = e (rowIndex H D₀ x₀) ↔ a.1 ∈ rightCoset H x := by
        rw [e.injective.eq_iff]
        exact rowIndex_mem_coset (fun _ h => h.1) a x₀
      exact ⟨fun a => ⟨a.1.1, (hh _).1 a.2, a.1.2.2⟩,
        fun a => ⟨⟨a.1, coset_in_double hx a.2.1, a.2.2⟩, (hh _).2 a.2.1⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← card_slot n c, ← Nat.card_congr f, he]
    exact hb x hx
  have hpc : b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, k y = y := by
    rcases hp with he | he | ⟨y, hy, hyo⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · right; right
      have hf := fixed_iff.mpr hyo.1
      have hyc : y ∈ diagonalCell α H y :=
        ⟨⟨rightCoset_self H y, y, rightCoset_self H y, hf⟩, hyo.2⟩
      obtain ⟨f, h⟩ := diagonal_equiv ha hH x y hy
      let z : Y := f.symm ⟨y, hyc⟩
      refine ⟨z, f.injective (Subtype.ext ?_)⟩
      change (f (k z)).1 = (f z).1
      have he' : (f (k z)).1 = iota α (f z).1 := (h z).2
      rw [he']
      have he : (f z).1 = y := congrArg Subtype.val (f.apply_symm_apply ⟨y, hyc⟩)
      rw [he, hf]
  obtain ⟨S, hS, hcnt⟩ := select_stable_block hj row c labels diagonal hc hdiag hk b hbc hpc
  refine ⟨Subtype.val '' S, fun _ hz => ?_, ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := hz
    exact a.2
  · intro z
    constructor
    · rintro ⟨a, haS, hea⟩
      exact ⟨j a, (hS a).2 haS, by change iota α a.1 = z; rw [hea, iota_involutive ha z]⟩
    · rintro ⟨a, haS, rfl⟩
      exact ⟨j a, (hS a).2 haS, rfl⟩
  · intro y hy
    let v := e (rowIndex H D₀ ⟨y, hy⟩)
    have hcy (a : A) : row a = v ↔ a.1 ∈ rightCoset H y := by
      change e (row₀ a) = e (rowIndex H D₀ ⟨y, hy⟩) ↔ _
      rw [e.injective.eq_iff]
      exact rowIndex_mem_coset (fun _ h => h.1) a ⟨y, hy⟩
    have he : Subtype.val '' S ∩ rightCoset H y =
        Subtype.val '' (S ∩ {a | row a = v}) := by
      ext z
      constructor
      · rintro ⟨⟨a, haS, rfl⟩, haz⟩
        exact ⟨a, ⟨haS, (hcy a).2 haz⟩, rfl⟩
      · rintro ⟨a, ⟨haS, haV⟩, rfl⟩
        exact ⟨⟨a, haS, rfl⟩, (hcy a).1 haV⟩
    rw [he, Subtype.val_injective.injOn.ncard_image, hcnt]

end D5.S3.FiniteGroups.GeneralizedCayley
