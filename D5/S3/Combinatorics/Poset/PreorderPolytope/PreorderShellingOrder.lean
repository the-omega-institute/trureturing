/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/PreorderShellingOrder
   mirror-E: none(waiver:symbolic-finite-preorder-proof)
   anchors: []
   utility: none
   digest: Encode all maximal chains by feasible words and prove the endpoint exchange. -/

import D5.S3.Combinatorics.Poset.EhrhartZeta.MatrixEhrhartZeta
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Find
import Mathlib.Order.PiLex
import Mathlib.Order.Zorn

/-!
# The order complex of preorder lattice points

The vertices are the coordinatewise ordered lattice points of the preorder polytope.
Feasible words encode all maximal chains by their prefix contents. Tight ideals
give the unit-step augmentation and the endpoint exchange used in the shelling.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreorderShelling

open MatrixEhrhartZeta (IsIdeal Point)

/-- The lattice points of the preorder polytope, ordered coordinatewise. -/
abbrev Vertex (E : Type*) [Fintype E] [Preorder E] :=
  {a : E → ℕ // MatrixEhrhartZeta.Point 1 a}

section Exchange

variable {E : Type*} [Fintype E] [Preorder E]

def rank (a : E → ℕ) : ℕ := ∑ e : E, a e

private def Tight (a : E → ℕ) (I : Finset E) : Prop :=
  IsIdeal I ∧ (∑ e ∈ I, a e) = I.card

/-- Endpoint blocks are ordered by decreasing coordinate lexicographic order. -/
def EarlierEndpoint (index : E ≃ Fin (Fintype.card E)) (b a : E → ℕ) : Prop :=
  Pi.Lex (fun i j => index i < index j) (fun m n : ℕ => m < n) a b

private theorem point_of_le {a b : E → ℕ} (ha : Point 1 a) (hba : ∀ e, b e ≤ a e) :
    Point 1 b := by
  intro I hI
  calc
    (∑ e ∈ I, b e) ≤ ∑ e ∈ I, a e := Finset.sum_le_sum (fun e _ => hba e)
    _ ≤ 1 * I.card := ha I hI

private theorem univ_isIdeal : IsIdeal (Finset.univ : Finset E) := by
  intro _ _ _ _
  exact Finset.mem_univ _

private theorem rank_le_card {a : E → ℕ} (ha : Point 1 a) : rank a ≤ Fintype.card E := by
  simpa only [rank, one_mul, Finset.card_univ] using ha Finset.univ univ_isIdeal

variable [DecidableEq E]

private def unit (x : E) (e : E) : ℕ := if e = x then 1 else 0

private theorem unit_self (x : E) : unit x x = 1 := by
  simp [unit]

def transfer (a : E → ℕ) (x y : E) (e : E) : ℕ := a e - unit y e + unit x e

private theorem sum_unit (I : Finset E) (x : E) :
    (∑ e ∈ I, unit x e) = if x ∈ I then 1 else 0 := by
  calc
    (∑ e ∈ I, unit x e) = if x ∈ I then unit x x else 0 :=
      Finset.sum_eq_ite x (fun e _ he => by simp [unit, he])
    _ = _ := by simp [unit]

private theorem tight_union_inter {a : E → ℕ} {I J : Finset E}
    (ha : Point 1 a) (hI : Tight a I) (hJ : Tight a J) :
    Tight a (I ∪ J) ∧ Tight a (I ∩ J) := by
  have hUnion : IsIdeal (I ∪ J) := by
    intro u v huv hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union.mpr (Or.inl (hI.1 huv hv))
    · exact Finset.mem_union.mpr (Or.inr (hJ.1 huv hv))
  have hInter : IsIdeal (I ∩ J) := by
    intro u v huv hv
    obtain ⟨hvI, hvJ⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨hI.1 huv hvI, hJ.1 huv hvJ⟩
  have hUnion_le := ha (I ∪ J) hUnion
  have hInter_le := ha (I ∩ J) hInter
  simp only [one_mul] at hUnion_le hInter_le
  have hsum := Finset.sum_union_inter (s₁ := I) (s₂ := J) (f := a)
  rw [hI.2, hJ.2] at hsum
  have hcard := Finset.card_union_add_card_inter I J
  exact ⟨⟨hUnion, by omega⟩, ⟨hInter, by omega⟩⟩

private noncomputable def tightFamily (a : E → ℕ) (p : Finset E → Prop) :
    Finset (Finset E) := by
  classical
  exact Finset.univ.powerset.filter (fun I => Tight a I ∧ p I)

private theorem mem_tightFamily {a : E → ℕ} {p : Finset E → Prop} {I : Finset E} :
    I ∈ tightFamily a p ↔ Tight a I ∧ p I := by
  classical
  simp [tightFamily, Finset.mem_powerset, Finset.subset_univ]

private theorem exists_greatest_tight {a : E → ℕ} (ha : Point 1 a) :
    ∃ T : Finset E, Tight a T ∧ ∀ I : Finset E, Tight a I → I ⊆ T := by
  have hEmpty : Tight a (∅ : Finset E) := by
    refine ⟨?_, by simp⟩
    intro _ _ _ hv
    exact False.elim (by simpa using hv)
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (tightFamily a (fun _ => True)) Finset.card
    ⟨∅, mem_tightFamily.mpr ⟨hEmpty, trivial⟩⟩
  have hTight := (mem_tightFamily.mp hT).1
  refine ⟨T, hTight, ?_⟩
  intro I hI
  have hUnion : T ∪ I ∈ tightFamily a (fun _ => True) :=
    mem_tightFamily.mpr ⟨(tight_union_inter ha hTight hI).1, trivial⟩
  have heq : T = T ∪ I :=
    Finset.eq_of_subset_of_card_le
      (fun _ he => Finset.mem_union.mpr (Or.inl he)) (hmax _ hUnion)
  intro e he
  rw [heq]
  exact Finset.mem_union.mpr (Or.inr he)

private theorem exists_feasible_increase {a : E → ℕ} (ha : Point 1 a)
    (hsmall : rank a < Fintype.card E) :
    ∃ x : E, Point 1 (fun e => a e + unit x e) := by
  obtain ⟨T, hT, hcontains⟩ := exists_greatest_tight ha
  have hsub : T ⊆ (Finset.univ : Finset E) := Finset.subset_univ T
  have hcard_le : T.card ≤ (Finset.univ : Finset E).card := Finset.card_le_card hsub
  have hne : T.card ≠ (Finset.univ : Finset E).card := by
    intro heq
    have hfull := Finset.eq_of_subset_of_card_le hsub heq.ge
    rw [hfull] at hT
    have hrank : rank a = Fintype.card E := by
      simpa only [rank, Finset.card_univ] using hT.2
    exact (ne_of_lt hsmall) hrank
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_ne hcard_le hne)
  refine ⟨x, ?_⟩
  intro I hI
  have hbound : (∑ e ∈ I, a e) ≤ I.card := by simpa only [one_mul] using ha I hI
  change (∑ e ∈ I, (a e + unit x e)) ≤ 1 * I.card
  rw [Finset.sum_add_distrib, sum_unit, one_mul]
  by_cases hxI : x ∈ I
  · have hneI : (∑ e ∈ I, a e) ≠ I.card :=
      fun heq => hx (hcontains I ⟨hI, heq⟩ hxI)
    rw [if_pos hxI]
    omega
  · simpa only [if_neg hxI, add_zero] using hbound

private theorem exists_least_tight_through {a : E → ℕ} (ha : Point 1 a)
    (hrank : rank a = Fintype.card E) (x : E) :
    ∃ T : Finset E, Tight a T ∧ x ∈ T ∧
      ∀ I : Finset E, Tight a I → x ∈ I → T ⊆ I := by
  have hFull : Tight a (Finset.univ : Finset E) :=
    ⟨univ_isIdeal, by simpa only [rank, Finset.card_univ] using hrank⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (tightFamily a (fun I => x ∈ I)) Finset.card
    ⟨Finset.univ, mem_tightFamily.mpr ⟨hFull, Finset.mem_univ x⟩⟩
  obtain ⟨hTight, hxT⟩ := mem_tightFamily.mp hT
  refine ⟨T, hTight, hxT, ?_⟩
  intro I hI hxI
  have hInter : T ∩ I ∈ tightFamily a (fun J => x ∈ J) :=
    mem_tightFamily.mpr
      ⟨(tight_union_inter ha hTight hI).2, Finset.mem_inter.mpr ⟨hxT, hxI⟩⟩
  have heq : T ∩ I = T :=
    Finset.eq_of_subset_of_card_le
      (fun _ he => (Finset.mem_inter.mp he).1) (hmin _ hInter)
  intro e he
  have he' : e ∈ T ∩ I := by simpa only [heq] using he
  exact (Finset.mem_inter.mp he').2

/-- Summing a transfer restores the original sum after accounting for the two units. -/
private theorem sum_transfer (a : E → ℕ) (x y : E) (hy : 0 < a y) (I : Finset E) :
    (∑ e ∈ I, transfer a x y e) + (if y ∈ I then 1 else 0) =
      (∑ e ∈ I, a e) + (if x ∈ I then 1 else 0) := by
  calc
    _ = ∑ e ∈ I, (transfer a x y e + unit y e) := by
      rw [Finset.sum_add_distrib, sum_unit]
    _ = ∑ e ∈ I, (a e + unit x e) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e = y
      · subst e
        simp only [transfer, unit_self]
        omega
      · simp [transfer, unit, he]
    _ = _ := by rw [Finset.sum_add_distrib, sum_unit]

private theorem point_transfer {a : E → ℕ} {x y : E} (ha : Point 1 a) (hy : 0 < a y)
    (hblocks : ∀ I : Finset E, Tight a I → x ∈ I → y ∈ I) :
    Point 1 (transfer a x y) := by
  intro I hI
  have hbound : (∑ e ∈ I, a e) ≤ I.card := by simpa only [one_mul] using ha I hI
  have hsum := sum_transfer a x y hy I
  change (∑ e ∈ I, transfer a x y e) ≤ 1 * I.card
  rw [one_mul]
  by_cases hxI : x ∈ I
  · by_cases hyI : y ∈ I
    · rw [if_pos hxI, if_pos hyI] at hsum
      omega
    · have hne : (∑ e ∈ I, a e) ≠ I.card := fun heq => hyI (hblocks I ⟨hI, heq⟩ hxI)
      rw [if_pos hxI, if_neg hyI] at hsum
      omega
  · rw [if_neg hxI] at hsum
    omega

/-- Keep the recipient fixed at the first coordinate where the earlier endpoint gains. -/
theorem exchange_at_first_difference (index : E ≃ Fin (Fintype.card E))
    {a b : E → ℕ} (ha : Point 1 a) (hb : Point 1 b) (hRank : rank a = Fintype.card E)
    {x : E} (hbefore : ∀ e, index e < index x → a e = b e) (hx : a x < b x) :
    ∃ y, index x < index y ∧ b y < a y ∧
      Point 1 (transfer a x y) ∧ EarlierEndpoint index (transfer a x y) a := by
  obtain ⟨T, hT, hxT, hleast⟩ := exists_least_tight_through ha hRank x
  have hdonor : ∃ y ∈ T, b y < a y := by
    by_contra h
    have hle : ∀ e ∈ T, a e ≤ b e := by
      intro e he
      exact le_of_not_gt (fun hlt => h ⟨e, he, hlt⟩)
    have hsum := Finset.sum_lt_sum hle ⟨x, hxT, hx⟩
    have hbT : (∑ e ∈ T, b e) ≤ T.card := by simpa only [one_mul] using hb T hT.1
    exact (not_lt_of_ge (hbT.trans_eq hT.2.symm)) hsum
  obtain ⟨y, hyT, hy⟩ := hdonor
  have hxy : index x < index y := by
    by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hyx | hyx
    · exact (ne_of_lt hy) (hbefore y hyx).symm
    · have heq : y = x := index.injective hyx
      subst y
      exact lt_asymm hx hy
  have hxyne : x ≠ y := fun heq => by simpa [heq] using hxy
  refine ⟨y, hxy, hy, point_transfer ha (lt_of_le_of_lt (Nat.zero_le _) hy)
    (fun I hI hxI => hleast I hI hxI hyT), ?_⟩
  refine ⟨x, ?_, ?_⟩
  · intro e he
    have hex : e ≠ x := fun heq => by simpa [heq] using he
    have hey : e ≠ y := fun heq => by simpa [heq] using lt_trans he hxy
    simp [transfer, unit, hex, hey]
  · change a x < transfer a x y x
    have hunit : unit y x = 0 := by simp [unit, hxyne]
    simpa only [transfer, hunit, unit_self, Nat.sub_zero] using Nat.lt_succ_self (a x)

end Exchange

section Words

variable {E : Type*} [DecidableEq E]

def content (w : List E) : E → ℕ := fun e => w.count e

def prefixContent (w : List E) (k : ℕ) : E → ℕ := content (w.take k)

theorem content_append (p q : List E) :
    content (p ++ q) = content p + content q := by
  funext e
  exact List.count_append

theorem content_take_add_drop (w : List E) (k : ℕ) :
    content w = prefixContent w k + content (w.drop k) := by
  simpa only [prefixContent, List.take_append_drop] using content_append (w.take k) (w.drop k)

theorem prefixContent_le_content (w : List E) (k : ℕ) (e : E) :
    prefixContent w k e ≤ content w e := by
  rw [content_take_add_drop w k]
  exact Nat.le_add_right _ _

private theorem content_snoc (w : List E) (x : E) :
    content (w ++ [x]) = fun e => content w e + unit x e := by
  funext e
  by_cases h : e = x
  · subst e
    simp [content, unit, List.count_append, List.count_singleton]
  · simp [content, unit, List.count_append, List.count_singleton, h, Ne.symm h]

theorem content_replace_last (p : List E) (x y : E) :
    content (p ++ [x]) = transfer (content (p ++ [y])) x y := by
  funext e
  simp only [content_snoc, transfer, Nat.add_sub_cancel]

/-- A word lists one unit step per rank and has a feasible endpoint. -/
abbrev Word (E : Type*) [DecidableEq E] [Fintype E] [Preorder E] :=
  {w : List E // w.length = Fintype.card E ∧ MatrixEhrhartZeta.Point 1 (content w)}

variable [Fintype E] [Preorder E]

theorem rank_content (s : List E) : rank (content s) = s.length := by
  simpa only [rank, content, Multiset.coe_count, Multiset.coe_card] using
    (Multiset.sum_count_eq_card (s := (Finset.univ : Finset E)) (m := (s : Multiset E))
      (fun e _ => Finset.mem_univ e))

def «prefix» (v : Word E) (k : Fin (Fintype.card E + 1)) : Vertex E :=
  ⟨prefixContent v.val k.val, fun I hI =>
    (Finset.sum_le_sum fun e _ => prefixContent_le_content v.val k.val e).trans
      (v.property.2 I hI)⟩

theorem prefixContent_full (v : Word E) :
    prefixContent v.val (Fintype.card E) = content v.val := by
  unfold prefixContent
  rw [List.take_of_length_le v.property.1.le]

@[simp] private theorem prefix_rank (v : Word E) (k : Fin (Fintype.card E + 1)) :
    rank («prefix» v k).val = k.val := by
  have hk : k.val ≤ v.val.length := by
    rw [v.property.1]
    exact Nat.lt_succ_iff.mp k.isLt
  change rank (content (v.val.take k.val)) = k.val
  rw [rank_content, List.length_take_of_le hk]

private theorem prefix_index_eq {u v : Word E} {j k : Fin (Fintype.card E + 1)}
    (h : «prefix» u j = «prefix» v k) : j = k := by
  apply Fin.ext
  simpa only [prefix_rank] using congrArg (fun z : Vertex E => rank z.val) h

def facet (v : Word E) : Finset (Vertex E) := Finset.univ.image («prefix» v)

theorem mem_facet_iff {v : Word E} {z : Vertex E} :
    z ∈ facet v ↔ ∃ k, «prefix» v k = z := by
  simp [facet]

theorem prefix_mem_facet_iff (u v : Word E) (k : Fin (Fintype.card E + 1)) :
    «prefix» v k ∈ facet u ↔ «prefix» u k = «prefix» v k := by
  rw [mem_facet_iff]
  constructor
  · rintro ⟨j, hj⟩
    have := prefix_index_eq hj
    subst j
    exact hj
  · exact fun h => ⟨k, h⟩

theorem facet_inter_eq_erase (w v : Word E) (k : Fin (Fintype.card E + 1))
    (hne : «prefix» w k ≠ «prefix» v k)
    (heq : ∀ j, j ≠ k → «prefix» w j = «prefix» v j) :
    facet w ∩ facet v = (facet v).erase («prefix» v k) := by
  ext z
  by_cases hz : z ∈ facet v
  · obtain ⟨j, rfl⟩ := mem_facet_iff.mp hz
    rw [Finset.mem_inter, Finset.mem_erase, prefix_mem_facet_iff]
    simp only [hz, and_true]
    constructor
    · intro h hvertex
      have := prefix_index_eq hvertex
      subst j
      exact hne h
    · intro h
      exact heq j (fun hj => h (congrArg («prefix» v) hj))
  · simp only [Finset.mem_inter, Finset.mem_erase, hz, and_false]

end Words

noncomputable section

variable {E : Type*} [Fintype E] [Preorder E]

local notation "V" => Vertex E
local notation "n" => Fintype.card E

def zeroVertex : V :=
  ⟨fun _ => 0, fun I _ => by simp⟩

private theorem zeroVertex_le (a : V) : zeroVertex ≤ a :=
  fun e => Nat.zero_le (a.val e)

@[instance_reducible]
def vertexFintype : Fintype V := by
  classical
  let f (a : V) (e : E) : Fin (n + 1) := by
    have he : a.val e ≤ rank a.val :=
      Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    exact ⟨a.val e, Nat.lt_succ_of_le (he.trans (rank_le_card a.property))⟩
  apply Fintype.ofInjective f
  intro a b hab
  exact Subtype.ext (funext fun e => congrArg Fin.val (congrFun hab e))

private theorem exists_coord_lt {a b : V} (hab : a < b) : ∃ e, a.val e < b.val e := by
  classical
  by_contra h
  apply not_le_of_gt hab
  change ∀ e, b.val e ≤ a.val e
  exact fun e => le_of_not_gt fun he => h ⟨e, he⟩

private theorem rank_lt_of_lt {a b : V} (hab : a < b) : rank a.val < rank b.val := by
  obtain ⟨e, he⟩ := exists_coord_lt hab
  have hle : ∀ i, a.val i ≤ b.val i := hab.le
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨e, Finset.mem_univ e, he⟩

private theorem le_of_comparable_of_rank_le {a b : V} (hc : a ≤ b ∨ b ≤ a)
    (hr : rank a.val ≤ rank b.val) : a ≤ b := by
  rcases hc with hab | hba
  · exact hab
  · by_contra hab
    exact (not_lt_of_ge hr) (rank_lt_of_lt (lt_of_le_not_ge hba hab))

private theorem eq_of_comparable_of_rank_eq {a b : V} (hc : a ≤ b ∨ b ≤ a)
    (hr : rank a.val = rank b.val) : a = b :=
  le_antisymm (le_of_comparable_of_rank_le hc hr.le)
    (le_of_comparable_of_rank_le hc.symm hr.ge)

/-- The order complex with Mathlib's nonempty-face convention. Its faces are
the nonempty finite chains in the coordinatewise `Point 1` order. -/
def orderComplex : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set V)}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hsub ht => ⟨ht, hs.2.mono hsub⟩⟩
  singleton_mem a := ⟨Finset.singleton_nonempty a, by
    rw [Finset.coe_singleton]
    exact IsChain.singleton⟩

variable [DecidableEq E]

/-- A flag through a vertex below full rank contains a feasible unit step above it. -/
private theorem flag_has_unit_step (C : Flag V) {a : V} (ha : a ∈ C)
    (hr : rank a.val < n) :
    ∃ x : E, ∃ b : V, b ∈ C ∧ b.val = fun e => a.val e + unit x e := by
  classical
  by_cases hAbove : ∃ b : V, b ∈ C ∧ a < b
  · let atRank (k : ℕ) := ∃ b : V, b ∈ C ∧ a < b ∧ rank b.val = k
    have hex : ∃ k, atRank k := by
      obtain ⟨b, hb, hab⟩ := hAbove
      exact ⟨rank b.val, b, hb, hab, rfl⟩
    obtain ⟨b, hb, hab, hrb⟩ : atRank (Nat.find hex) := Nat.find_spec hex
    obtain ⟨x, hx⟩ := exists_coord_lt hab
    have hab' : ∀ e, a.val e ≤ b.val e := hab.le
    have hstep : ∀ e, a.val e + unit x e ≤ b.val e := by
      intro e
      by_cases he : e = x
      · subst e
        simpa [unit] using (Nat.succ_le_of_lt hx)
      · simpa [unit, he] using hab' e
    let c : V := ⟨fun e => a.val e + unit x e, point_of_le b.property hstep⟩
    have hac : a ≤ c := fun e => Nat.le_add_right _ _
    have hcb : c ≤ b := hstep
    refine ⟨x, c, (Flag.mem_iff_forall_le_or_ge (s := C)).mpr ?_, rfl⟩
    intro d hd
    by_cases hda : d ≤ a
    · exact Or.inr (hda.trans hac)
    · have had : a < d := lt_of_le_not_ge ((C.le_or_le ha hd).resolve_right hda) hda
      have hbd : rank b.val ≤ rank d.val :=
        hrb.le.trans (Nat.find_min' hex (show atRank (rank d.val) from ⟨d, hd, had, rfl⟩))
      exact Or.inl (hcb.trans (le_of_comparable_of_rank_le (C.le_or_le hb hd) hbd))
  · obtain ⟨x, hx⟩ := exists_feasible_increase a.property hr
    let c : V := ⟨fun e => a.val e + unit x e, hx⟩
    have hac : a ≤ c := fun e => Nat.le_add_right _ _
    refine ⟨x, c, (Flag.mem_iff_forall_le_or_ge (s := C)).mpr ?_, rfl⟩
    intro d hd
    have hda : d ≤ a := by
      by_contra h
      exact hAbove ⟨d, hd, lt_of_le_not_ge ((C.le_or_le ha hd).resolve_right h) h⟩
    exact Or.inr (hda.trans hac)

private theorem flag_prefixes (C : Flag V) (k : ℕ) (hk : k ≤ n) :
    ∃ w : List E, w.length = k ∧
      ∀ j ≤ k, ∃ a : V, a ∈ C ∧ a.val = prefixContent w j := by
  induction k with
  | zero =>
      refine ⟨[], rfl, ?_⟩
      intro j hj
      have hz : zeroVertex ∈ C :=
        Flag.mem_iff_forall_le_or_ge.mpr (fun {_} _ => Or.inl (zeroVertex_le _))
      have hj' : j = 0 := by omega
      subst j
      exact ⟨zeroVertex, hz, by funext e; simp [zeroVertex, prefixContent, content]⟩
  | succ k ih =>
      obtain ⟨w, hw, hprefixes⟩ := ih ((Nat.le_succ k).trans hk)
      obtain ⟨a, ha, haVal⟩ := hprefixes k le_rfl
      have hfull : prefixContent w k = content w := by
        unfold prefixContent
        rw [← hw, List.take_length]
      have haRank : rank a.val = k := by
        rw [haVal, hfull, rank_content, hw]
      have hbelow : rank a.val < n := by
        rw [haRank]
        exact hk
      obtain ⟨x, b, hb, hbVal⟩ := flag_has_unit_step C ha hbelow
      have hlen : (w ++ [x]).length = k + 1 := by simp [hw]
      refine ⟨w ++ [x], hlen, ?_⟩
      intro j hj
      by_cases hjk : j ≤ k
      · obtain ⟨d, hd, hdVal⟩ := hprefixes j hjk
        refine ⟨d, hd, ?_⟩
        have hjw : j ≤ w.length := hjk.trans_eq hw.symm
        simpa only [prefixContent, List.take_append_of_le_length hjw] using hdVal
      · have hj' : j = k + 1 := by omega
        subst j
        have htake : prefixContent (w ++ [x]) (k + 1) = content (w ++ [x]) := by
          unfold prefixContent
          rw [← hlen, List.take_length]
        exact ⟨b, hb, by rw [hbVal, haVal, hfull, htake, content_snoc]⟩

private theorem prefix_mono (w : Word E) : Monotone («prefix» w) := by
  intro j k hj e
  have hpre : w.val.take j.val <+: w.val.take k.val :=
    List.take_isPrefix_take.mpr (Or.inl hj)
  change (w.val.take j.val).count e ≤ (w.val.take k.val).count e
  rw [List.prefix_append_drop hpre, List.count_append]
  exact Nat.le_add_right _ _

private theorem prefix_mem (w : Word E) (k : Fin (n + 1)) : «prefix» w k ∈ facet w :=
  mem_facet_iff.mpr ⟨k, rfl⟩

private theorem facet_isChain (w : Word E) : IsChain (· ≤ ·) (facet w : Set V) := by
  have hr : (facet w : Set V) = Set.range («prefix» w) := by
    ext a
    exact mem_facet_iff
  rw [hr]
  exact (prefix_mono w).isChain_range

/-- The prefix vertices form a maximal chain since they already occupy every rank. -/
private theorem facet_isMaxChain (w : Word E) : IsMaxChain (· ≤ ·) (facet w : Set V) := by
  refine ⟨facet_isChain w, fun {_} hs hsub => hsub.antisymm ?_⟩
  intro a ha
  let k : Fin (n + 1) := ⟨rank a.val, Nat.lt_succ_of_le (rank_le_card a.property)⟩
  have hk : «prefix» w k ∈ (facet w : Set V) := prefix_mem w k
  have heq : a = «prefix» w k :=
    eq_of_comparable_of_rank_eq (hs.total ha (hsub hk))
      (prefix_rank w k).symm
  exact heq.symm ▸ hk

/-- Every maximal chain is the entire prefix facet of a feasible word. -/
private theorem flag_eq_facet (C : Flag V) : ∃ w : Word E, (C : Set V) = (facet w : Set V) := by
  obtain ⟨w, hlen, hprefixes⟩ := flag_prefixes C n le_rfl
  obtain ⟨a, _, ha⟩ := hprefixes n le_rfl
  have haVal : a.val = content w := by
    simpa only [prefixContent, ← hlen, List.take_length] using ha
  let v : Word E := ⟨w, hlen, haVal ▸ a.property⟩
  refine ⟨v, ((facet_isMaxChain v).2 C.chain_le ?_).symm⟩
  intro b hb
  obtain ⟨k, rfl⟩ := mem_facet_iff.mp (show b ∈ facet v from hb)
  obtain ⟨d, hd, hdVal⟩ := hprefixes k.val (Nat.lt_succ_iff.mp k.isLt)
  have hdEq : d = «prefix» v k := Subtype.ext hdVal
  exact hdEq ▸ hd

/-- The maximal chains are exactly the sets of prefix vertices of feasible words. -/
theorem isMaxChain_iff_exists_word (C : Set V) :
    IsMaxChain (· ≤ ·) C ↔ ∃ w : Word E, (facet w : Set V) = C := by
  constructor
  · intro hC
    obtain ⟨w, hw⟩ := flag_eq_facet (Flag.ofIsMaxChain C hC)
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    exact facet_isMaxChain w

private theorem list_eq_of_prefixContent_eq {u v : List E} (hlen : u.length = v.length)
    (h : ∀ j ≤ u.length, prefixContent u j = prefixContent v j) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons y v => simp at hlen
  | cons x u ih =>
      cases v with
      | nil => simp at hlen
      | cons y v =>
          have hxy : x = y := by
            by_contra hne
            have hfirst := congrFun (h 1 (by simp)) x
            change content [x] x = content [y] x at hfirst
            simp [content, List.count_singleton, hne, Ne.symm hne] at hfirst
          subst y
          have huv : u = v := by
            apply ih (by simpa using hlen)
            intro j hj
            funext e
            have he := congrFun (h (j + 1) (by simpa using hj)) e
            change content ([x] ++ u.take j) e = content ([x] ++ v.take j) e at he
            simp only [content, List.count_append] at he
            exact Nat.add_left_cancel he
          exact congrArg (List.cons x) huv

/-- Two feasible words with the same set of prefix vertices agree at every letter. -/
private theorem facet_injective : Function.Injective (facet (E := E)) := by
  intro u v huv
  apply Subtype.ext
  apply list_eq_of_prefixContent_eq (u.property.1.trans v.property.1.symm)
  intro j hj
  let k : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le (hj.trans_eq u.property.1)⟩
  have hm : «prefix» v k ∈ facet u := huv.symm ▸ prefix_mem v k
  exact congrArg Subtype.val ((prefix_mem_facet_iff u v k).mp hm)

theorem card_facet (w : Word E) : (facet w).card = n + 1 := by
  have hinj : Function.Injective («prefix» w) := by
    intro j k h
    apply Fin.ext
    simpa only [prefix_rank] using congrArg (fun a : V => rank a.val) h
  change (Finset.univ.image («prefix» w)).card = n + 1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A facet is an inclusion-maximal face of an abstract simplicial complex. -/
def Facet {α : Type*} (K : AbstractSimplicialComplex α) :=
  {s : Finset α // s ∈ K ∧ ∀ ⦃t : Finset α⦄, t ∈ K → s ⊆ t → s = t}

private def wordFacet (w : Word E) : Facet (orderComplex (E := E)) := by
  refine ⟨facet w, ⟨?_, ?_⟩⟩
  · exact ⟨⟨«prefix» w ⟨0, Nat.zero_lt_succ _⟩, prefix_mem _ _⟩, facet_isChain w⟩
  · intro t ht hsub
    have ht' : t.Nonempty ∧ IsChain (· ≤ ·) (t : Set V) := ht
    exact Finset.coe_injective ((facet_isMaxChain w).2 ht'.2 hsub)

/-- Feasible words enumerate the facets of the order complex without repetitions. -/
def wordFacetEquiv : Word E ≃ Facet (orderComplex (E := E)) := by
  apply Equiv.ofBijective wordFacet
  constructor
  · intro u v h
    exact facet_injective (congrArg Subtype.val h)
  · intro F
    have hface : F.val.Nonempty ∧ IsChain (· ≤ ·) (F.val : Set V) := F.property.1
    obtain ⟨C, hC⟩ := hface.2.exists_subset_flag
    obtain ⟨w, hw⟩ := (isMaxChain_iff_exists_word (C : Set V)).mp C.maxChain
    have hsub : F.val ⊆ facet w := by
      intro a ha
      have hmem : a ∈ (C : Set V) := hC ha
      rw [← hw] at hmem
      exact hmem
    exact ⟨w, Subtype.ext (F.property.2 (wordFacet w).property.1 hsub).symm⟩

theorem wordFacetEquiv_symm_val (F : Facet (orderComplex (E := E))) :
    facet (wordFacetEquiv.symm F) = F.val :=
  congrArg Subtype.val (wordFacetEquiv.apply_symm_apply F)

end

end PreorderShelling
