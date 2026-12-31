/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finset.Prod, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Exact directed rank-one neighbor budget and saturation for continuous Pauli refinement rigidity. -/
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace D5.S3.Quantum.Measurement.HigherUnbiased.RefinementRankBudget
variable {I : Type*} [DecidableEq I]

def out (S : Finset I) (R : I → I → Prop) [DecidableRel R] (i : I) : Finset I :=
  S.filter (fun j => j ≠ i ∧ R i j)

def edges (S : Finset I) (R : I → I → Prop) [DecidableRel R] : Finset (I × I) :=
  S.biUnion (fun i => (out S R i).image (fun j => (i,j)))

theorem mem_edges (S : Finset I) (R : I → I → Prop) [DecidableRel R] (i j : I) :
    (i,j) ∈ edges S R ↔ i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ R i j := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_image, out, Finset.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,hne,hR⟩,rfl,rfl⟩
    exact ⟨ha,hb,Ne.symm hne,hR⟩
  · rintro ⟨hi,hj,hne,hR⟩
    exact ⟨i,hi,j,⟨hj,Ne.symm hne,hR⟩,rfl,rfl⟩

theorem edges_card (S : Finset I) (R : I → I → Prop) [DecidableRel R] :
    (edges S R).card = ∑ i ∈ S, (out S R i).card := by
  unfold edges
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hbx⟩ := Finset.mem_image.mp hy
    exact hij (congrArg Prod.fst (hax.trans hbx.symm))

theorem all_edges_card (S : Finset I) :
    (edges S (fun _ _ => True)).card = S.card * (S.card - 1) := by
  rw [edges_card]
  have he : ∀ i ∈ S, (out S (fun _ _ => True) i).card = S.card - 1 := by
    intro i hi
    have h1 : out S (fun _ _ => True) i = S.erase i := by
      ext j
      simp [out, and_comm]
    rw [h1, Finset.card_erase_of_mem hi]
  rw [Finset.sum_const_nat he]

theorem edge_cover_lower (S : Finset I) (R : I → I → Prop) [DecidableRel R]
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) :
    S.card * (S.card - 1) ≤ 2 * (edges S R).card := by
  let E := edges S R
  have hsub : edges S (fun _ _ => True) ⊆ E ∪ E.image Prod.swap := by
    intro x hx
    obtain ⟨i,j⟩ := x
    obtain ⟨hi,hj,hne,_⟩ := (mem_edges S (fun _ _ => True) i j).mp hx
    rcases hc i hi j hj hne with h | h
    · exact Finset.mem_union_left _ ((mem_edges S R i j).mpr ⟨hi,hj,hne,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(j,i),(mem_edges S R j i).mpr ⟨hj,hi,Ne.symm hne,h⟩,rfl⟩)
  rw [← all_edges_card S]
  calc
    _ ≤ (E ∪ E.image Prod.swap).card := Finset.card_le_card hsub
    _ ≤ E.card + (E.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ 2 * E.card := by
      have h := Finset.card_image_le (s := E) (f := Prod.swap)
      omega

theorem nonPauli_budget (S : Finset I) (R : I → I → Prop) [DecidableRel R]
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i)
    (hb : ∀ i ∈ S, (out S R i).card ≤ 2) :
    S.card ≤ 5 := by
  have hlow := edge_cover_lower S R hc
  have hup : (edges S R).card ≤ 2 * S.card := by
    rw [edges_card]
    calc
      _ ≤ ∑ i ∈ S, 2 := Finset.sum_le_sum hb
      _ = 2 * S.card := by simp [Nat.mul_comm]
  by_contra! h
  have h1 : S.card - 1 ≥ 5 := by omega
  have h2 : S.card * 5 ≤ S.card * (S.card - 1) := Nat.mul_le_mul_left _ h1
  omega

theorem rank_five_saturation (S : Finset I) (R : I → I → Prop) [DecidableRel R]
    (hS : S.card = 5)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i)
    (hb : ∀ i ∈ S, (out S R i).card ≤ 2) :
    ∀ i ∈ S, (out S R i).card = 2 := by
  intro i hi
  have hlow := edge_cover_lower S R hc
  rw [hS] at hlow
  have hsum := edges_card S R
  have hrest : ∑ j ∈ S.erase i, (out S R j).card ≤ 2 * 4 := by
    calc
      _ ≤ ∑ j ∈ S.erase i, 2 := Finset.sum_le_sum (fun j hj => hb j (Finset.mem_of_mem_erase hj))
      _ = 2 * 4 := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hi, hS]
  rw [← Finset.sum_erase_add _ _ hi] at hsum
  have hbi := hb i hi
  omega

theorem dimension_budget {d t p : Nat} (hd : d = 4 ∨ d ≥ 8)
    (ht : t ≤ 5) (hpos : t > 0) (hcount : p + t = 2*d+1) (hp : p ≤ d) :
    d = 4 ∧ t = 5 ∧ p = 4 := by omega


/-- The global finite-incidence endgame, including the exceptional d=4 saturation.
The labels are literal shared nonsingular Pauli directions in the geometric application. -/
theorem no_nonPauli {L : Type*} [DecidableEq L] (d : Nat) (P T : Finset I)
    (hd : d = 4 ∨ d ≥ 8) (hcount : P.card + T.card = 2*d+1) (hdis : Disjoint P T)
    (R : I → I → Prop) [DecidableRel R]
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → R i j ∨ R j i)
    (hb : ∀ i ∈ T, (out T R i).card ≤ 2)
    (missing : I → Finset L) (contact : I → I → L)
    (inc : L → I → Prop) [DecidableRel inc]
    (hsize : ∀ i ∈ T, (missing i).card = d)
    (hcontact : ∀ i ∈ T, ∀ a ∈ P, contact i a ∈ missing i ∧ inc (contact i a) a)
    (hinj : ∀ i ∈ T, Set.InjOn (contact i) P)
    (hpair : ∀ i ∈ T, ∀ j ∈ out T R i, ∀ k ∈ out T R i, j ≠ k →
      ∃ w ∈ missing i, inc w i ∧ inc w j ∧ inc w k)
    (htriple : ∀ w : L, ((P ∪ T).filter (inc w)).card ≤ 3) :
    T = ∅ := by
  by_contra h
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have hpos : T.card > 0 := Finset.card_pos.mpr ⟨u,hu⟩
  have himage : P.image (contact u) ⊆ missing u := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
    exact (hcontact u hu a ha).1
  have hcard : (P.image (contact u)).card = P.card := Finset.card_image_of_injOn (hinj u hu)
  have hP : P.card ≤ d := by
    have hh := Finset.card_le_card himage
    rw [hcard,hsize u hu] at hh
    exact hh
  obtain ⟨hd4,ht5,hp4⟩ := dimension_budget hd (nonPauli_budget T R hc hb) hpos hcount hP
  have hout := rank_five_saturation T R ht5 hc hb u hu
  obtain ⟨j,k,hjk,hjkset⟩ := Finset.card_eq_two.mp hout
  have hj : j ∈ out T R u := by rw [hjkset]; simp
  have hk : k ∈ out T R u := by rw [hjkset]; simp
  have hjT := Finset.mem_filter.mp hj
  have hkT := Finset.mem_filter.mp hk
  obtain ⟨w,hw,hwu,hwj,hwk⟩ := hpair u hu j hj k hk hjk
  have heq : P.image (contact u) = missing u :=
    Finset.eq_of_subset_of_card_le himage (by rw [hcard,hp4,hsize u hu,hd4])
  rw [← heq] at hw
  obtain ⟨a,ha,hwa⟩ := Finset.mem_image.mp hw
  have hwa' : inc w a := by rw [← hwa]; exact (hcontact u hu a ha).2
  have hnot : a ∉ T := fun haT => Finset.disjoint_left.mp hdis ha haT
  have hau : a ≠ u := fun he => hnot (he ▸ hu)
  have haj : a ≠ j := fun he => hnot (he ▸ hjT.1)
  have hak : a ≠ k := fun he => hnot (he ▸ hkT.1)
  have hin : ({a,u,j,k} : Finset I) ⊆ (P ∪ T).filter (inc w) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha,hwa'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hu,hwu⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hjT.1,hwj⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hkT.1,hwk⟩
  have hfour : ({a,u,j,k} : Finset I).card = 4 := by
    simp [Finset.card_insert_of_notMem, hau, haj, hak, Ne.symm hjT.2.1, Ne.symm hkT.2.1,hjk]
  have hh := Finset.card_le_card hin
  rw [hfour] at hh
  have h3 := htriple w
  omega

end D5.S3.Quantum.Measurement.HigherUnbiased.RefinementRankBudget
