/- GID: D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/WalshRankDeficit
   mirror-E: none(waiver:localization-of-weighted-rank-deficit)
   anchors: []
   utility: none
   digest: The active Walsh rank and its adjacent parity layers exactly comprise the deficit, with separate weighted incidence bounds. -/
import D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

namespace D5.S3.Combinatorics.SubspaceCodes.WalshRankDeficit

open Finset
namespace CubeIncidence
variable {α : Type*} [DecidableEq α] [Fintype α]

def level (r : ℕ) : Finset (Finset α) := (univ : Finset α).powersetCard r

omit [DecidableEq α] in
theorem mem_level (r : ℕ) (u : Finset α) : u ∈ level r ↔ u.card = r := by
  simp [level]

theorem cardinal_upper (s : Finset α) :
    ((level (s.card+1)).filter (fun t => s ⊆ t)).card = Fintype.card α-s.card := by
  classical
  have h : (level (s.card+1)).filter (fun t => s ⊆ t) =
      sᶜ.image (fun x => insert x s) := by
    ext t
    simp only [mem_filter,mem_level,mem_image,mem_compl]
    constructor
    · rintro ⟨hc,hs⟩
      obtain ⟨x,hx,he⟩ := exists_eq_insert_iff.mpr ⟨hs,hc.symm⟩
      exact ⟨x,hx,he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨card_insert_of_notMem hx,subset_insert _ _⟩
  rw [h, card_image_of_injOn (insert_inj_on' _), card_compl]

theorem cardinal_lower (t : Finset α) (ht : 0 < t.card) :
    ((level (t.card-1)).filter (fun s => s ⊆ t)).card = t.card := by
  classical
  have h : (level (t.card-1)).filter (fun s => s ⊆ t) = t.image t.erase := by
    ext s
    simp only [mem_filter,mem_level,mem_image]
    constructor
    · rintro ⟨hc,hs⟩
      have h' : t.card = s.card+1 := by omega
      obtain ⟨x,hx,he⟩ := exists_eq_insert_iff.mpr ⟨hs,h'.symm⟩
      refine ⟨x, he ▸ mem_insert_self x s, ?_⟩
      rw [← he, erase_insert hx]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨card_erase_of_mem hx, erase_subset _ _⟩
  rw [h, card_image_of_injOn t.erase_injOn]

end CubeIncidence

open Finset
namespace IncidenceBudget
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weighted incidence budget: a nonnegative upper-layer excursion pays for
all its adjacent lower-layer losses, divided by the count of lower extensions. -/
theorem weighted_incidence_bound {α β : Type*} (S : Finset α) (T : Finset β)
    (rel : α → β → Prop) [DecidableRel rel] (loss : α → R) (exc : β → R)
    (k d : ℕ) (hpos : (0 : R) < k)
    (hleft : ∀ s ∈ S, (T.filter (rel s)).card = k)
    (hright : ∀ t ∈ T, (S.filter (fun s => rel s t)).card ≤ d)
    (hinc : ∀ s ∈ S, ∀ t ∈ T, rel s t → loss s ≤ exc t)
    (hE : ∀ t ∈ T, 0 ≤ exc t) :
    (∑ s ∈ S, loss s) ≤ (d : R)/(k : R) * ∑ t ∈ T, exc t := by
  have hRow (s : α) (hs : s ∈ S) : (k : R)*loss s ≤ ∑ t ∈ T, if rel s t then exc t else 0 := by
    rw [← sum_filter]
    calc
      _ = ∑ t ∈ T.filter (rel s), loss s := by simp [hleft s hs]
      _ ≤ _ := sum_le_sum fun t ht => hinc s hs t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  have hCol (t : β) (ht : t ∈ T) :
      (∑ s ∈ S, if rel s t then exc t else 0) ≤ (d : R)*exc t := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hE t ht)
    exact_mod_cast hright t ht
  have h : (k : R)*(∑ s ∈ S, loss s) ≤ (d : R)*(∑ t ∈ T, exc t) := calc
    _ = ∑ s ∈ S, (k : R)*loss s := mul_sum ..
    _ ≤ ∑ s ∈ S, ∑ t ∈ T, if rel s t then exc t else 0 := sum_le_sum hRow
    _ = ∑ t ∈ T, ∑ s ∈ S, if rel s t then exc t else 0 := sum_comm
    _ ≤ ∑ t ∈ T, (d : R)*exc t := sum_le_sum hCol
    _ = _ := (mul_sum ..).symm
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ (k : R)]
  exact h

end IncidenceBudget
open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

namespace NearPeakScalar
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem exact_two_losses (a b x : R) (hb : 0 ≤ b) (hab : b ≤ a) :
    pairParity a b x + discardTent a b x = max (b - max (|x|-a) 0) 0 ∧
    pairParity a b x - discardTent a b x = min b (max (a-|x|) 0) := by
  rw [pairParity_trapezoid a b x hb hab]
  unfold discardTent tent
  by_cases h1 : |x| ≤ a-b
  · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
        max_eq_right (by linarith : b- -(|x|-a) ≤ 0),
        max_eq_left (by linarith : 0 ≤ a+b-|x|),
        min_eq_left (by linarith : b ≤ (a+b-|x|)/2),
        max_eq_right (by linarith : |x|-a ≤ 0),
        max_eq_left (by linarith : 0 ≤ a-|x|),
        min_eq_left (by linarith : b ≤ a-|x|)]
    constructor <;> simp [max_eq_left hb]
  · have h1' : a-b < |x| := lt_of_not_ge h1
    by_cases h2 : a+b ≤ |x|
    · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
          max_eq_right (by linarith : b-(|x|-a) ≤ 0),
          max_eq_right (by linarith : a+b-|x| ≤ 0),
          min_eq_right (by linarith : 0/2 ≤ b),
          max_eq_left (by linarith : 0 ≤ |x|-a),
          max_eq_right (by linarith : b-(|x|-a) ≤ 0),
          max_eq_right (by linarith : a-|x| ≤ 0),
          min_eq_right hb]
      constructor <;> simp
    · have h2' : |x| < a+b := lt_of_not_ge h2
      rw [max_eq_left (by linarith : 0 ≤ a+b-|x|),
          min_eq_right (by linarith : (a+b-|x|)/2 ≤ b)]
      by_cases h3 : |x| ≤ a
      · rw [abs_of_nonpos (by linarith : |x|-a ≤ 0),
            max_eq_left (by linarith : 0 ≤ b- -(|x|-a)),
            max_eq_right (by linarith : |x|-a ≤ 0),
            max_eq_left (by linarith : 0 ≤ a-|x|),
            min_eq_right (by linarith : a-|x| ≤ b)]
        constructor <;> (try simp only [sub_zero,max_eq_left hb]) <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ |x|-a),
            max_eq_left (by linarith : 0 ≤ b-(|x|-a)),
            max_eq_left (by linarith : 0 ≤ |x|-a),
            max_eq_left (by linarith : 0 ≤ b-(|x|-a)),
            max_eq_right (by linarith : a-|x| ≤ 0),
            min_eq_right hb]
        constructor <;> linarith

end NearPeakScalar

open Finset CubeIncidence
open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity
namespace RankBoundaryDeficit

variable {α R : Type*} [DecidableEq α] [Fintype α]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem actual_shift_step (a t : R) (w : α → R) (hw : ∀ i, a ≤ w i)
    {U V : Finset α} (h : U ⊆ V) (hcard : V.card = U.card+1) :
    signedShift t w U + 2*a ≤ signedShift t w V := by
  obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨h,hcard.symm⟩
  rw [← he]
  simp only [signedShift,Finset.sum_insert hi]
  linarith [hw i]

/-- Exactly the lower adjacent layer can be charged to upward excursions,
with one sharp explicit incidence coefficient. -/
theorem lower_deletion_budget (a b t : R) (w : α → R) (hw : ∀ i, a ≤ w i)
    (r : ℕ) (hr : 0 < r) (hrn : r ≤ Fintype.card α) :
    (∑ U ∈ level (r-1), min b (max (a-|signedShift t w U|) 0)) ≤
      (r : R)/((Fintype.card α-r+1 : ℕ) : R) *
        ∑ V ∈ level r, max (signedShift t w V-a) 0 := by
  apply IncidenceBudget.weighted_incidence_bound (rel := (· ⊆ ·))
  · exact_mod_cast (show 0 < Fintype.card α-r+1 by omega)
  · intro U hU
    have hk := (mem_level _ _).mp hU
    have hnext : U.card+1 = r := by omega
    rw [← hnext, cardinal_upper]
    omega
  · intro V hV
    have hk := (mem_level _ _).mp hV
    rw [← hk, cardinal_lower V (by omega)]
  · intro U hU V hV hUV
    have hcard : V.card = U.card+1 := by
      have h₁ := (mem_level _ _).mp hU
      have h₂ := (mem_level _ _).mp hV
      omega
    have hs := actual_shift_step a t w hw hUV hcard
    have hab := neg_abs_le (signedShift t w U)
    exact (min_le_right _ _).trans (max_le_max (by linarith) le_rfl)
  · intro V _
    exact le_max_right _ _

/-- The upper adjacent layer is instead charged to downward excursions. -/
theorem upper_deletion_budget (a b t : R) (w : α → R) (hw : ∀ i, a ≤ w i)
    (r : ℕ) :
    (∑ V ∈ level (r+1), min b (max (a-|signedShift t w V|) 0)) ≤
      ((Fintype.card α-r : ℕ) : R)/((r+1 : ℕ) : R) *
        ∑ U ∈ level r, max (-signedShift t w U-a) 0 := by
  apply IncidenceBudget.weighted_incidence_bound (rel := fun V U => U ⊆ V)
  · exact_mod_cast (show 0 < r+1 by omega)
  · intro V hV
    have hk := (mem_level _ _).mp hV
    have hbefore : V.card-1 = r := by omega
    rw [← hbefore, cardinal_lower V (by omega)]
    omega
  · intro U hU
    have hk := (mem_level _ _).mp hU
    rw [← hk, cardinal_upper]
  · intro V hV U hU hUV
    have hcard : V.card = U.card+1 := by
      rw [(mem_level _ _).mp hV, (mem_level _ _).mp hU]
    have hs := actual_shift_step a t w hw hUV hcard
    have hab := le_abs_self (signedShift t w V)
    exact (min_le_right _ _).trans (max_le_max (by linarith) le_rfl)
  · intro U _
    exact le_max_right _ _

end RankBoundaryDeficit

open Finset CubeIncidence NearPeakScalar RankBoundaryDeficit
open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

namespace RankDeficitClosure
variable {α R : Type*} [DecidableEq α] [Fintype α]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
open scoped BigOperators

def excUp (a x : R) := max (x-a) 0
def excDown (a x : R) := max (-x-a) 0
def adjLoss (a b x : R) := min b (max (a-|x|) 0)
def scoreAt (a b : R) (p : ℕ) (x : Finset α → R) (U : Finset α) :=
  (if U.card % 2 = p then pairParity a b (x U) else -pairParity a b (x U))+
    discardTent a b (x U)

private theorem extend_to_rank {U : Finset α} {r : ℕ}
    (h1 : U.card ≤ r) (h2 : r ≤ Fintype.card α) :
    ∃ V : Finset α, U ⊆ V ∧ V.card = r := by
  have hn : r-U.card ≤ Uᶜ.card := by rw [card_compl]; omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hn
  have hd : Disjoint U S := disjoint_left.mpr fun i hi hs =>
    (mem_compl.mp (hS hs)) hi
  refine ⟨U∪S,subset_union_left,?_⟩
  rw [card_union_of_disjoint hd,hc]
  omega

private theorem shift_two_steps (a t : R) (w : α → R) (ha : 0≤a) (hw : ∀ i, a≤w i)
    {U V : Finset α} (hUV : U⊆V) (hsize : U.card+2≤V.card) :
    4*a ≤ signedShift t w V-signedShift t w U := by
  have hs := sum_sdiff hUV (f := fun i => 2*w i)
  have he : signedShift t w V-signedShift t w U = ∑ i ∈ V\U, 2*w i := by
    simp only [signedShift]
    linarith
  rw [he]
  have hcard : (2:R) ≤ ((V\U).card:R) := by
    exact_mod_cast (show 2 ≤ (V\U).card by rw [card_sdiff_of_subset hUV]; omega)
  calc
    4*a ≤ ((V\U).card:R)*(2*a) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hcard) ha]
    _ = ∑ i ∈ V\U, 2*a := by simp [nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => by linarith only [hw i]

private theorem active_abs (a b x : R) (hb : 0<b) (hab : b≤a)
    (h : 0<pairParity a b x) : |x|<a+b := by
  rw [pairParity_trapezoid a b x hb.le hab] at h
  by_contra! hi
  have he : tent (a+b) x=0 := by unfold tent; rw [max_eq_right (by linarith)]
  rw [he] at h
  simp [min_eq_right hb.le] at h

private theorem distant_loss (a b t : R) (w : α → R) (hb : 0<b) (hab : b≤a)
    (hw : ∀ i, a≤w i) {r : ℕ} (hr : r≤Fintype.card α)
    (ha : ∀ V : Finset α, V.card=r → 0<pairParity a b (signedShift t w V))
    (U : Finset α) (h : U.card+2≤r ∨ r+2≤U.card) :
    adjLoss a b (signedShift t w U)=0 := by
  have hnon : 0≤a := hb.le.trans hab
  have hlast : a ≤ |signedShift t w U| := by
    rcases h with hlo|hhi
    · obtain ⟨V,hUV,hV⟩ := extend_to_rank (show U.card≤r by omega) hr
      have hs := shift_two_steps a t w hnon hw hUV (by omega)
      have hv := active_abs a b (signedShift t w V) hb hab (ha V hV)
      linarith only [hs,hv,le_abs_self (signedShift t w V),neg_abs_le (signedShift t w U), hab,hnon]
    · obtain ⟨V,hVU,hV⟩ := exists_subset_card_eq (show r≤U.card by omega)
      have hs := shift_two_steps a t w hnon hw hVU (by omega)
      have hv := active_abs a b (signedShift t w V) hb hab (ha V hV)
      linarith only [hs,hv,neg_abs_le (signedShift t w V),le_abs_self (signedShift t w U),hab,hnon]
  simp [adjLoss,max_eq_right (sub_nonpos.mpr hlast),min_eq_right hb.le]

private theorem excursions_sum (a x : R) (ha : 0≤a) :
    excUp a x+excDown a x=max (|x|-a) 0 := by
  rcases le_total 0 x with hx|hx
  · simp [excUp,excDown,abs_of_nonneg hx,max_eq_right (show -x-a≤0 by linarith)]
  · simp [excUp,excDown,abs_of_nonpos hx,max_eq_right (show x-a≤0 by linarith)]

def lowerLoss (a b : R) (x : Finset α → R) (r : ℕ) : R :=
  ∑ U ∈ (univ : Finset (Finset α)).filter (fun U => U.card+1=r), adjLoss a b (x U)

def upperLoss (a b : R) (x : Finset α → R) (r : ℕ) : R :=
  ∑ U ∈ level (r+1), adjLoss a b (x U)

/-- The literal score loses mass only at the full active rank and its two
immediate neighboring ranks. No far parity tail survives. -/
theorem exact_rank_localization (a b t : R) (w : α → R) (hb : 0<b) (hab : b≤a)
    (hw : ∀ i, a≤w i) (p r : ℕ) (hr : r≤Fintype.card α) (hpar : r%2=p)
    (hfull : ∀ U : Finset α,
      (U.card%2=p ∧ 0<pairParity a b (signedShift t w U)) ↔ U.card=r) :
    let x := signedShift t w
    ((level (α:=α) r).card : R)*b - ∑ U, scoreAt a b p x U =
      (∑ U ∈ level r, (excUp a (x U)+excDown a (x U)))+
      lowerLoss a b x r+upperLoss a b x r := by
  classical
  dsimp only
  let x := signedShift t w
  have hAct (U : Finset α) (hU : U.card=r) : 0 < pairParity a b (x U) := ((hfull U).mpr hU).2
  have point (U : Finset α) :
      scoreAt a b p x U =
        (if U∈level r then b-(excUp a (x U)+excDown a (x U)) else 0) -
        (if U.card+1=r then adjLoss a b (x U) else 0) -
        (if U∈level (r+1) then adjLoss a b (x U) else 0) := by
    simp only [mem_level]
    have hB := exact_two_losses a b (x U) hb.le hab
    have hC := discardTent_constraints a b (x U) hb.le hab
    by_cases hr0 : U.card=r
    · have hp : U.card%2=p := hr0 ▸ hpar
      have ha0 := active_abs a b (x U) hb hab (hAct U hr0)
      have hs : excUp a (x U)+excDown a (x U)<b := by
        rw [excursions_sum a (x U) (hb.le.trans hab)]
        exact max_lt (by linarith) hb
      rw [scoreAt,ite_eq_left hp,ite_eq_left hr0,ite_eq_right (show ¬ U.card+1=r by omega),
        ite_eq_right (show ¬ U.card=r+1 by omega),sub_zero,sub_zero]
      rw [hB.1,←excursions_sum a (x U) (hb.le.trans hab),max_eq_left (by linarith)]
    · by_cases hp : U.card%2=p
      · have hP : ¬ 0<pairParity a b (x U) :=
          fun h => hr0 ((hfull U).mp ⟨hp,h⟩)
        have hP0 : pairParity a b (x U)=0 := by linarith only [le_of_not_gt hP,hC.1,hC.2.1]
        have hD0 : discardTent a b (x U)=0 := by linarith only [hP0,hC.1,hC.2.1]
        have hL : ¬ U.card+1=r := by omega
        have hH : ¬ U.card=r+1 := by omega
        simp [scoreAt,hp,hr0,hL,hH,hP0,hD0]
      · have hS : scoreAt a b p x U= -adjLoss a b (x U) := by
          unfold scoreAt adjLoss
          simp only [hp,ite_false]
          linarith only [hB.2]
        by_cases hL : U.card+1=r
        · have hH : ¬U.card=r+1 := by omega
          simp [hS,hr0,hL,hH]
        · by_cases hH : U.card=r+1
          · rw [hS,ite_eq_right hr0,ite_eq_right hL,ite_eq_left hH]
            ring
          · have hd := distant_loss a b t w hb hab hw hr hAct U (by omega)
            change adjLoss a b (x U)=0 at hd
            simp [hS,hr0,hL,hH,hd]
  have hs := sum_congr rfl fun U (_ : U∈(univ : Finset (Finset α))) => point U
  rw [sum_sub_distrib,sum_sub_distrib] at hs
  rw [←sum_filter,←sum_filter,←sum_filter] at hs
  have he (s : ℕ) : ((univ : Finset (Finset α)).filter fun U => U∈level s) = level s := by ext; simp
  rw [he,he] at hs
  rw [sum_sub_distrib] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  change _ = _ - _ - lowerLoss a b x r - upperLoss a b x r at hs
  change ((level (α:=α) r).card:R)*b - ∑ U, scoreAt a b p x U =
    (∑ U ∈ level r, (excUp a (x U)+excDown a (x U)))+lowerLoss a b x r+upperLoss a b x r
  linarith only [hs]

/-- Exact asymmetric stability bounds, including ranks zero and full rank. -/
theorem directional_rank_deficit (a b t : R) (w : α → R) (hb : 0<b) (hab : b≤a)
    (hw : ∀ i, a≤w i) (p r : ℕ) (hr : r≤Fintype.card α) (hpar : r%2=p)
    (hfull : ∀ U : Finset α,
      (U.card%2=p ∧ 0<pairParity a b (signedShift t w U)) ↔ U.card=r) :
    let x := signedShift t w
    let D := ((level (α:=α) r).card : R)*b - ∑ U, scoreAt a b p x U
    let Epos := ∑ U ∈ level r, excUp a (x U)
    let Eneg := ∑ U ∈ level r, excDown a (x U)
    Epos+Eneg≤D ∧
    D≤ (1+(r:R)/((Fintype.card α-r+1:ℕ):R))*Epos+
      (1+((Fintype.card α-r:ℕ):R)/((r+1:ℕ):R))*Eneg := by
  dsimp only
  let x := signedShift t w
  let P := ∑ U ∈ level r, excUp a (x U)
  let N := ∑ U ∈ level r, excDown a (x U)
  have he := exact_rank_localization a b t w hb hab hw p r hr hpar hfull
  dsimp only at he
  rw [sum_add_distrib] at he
  have hL0 : 0≤lowerLoss a b x r :=
    sum_nonneg fun U _ => le_min hb.le (le_max_right _ _)
  have hU0 : 0≤upperLoss a b x r :=
    sum_nonneg fun U _ => le_min hb.le (le_max_right _ _)
  have hL : lowerLoss a b x r ≤ (r:R)/((Fintype.card α-r+1:ℕ):R)*P := by
    by_cases hz : r=0
    · subst r
      have hF : ((univ : Finset (Finset α)).filter (fun U => U.card+1=0)) = ∅ := by
        ext U
        simp
      simp [lowerLoss]
    · have h3 : ((univ : Finset (Finset α)).filter (fun U => U.card+1=r)) = level (r-1) := by
        ext U
        simp only [mem_filter,mem_univ,true_and,mem_level]
        omega
      simpa only [lowerLoss,h3,adjLoss,excUp,P,x] using
        lower_deletion_budget a b t w hw r (Nat.pos_of_ne_zero hz) hr
  have hU : upperLoss a b x r ≤ ((Fintype.card α-r:ℕ):R)/((r+1:ℕ):R)*N := by
    exact upper_deletion_budget a b t w hw r
  change P+N≤_ ∧ _≤_
  constructor
  · linarith only [he,hL0,hU0]
  · change _≤(1+(r:R)/((Fintype.card α-r+1:ℕ):R))*P+
        (1+((Fintype.card α-r:ℕ):R)/((r+1:ℕ):R))*N
    linarith only [he,hL,hU,show (1+(r:R)/((Fintype.card α-r+1:ℕ):R))*P=
        P+(r:R)/((Fintype.card α-r+1:ℕ):R)*P by ring,
      show (1+((Fintype.card α-r:ℕ):R)/((r+1:ℕ):R))*N=
        N+((Fintype.card α-r:ℕ):R)/((r+1:ℕ):R)*N by ring]

end RankDeficitClosure
#print axioms RankDeficitClosure.exact_rank_localization
#print axioms RankDeficitClosure.directional_rank_deficit
end D5.S3.Combinatorics.SubspaceCodes.WalshRankDeficit
