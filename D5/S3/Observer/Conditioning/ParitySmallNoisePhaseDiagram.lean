/- GID: D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four closed phase neighbourhoods classify thirty-six noisy six-bit parity matches and fill one turn at tolerance one twentieth. -/
import D5.S3.Observer.Conditioning.HalfTurnParityAntichains
import D5.S3.Observer.Conditioning.QuarterTurnParityNoise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
open NonwrappingCubePhaseFits Set MeasureTheory Function

private def value (a : Word 6) : ℤ := (a.card%2:ℕ)

/-- The actual number of parity addresses inside a closed circle-error window. -/
def score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :=
  HalfTurnParityAntichains.observed ⟨x,r,a,e⟩

private theorem digit_eq (w : Word 6) : (if decide (w.card%2=1) then (1:ℤ) else 0)=value w := by
  have bounds := Nat.mod_lt w.card (by decide : 0<2)
  by_cases h : w.card%2=1
  · simp [value,h]
  · have zero : w.card%2=0 := by omega
    simp [value,zero]

private theorem count (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score x r a e = (Finset.univ.filter fun w : Word 6 =>
      ‖a+(∑ i∈w,e i)-value w • (x:Phase)‖≤r).card := by
  classical
  change (Finset.univ.filter fun w : Word 6 =>
    ‖a+(∑ i∈w,e i)-(if decide (w.card%2=1) then (1:ℤ) else 0) • (x:Phase)‖≤r).card=_
  simp_rw [digit_eq]

private def half : Phase := ((1/2 : ℝ) : Phase)

private theorem parity_shift (w : Word 6) : w.card • half = value w • half := by
  have two : (2:ℕ) • half=0 := by
    change (2:ℕ) • (((1/2:ℝ)):Phase)=0
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    norm_num [AddCircle.coe_period]
  have n := Nat.mod_add_div w.card 2
  calc
    w.card • half = ((w.card%2)+2*(w.card/2)) • half := by rw [n]
    _ = (w.card%2) • half := by rw [add_nsmul,mul_nsmul,two,nsmul_zero,add_zero]
    _ = _ := by rw [value, natCast_zsmul]

private theorem shift_score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score (x+1/2) r a (fun i => e i+half) = score x r a e := by
  rw [count,count]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_add_distrib,Finset.sum_const,
    parity_shift,AddCircle.coe_add,zsmul_add]
  have eq : ((1/2 : ℝ) : Phase) = half := rfl
  rw [eq]
  abel

private theorem reflected_score (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) :
    score (-x) r (-a) (fun i => -e i) = score x r a e := by
  rw [count,count]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_neg_distrib,AddCircle.coe_neg,smul_neg]
  have eq : -a + -(∑ i∈w,e i) - -(value w • (x:Phase)) = -(a+(∑ i∈w,e i)-value w • (x:Phase)) := by abel
  rw [eq,norm_neg]

/-- Phases at which some offset and six independent increments achieve at least 36 matches. -/
def succeeds (x r : ℝ) : Prop := ∃ a e, 36 ≤ score x r a e

private theorem shifted (x r : ℝ) : succeeds (x+1/2) r ↔ succeeds x r := by
  constructor
  · rintro ⟨a,e,hit⟩
    refine ⟨a,fun i => e i-half,?_⟩
    have eq := shift_score x r a (fun i => e i-half)
    rw [← eq]
    simpa using hit
  · rintro ⟨a,e,hit⟩
    exact ⟨a,fun i => e i+half,(shift_score x r a e).symm ▸ hit⟩

private theorem reflected (x r : ℝ) : succeeds (-x) r ↔ succeeds x r := by
  constructor
  · rintro ⟨a,e,hit⟩
    refine ⟨-a,fun i => -e i,?_⟩
    have eq := reflected_score (-x) r a e
    simp only [neg_neg] at eq
    rw [eq]
    exact hit
  · rintro ⟨a,e,hit⟩
    exact ⟨-a,fun i => -e i,(reflected_score x r a e).symm ▸ hit⟩

open scoped symmDiff
open NoisyCubeIntegerAgreement

private def amount (w : Word 6) (v : Fin 6 → ℝ) := ∑ i ∈ w, v i

private theorem flip_parity : ∀ a b : Word 6, (a ∆ b).card % 2 = (a.card+b.card)%2 := by
  decide +kernel

private theorem circle_interior {t h : ℝ} (lo : h < t) (hi : t < 1-h) :
    h < ‖(t : Phase)‖ := by
  rw [UnitAddCircle.norm_eq]
  by_cases hn : round t ≤ 0
  · have hn' : ((round t : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith [le_abs_self (t-(round t : ℝ))]
  · have hn' : 1 ≤ ((round t : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ round t by omega)
    linarith [neg_le_abs (t-(round t : ℝ))]

private theorem lift_close (y : Phase) (x h : ℝ) (near : ‖y-(x:Phase)‖ ≤ h) :
    ∃ v : ℝ, (v:Phase)=y ∧ x-h≤v ∧ v≤x+h := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  change ‖(((t-x : ℝ)):Phase)‖ ≤ h at near
  rw [UnitAddCircle.norm_eq, abs_le] at near
  refine ⟨t-(round (t-x):ℝ), ?_, by linarith [near.1], by linarith [near.2]⟩
  have zero (n : ℤ) : ((n:ℝ):Phase)=0 := by
    rw [show (n:ℝ)=n • (1:ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [AddCircle.coe_sub,zero,sub_zero]

private theorem oriented_lift (x r : ℝ) (a : Phase) (e : Fin 6 → Phase) (hit : 36 ≤ score x r a e) :
    ∃ (keep : Finset (Word 6)) (neg : Word 6) (v : Fin 6 → ℝ),
    36 ≤ keep.card ∧ (∀ i, x-2*r ≤ v i ∧ v i ≤ x+2*r) ∧
    ∀ u ∈ keep, ∀ w ∈ keep,
      ‖((amount w v - amount u v - (((value (w ∆ neg)-value (u ∆ neg):ℤ):ℝ)*x):ℝ):Phase)‖ ≤ 2*r := by
  classical
  let p : QuarterTurnParityNoise.Preparation := ⟨x,r,a,e⟩
  let t := QuarterTurnParityNoise.trial p
  have many : Fintype.card (Word 6) < 2*noisyScore t r := by
    change Fintype.card (Word 6) < 2*score x r a e
    simp [Word]; omega
  have steps (i : Fin 6) : ∃ b : Bool, ∃ v : ℝ,
      (if b then -(v:Phase) else (v:Phase))=e i ∧ x-2*r≤v ∧ v≤x+2*r := by
    obtain ⟨w,hi,h0,h1⟩ := edge t r i many
    let n := value (insert i w)-value w
    have signs : n=1 ∨ n= -1 := by
      dsimp [n,value]; rw [Finset.card_insert_of_notMem hi]; omega
    have close : ‖e i - n • (x:Phase)‖ ≤ 2*r := by
      have eq : e i - n • (x:Phase) = offsetError t (insert i w)-offsetError t w := by
        simp only [offsetError,t,p,QuarterTurnParityNoise.trial,Finset.sum_insert hi,
          NonwrappingCubePhaseFits.value,QuarterTurnParityNoise.role,digit_eq,n,sub_smul]
        abel
      rw [eq]
      exact (norm_sub_le _ _).trans (by linarith [(Finset.mem_filter.mp h0).2,(Finset.mem_filter.mp h1).2])
    rcases signs with hp|hn
    · rw [hp,one_zsmul] at close
      obtain ⟨v,hv,hlo,hhi⟩ := lift_close _ _ _ close
      exact ⟨false,v,hv,hlo,hhi⟩
    · rw [hn,neg_one_zsmul] at close
      have same : -e i - (x:Phase) = -(e i - -(x:Phase)) := by abel
      obtain ⟨v,hv,hlo,hhi⟩ := lift_close (-e i) x (2*r) (by rw [same,norm_neg]; exact close)
      exact ⟨true,v,by simpa using congrArg Neg.neg hv,hlo,hhi⟩
  choose b v sign low high using steps
  let neg := Finset.univ.filter (fun i => b i=true)
  let raw := retained t r
  let keep := raw.image (fun w => w ∆ neg)
  have undo (w : Word 6) : (w ∆ neg) ∆ neg = w := by simp
  have same : keep.card = raw.card := Finset.card_image_of_injective _ (symmDiff_left_injective neg)
  refine ⟨keep,neg,v,(by rw [same]; exact hit),fun i => ⟨low i,high i⟩,?_⟩
  have amount_eq (w : Word 6) :
      ((amount (w ∆ neg) v - amount neg v : ℝ):Phase) = ∑ i ∈ w,e i := by
    let cast : ℝ →+ Phase := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
    have coord (i : Fin 6) : (if i∈w ∆ neg then cast (v i) else 0) -
        (if i∈neg then cast (v i) else 0) = (if i∈w then e i else 0) := by
      have hv := sign i
      cases h : b i <;> by_cases hw : i∈w <;>
        simp_all [neg,Finset.mem_symmDiff,cast]
    have sums := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => coord i)
    change cast (amount (w ∆ neg) v - amount neg v) = _
    simpa [amount,map_sub,map_sum,Finset.sum_sub_distrib] using sums
  intro U hU W hW
  change U ∈ raw.image (fun w => w ∆ neg) at hU
  change W ∈ raw.image (fun w => w ∆ neg) at hW
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hW
  simp only [undo]
  have ident : ((amount (w ∆ neg) v-amount (u ∆ neg) v-((value w-value u:ℤ):ℝ)*x:ℝ):Phase) =
      offsetError t w-offsetError t u := by
    have sub : amount (w ∆ neg) v-amount (u ∆ neg) v =
        (amount (w ∆ neg) v-amount neg v)-(amount (u ∆ neg) v-amount neg v) := by ring
    rw [sub, AddCircle.coe_sub, AddCircle.coe_sub,amount_eq,amount_eq,←zsmul_eq_mul,AddCircle.coe_zsmul]
    simp only [offsetError,t,p,QuarterTurnParityNoise.trial,NonwrappingCubePhaseFits.value,
      QuarterTurnParityNoise.role,digit_eq,sub_smul]
    abel
  rw [ident]
  exact (norm_sub_le _ _).trans (by linarith [(Finset.mem_filter.mp hw).2,(Finset.mem_filter.mp hu).2])

private theorem subset_amount_bounds (v : Fin 6 → ℝ) (s : Word 6) (lo hi : ℝ)
    (h : ∀ i, lo ≤ v i ∧ v i ≤ hi) :
    (s.card:ℝ)*lo ≤ amount s v ∧ amount s v ≤ (s.card:ℝ)*hi := by
  constructor
  · simpa [amount] using Finset.sum_le_sum (s:=s) (fun i _ => (h i).1)
  · simpa [amount] using Finset.sum_le_sum (s:=s) (fun i _ => (h i).2)

private theorem four_rank_gaps (x r : ℝ) (rr : 0≤r) (left : 3*r<x) (right : x+2*r<1/4)
    (keep : Finset (Word 6)) (neg f : Word 6) (v : Fin 6 → ℝ)
    (step : ∀ i, x-2*r ≤ v i ∧ v i ≤ x+2*r) (hf : f.card=4)
    (near : ∀ u ∈ keep, ∀ w ∈ keep,
      ‖((amount w v - amount u v - (((value (w ∆ neg)-value (u ∆ neg):ℤ):ℝ)*x):ℝ):Phase)‖ ≤ 2*r)
    (large : 1-2*r ≤ amount f v) :
    ∀ u ∈ keep, ∀ w ∈ keep, u \ f = w \ f →
      (u ∩ f).card + 2 ≠ (w ∩ f).card ∧ (u ∩ f).card + 3 ≠ (w ∩ f).card := by
  intro u hu w hw outside
  let m := x+2*r
  let U := u ∩ f
  let W := w ∩ f
  have su : U ⊆ f := Finset.inter_subset_right
  have sw : W ⊆ f := Finset.inter_subset_right
  have difference : amount w v - amount u v = amount W v - amount U v := by
    have a := Finset.sum_inter_add_sum_sdiff u f v
    have b := Finset.sum_inter_add_sum_sdiff w f v
    rw [outside] at a
    dsimp [amount,W,U]
    linarith only [a,b]
  have all (i : Fin 6) : 0 ≤ m-v i := sub_nonneg.mpr (step i).2
  have deficit (s : Word 6) (ss : s ⊆ f) :
      0 ≤ (s.card:ℝ)*m-amount s v ∧ (s.card:ℝ)*m-amount s v ≤ 4*m-amount f v := by
    have eq (t : Word 6) : (∑ i∈t,(m-v i))=(t.card:ℝ)*m-amount t v := by
      simp [Finset.sum_sub_distrib,amount]
    have nonneg := Finset.sum_nonneg (s:=s) (fun i _ => all i)
    have upper := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => m-v i) ss (fun i _ _ => all i)
    rw [eq] at nonneg
    rw [eq,eq,hf] at upper
    exact ⟨nonneg,by exact_mod_cast upper⟩
  have hU := deficit U su
  have hW := deficit W sw
  have dlt : 4*m-amount f v < 2*r := by dsimp [m]; linarith
  have close := near u hu w hw
  rw [difference] at close
  constructor
  · intro ranks
    have rc : (W.card:ℝ)=(U.card:ℝ)+2 := by exact_mod_cast ranks.symm
    have parity : value (w ∆ neg) = value (u ∆ neg) := by
      have a := Finset.card_inter_add_card_sdiff u f
      have b := Finset.card_inter_add_card_sdiff w f
      rw [outside] at a
      simp only [value,flip_parity]; omega
    rw [parity,sub_self,Int.cast_zero,zero_mul,sub_zero] at close
    rw [rc,add_mul] at hW
    have low : 2*r < amount W v-amount U v := by dsimp [m] at *; linarith only [hW.2,hU.1,dlt,left,rr]
    have top : amount W v-amount U v < 1-2*r := by dsimp [m] at *; linarith only [hW.1,hU.2,dlt,left,right,rr]
    exact (circle_interior low top).not_ge close
  · intro ranks
    have smallU := (Finset.card_le_card su).trans_eq hf
    have smallW := (Finset.card_le_card sw).trans_eq hf
    change U.card+3=W.card at ranks
    have nested : U ⊆ W := by
      by_cases zero : U.card=0
      · rw [Finset.card_eq_zero.mp zero]; exact Finset.empty_subset _
      · have full : W=f := Finset.eq_of_subset_of_card_le sw (by omega)
        exact full ▸ su
    let three := W \ U
    have size : three.card=3 := by rw [show three=W \ U from rfl,Finset.card_sdiff_of_subset nested]; omega
    have sf : three ⊆ f := Finset.sdiff_subset.trans sw
    have one : (f \ three).card=1 := by rw [Finset.card_sdiff_of_subset sf,hf,size]
    have cap3 := (subset_amount_bounds v three _ _ step).2
    have cap1 := (subset_amount_bounds v (f \ three) _ _ step).2
    rw [size] at cap3
    rw [one] at cap1
    have total : amount (f \ three) v + amount three v=amount f v := Finset.sum_sdiff sf
    have gap : amount W v-amount U v=amount three v := by
      have split : amount three v+amount U v=amount W v := Finset.sum_sdiff nested
      linarith
    rw [gap] at close
    let k := value (w ∆ neg) - value (u ∆ neg)
    have kd : k= -1 ∨ k=0 ∨ k=1 := by dsimp [k,value]; omega
    have target : -x ≤ (k:ℝ)*x ∧ (k:ℝ)*x ≤ x := by
      rcases kd with h|h|h <;> rw [h] <;> norm_num <;> linarith
    change ‖((amount three v-(k:ℝ)*x:ℝ):Phase)‖≤2*r at close
    have low : 2*r < amount three v-(k:ℝ)*x := by
      norm_num at cap1
      linarith only [cap1,total,large,right,target.2,left,rr]
    have top : amount three v-(k:ℝ)*x < 1-2*r := by
      norm_num at cap3
      linarith only [cap3,target.1,right]
    exact (circle_interior low top).not_ge close

private theorem even_antichain_size (f : Finset (Word 6))
    (anti : IsAntichain (· ⊆ ·) (f : Set (Word 6))) (even : ∀ x ∈ f, x.card%2=0) : f.card ≤ 15 := by
  have lym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜:=ℚ) anti
  have each (x : Word 6) (hx : x∈f) : (15:ℚ)⁻¹ ≤ ((Fintype.card (Fin 6)).choose x.card : ℚ)⁻¹ := by
    have top : x.card ≤ 6 := by simpa using x.card_le_univ
    have rank := even x hx
    have h : x.card=0 ∨ x.card=2 ∨ x.card=4 ∨ x.card=6 := by omega
    rcases h with h|h|h|h <;> norm_num [h,Nat.choose]
  have le := (Finset.sum_le_sum each).trans lym
  simp at le
  exact_mod_cast (show (f.card:ℚ) ≤ 15 by linarith)

private theorem split_size (f : Finset (Word 6))
    (anti : ∀ x ∈ f, ∀ y ∈ f, x ⊆ y → x.card%2=y.card%2 → y.card-x.card < 6 → x=y) : f.card ≤ 35 := by
  classical
  let even := f.filter fun x => x.card%2=0
  let odd := f.filter fun x => ¬x.card%2=0
  have od : IsAntichain (· ⊆ ·) (odd : Set (Word 6)) := by
    intro x hx y hy ne xy
    obtain ⟨ax,rx⟩ := Finset.mem_filter.mp hx
    obtain ⟨by',ry⟩ := Finset.mem_filter.mp hy
    have top : y.card≤6 := by simpa using y.card_le_univ
    exact ne (anti x ax y by' xy (by omega) (by omega))
  have left : even.card ≤ 15 := by
    by_cases emp : (∅ : Word 6) ∈ even
    · have subset : even ⊆ {∅,Finset.univ} := by
        intro z hz
        obtain ⟨zf,zp⟩ := Finset.mem_filter.mp hz
        by_cases high : z.card=6
        · have all : z=Finset.univ := Finset.eq_univ_of_card z (by simpa using high)
          simp [all]
        · have top : z.card≤6 := by simpa using z.card_le_univ
          have zero := anti ∅ (Finset.mem_filter.mp emp).1 z zf (Finset.empty_subset z)
            (by simpa using zp.symm) (by simp; omega)
          simp [←zero]
      have upper := Finset.card_le_card subset
      have pair : ({∅,Finset.univ} : Finset (Word 6)).card ≤ 2 := by decide +kernel
      omega
    · apply even_antichain_size even _ (fun _ hx => (Finset.mem_filter.mp hx).2)
      intro x hx y hy ne xy
      obtain ⟨xf,xp⟩ := Finset.mem_filter.mp hx
      obtain ⟨yf,yp⟩ := Finset.mem_filter.mp hy
      have xne : x ≠ ∅ := by rintro rfl; exact emp hx
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr xne)
      have top : y.card≤6 := by simpa using y.card_le_univ
      exact ne (anti x xf y yf xy (xp.trans yp.symm) (by omega))
  have right : odd.card ≤ 20 := by simpa [Nat.choose] using od.sperner
  have counts : even.card + odd.card = f.card := Finset.card_filter_add_card_filter_not _
  omega

/-- On four coordinates the allowed ranks carry at most ten subsets. Including both
extreme ranks leaves only the empty and full subsets. -/
private theorem four_rank_weights :
    ∀ m : Finset (Fin 5),
      (∀ i ∈ m, ∀ j ∈ m, i.val + 2 ≠ j.val ∧ i.val + 3 ≠ j.val) →
      (∑ j ∈ m, Nat.choose 4 j.val) ≤ if 0 ∈ m ∧ 4 ∈ m then 2 else 10 := by
  decide

private theorem four_fiber_cap (keep : Finset (Word 6)) (f a : Word 6) (hf : f.card = 4)
    (ha : a ∈ keep) (hb : a ∪ f ∈ keep) (disj : Disjoint a f)
    (gap : ∀ u ∈ keep, ∀ v ∈ keep, u \ f = v \ f →
      (u ∩ f).card + 2 ≠ (v ∩ f).card ∧ (u ∩ f).card + 3 ≠ (v ∩ f).card) :
    keep.card ≤ 32 := by
  classical
  let base := fun w : Word 6 => w \ f
  let rank := fun w : Word 6 =>
    (⟨(w ∩ f).card, by have := Finset.card_le_card (Finset.inter_subset_right (s₁ := w) (s₂ := f)); omega⟩ : Fin 5)
  let group := fun t : Word 6 => keep.filter (fun w => base w = t)
  let free := (Finset.univ \ f).powerset
  have free_card : free.card = 4 := by
    simp [free, Finset.card_sdiff_of_subset (Finset.subset_univ f), hf]
  have af : a \ f = a := Finset.sdiff_eq_self_of_disjoint disj
  have auf : (a ∪ f) \ f = a := by ext i; simp_all [Finset.disjoint_left]; tauto
  have free_a : a ∈ free := by
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_left.mp disj hi⟩
  have weight (t : Word 6) :
      (group t).card ≤ if t = a then 2 else 10 := by
    let m := (group t).image rank
    have bounded : (group t).card ≤ ∑ j ∈ m, Nat.choose 4 j.val := by
      calc
        _ = ∑ j ∈ m, ((group t).filter (fun w => rank w = j)).card :=
          Finset.card_eq_sum_card_image rank (group t)
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← hf, ← Finset.card_powersetCard]
          apply Finset.card_le_card_of_injOn (fun w : Word 6 => w ∩ f)
          · intro w hw
            have eq := congrArg Fin.val (Finset.mem_filter.mp hw).2
            exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,eq⟩
          · intro u hu v hv eq
            have U := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have V := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            exact (Finset.sdiff_union_inter u f).symm.trans ((congrArg₂ (· ∪ ·) (U.trans V.symm) eq).trans (Finset.sdiff_union_inter v f))
    have no_gap : ∀ i ∈ m, ∀ j ∈ m, i.val + 2 ≠ j.val ∧ i.val + 3 ≠ j.val := by
      intro i hi j hj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hku,htu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hkv,htv⟩ := Finset.mem_filter.mp hv
      exact gap u hku v hkv (htu.trans htv.symm)
    have W := four_rank_weights m no_gap
    by_cases H : t = a
    · subst t
      have z : (0 : Fin 5) ∈ m := Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,af⟩,
        Fin.ext (by simp [rank,Finset.disjoint_iff_inter_eq_empty.mp disj])⟩
      have e : (4 : Fin 5) ∈ m := Finset.mem_image.mpr ⟨a ∪ f,Finset.mem_filter.mpr ⟨hb,auf⟩,
        Fin.ext (by simp [rank,hf])⟩
      simpa [z,e] using bounded.trans W
    · simp [H]
      split at W <;> omega
  have partition : keep.card = ∑ t ∈ free, (group t).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro w hw
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ w) (by rfl))
  rw [partition, ← Finset.sum_erase_add _ _ free_a]
  have other : (∑ t ∈ free.erase a, (group t).card) ≤ 30 := by
    calc
      _ ≤ ∑ _ ∈ free.erase a, 10 := Finset.sum_le_sum fun t ht => by
        simpa [(Finset.mem_erase.mp ht).1] using weight t
      _ = _ := by simp [Finset.card_erase_of_mem free_a,free_card]
  have special : (group a).card ≤ 2 := by simpa using weight a
  exact Nat.add_le_add other special

private theorem outside_cap (x r : ℝ) (rr : 0 ≤ r) (left : 3*r<x) (right : x+2*r<1/4)
    (a : Phase) (e : Fin 6 → Phase) : score x r a e ≤ 35 := by
  by_contra! hit
  obtain ⟨keep,neg,v,many,step,near⟩ := oriented_lift x r a e hit
  have few : keep.card≤35 := by
    apply split_size
    intro u hu w hw inc parity shortRange
    by_contra different
    let f := w \ u
    have smaller := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,different⟩)
    have size : f.card=w.card-u.card := Finset.card_sdiff_of_subset inc
    have choices : f.card=2 ∨ f.card=4 := by omega
    have parity_eq : value (w ∆ neg)=value (u ∆ neg) := by
      simp only [value,flip_parity]; omega
    have close := near u hu w hw
    have change_sum : amount w v-amount u v=amount f v := by
      have sum : amount f v+amount u v=amount w v := Finset.sum_sdiff inc
      linarith
    rw [change_sum,parity_eq,sub_self,Int.cast_zero,zero_mul,sub_zero] at close
    have range := subset_amount_bounds v f _ _ step
    rcases choices with two|four
    · rw [two] at range
      norm_num at range
      exact (circle_interior (by linarith [range.1] : 2*r < amount f v)
        (by linarith [range.2] : amount f v < 1-2*r)).not_ge close
    · have large : 1-2*r ≤ amount f v := by
        by_contra! above
        rw [four] at range
        norm_num at range
        exact (circle_interior (by linarith [range.1] : 2*r<amount f v) above).not_ge close
      have both : u ∪ f = w := by simpa [f] using Finset.union_sdiff_of_subset inc
      have disjoint : Disjoint u f := Finset.disjoint_sdiff
      have cap := four_fiber_cap keep f u four hu (both.symm ▸ hw) disjoint
        (four_rank_gaps x r rr left right keep neg f v step four near large)
      omega
  omega

private theorem third_suffices (x r : ℝ) (lo : 0≤x) (enough : x≤3*r) :
    succeeds x r := by
  classical
  let a : Phase := ((-x : ℝ):Phase)
  let e : Fin 6 → Phase := fun _ => ((x/3:ℝ):Phase)
  let layers := Finset.univ.filter (fun w : Word 6 => w.card=2 ∨ w.card=4 ∨ w.card=5)
  have size : layers.card=36 := by decide +kernel
  refine ⟨a,e,?_⟩
  rw [count,←size]
  apply Finset.card_le_card
  intro w hw
  have layer := (Finset.mem_filter.mp hw).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change ‖((-x:ℝ):Phase)+(∑ _i∈w,((x/3:ℝ):Phase))-value w • (x:Phase)‖≤r
  rw [Finset.sum_const,←AddCircle.coe_nsmul,←AddCircle.coe_add,←AddCircle.coe_zsmul,
    ←AddCircle.coe_sub,nsmul_eq_mul,zsmul_eq_mul]
  have norm (t : ℝ) : ‖(t:Phase)‖ ≤ |t| := by
    simpa [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (m:=t) (S:=AddSubgroup.zmultiples (1:ℝ)))
  apply le_trans (norm _) (abs_le.mpr ?_)
  rcases layer with h|h|h <;> simp [value,h] <;> constructor <;> linarith

private theorem folded (x r : ℝ) (lo : 0≤x) (hi : x≤1/4) (rr : 0≤r) :
    succeeds x r ↔ x≤3*r ∨ 1/4-x≤2*r := by
  constructor
  · rintro ⟨a,e,hit⟩
    by_contra! miss
    have cap := outside_cap x r rr miss.1 (by linarith [miss.2]) a e
    omega
  · rintro (near|near)
    · exact third_suffices x r lo near
    · let p := QuarterTurnParityNoise.quarterFit x r
      have law := QuarterTurnParityNoise.quarter_fit_response p
      change score x r p.origin p.increments =
        (if QuarterTurnParityNoise.layerRadius x ≤ r then 36 else 0)+
        (if QuarterTurnParityNoise.remainingRadius x ≤ r then 28 else 0) at law
      have inside : QuarterTurnParityNoise.layerRadius x ≤ r := by
        unfold QuarterTurnParityNoise.layerRadius
        rw [(AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) (by norm_num)).2 (by
          rw [abs_of_nonpos (by linarith : (x-1/4)/2≤0)]; norm_num; linarith)]
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [ite_eq_left inside] at law
      exact ⟨p.origin,p.increments,by omega⟩

/-- The two half-turn and two odd-quarter neighbourhoods in the unit interval. -/
def bands (r x : ℝ) : Prop :=
  x≤3*r ∨ 1/4-2*r≤x ∧ x≤1/4+2*r ∨ 1/2-3*r≤x ∧ x≤1/2+3*r ∨
    3/4-2*r≤x ∧ x≤3/4+2*r ∨ 1-3*r≤x

private theorem classification (x r : ℝ) (xlo : 0≤x) (xhi : x≤1) (rr : 0≤r) :
    succeeds x r ↔ bands r x := by
  unfold bands
  by_cases first : x≤1/4
  · rw [folded x r xlo first rr]
    grind
  by_cases second : x≤1/2
  · have move : succeeds x r ↔ succeeds (1/2-x) r := by
      rw [show x= -((1/2)-x)+1/2 by ring] at ⊢
      simp only [shifted,reflected]
      ring_nf
    rw [move,folded (1/2-x) r (by linarith) (by linarith) rr]
    grind
  by_cases third : x≤3/4
  · have move : succeeds x r ↔ succeeds (x-1/2) r := by
      convert shifted (x-1/2) r using 1; ring_nf
    rw [move,folded (x-1/2) r (by linarith) (by linarith) rr]
    grind
  · have move : succeeds x r ↔ succeeds (1-x) r := by
      calc
        succeeds x r ↔ succeeds ((x-1/2)+1/2) r := by rw [sub_add_cancel]
        _ ↔ succeeds (x-1/2) r := shifted _ _
        _ ↔ succeeds ((x-1)+1/2) r := by ring_nf
        _ ↔ succeeds (x-1) r := shifted _ _
        _ ↔ succeeds (-(x-1)) r := (reflected _ _).symm
        _ ↔ succeeds (1-x) r := by ring_nf
    rw [move,folded (1-x) r (by linarith) (by linarith) rr]
    grind

private def left (r : ℝ) : Fin 5 → ℝ := ![0,1/4-2*r,1/2-3*r,3/4-2*r,1-3*r]
private def right (r : ℝ) : Fin 5 → ℝ := ![3*r,1/4+2*r,1/2+3*r,3/4+2*r,1]
private def cell (r : ℝ) (i : Fin 5) := Icc (left r i) (right r i)

/-- Successful contrasts with their canonical representatives in one full turn. -/
def region (r : ℝ) := {x : ℝ | x∈Icc 0 1 ∧ succeeds x r}

private theorem cells (r : ℝ) (rr : 0≤r) (small : r<1/20) : region r = ⋃ i : Fin 5, cell r i := by
  ext x
  change (x∈Icc 0 1 ∧ succeeds x r) ↔ _
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨lo,hi⟩,hit⟩
    rcases (classification x r lo hi rr).mp hit with h|h|h|h|h
    · exact ⟨0,lo,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h,hi⟩
  · rintro ⟨i,hi⟩
    have inside (j : Fin 5) : 0≤left r j ∧ right r j≤1 := by
      fin_cases j <;> simp [left,right] <;> grind
    obtain ⟨lo,up⟩ := inside i
    obtain ⟨a,b⟩ := hi
    refine ⟨⟨lo.trans a,b.trans up⟩,(classification x r (lo.trans a) (b.trans up) rr).mpr ?_⟩
    fin_cases i
    · exact Or.inl b
    · exact Or.inr (Or.inl ⟨a,b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,b⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

private theorem length (r : ℝ) (rr : 0≤r) (small : r<1/20) :
    volume (region r) = ENNReal.ofReal (20*r) := by
  rw [cells r rr small]
  have dis : Pairwise (Disjoint on cell r) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,b⟩ := hx
    obtain ⟨c,d⟩ := hy
    fin_cases i <;> fin_cases j <;> first | exact ne rfl | (simp [left,right] at a b c d; linarith)
  rw [measure_iUnion dis (fun _ => measurableSet_Icc),tsum_fintype]
  have len (i : Fin 5) : 0 ≤ right r i-left r i := by
    fin_cases i <;> simp [left,right] <;> linarith
  simp only [cell,Real.volume_Icc]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => len i)]
  congr 1
  simp [Fin.sum_univ_succ,left,right]
  ring

private theorem saturated {r : ℝ} (hr : 1/20 ≤ r) : region r = Icc 0 1 := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    have yes : bands r x := by
      obtain ⟨lo,hi⟩ := hx
      rcases le_total x (3*r) with h | h
      · exact Or.inl h
      · unfold bands
        by_cases h₁ : x ≤ 1/4 + 2*r
        · right; left; constructor <;> linarith
        · by_cases h₂ : x ≤ 1/2 + 3*r
          · right; right; left; constructor <;> linarith
          · by_cases h₃ : x ≤ 3/4 + 2*r
            · right; right; right; left; constructor <;> linarith
            · right; right; right; right; linarith
    exact ⟨hx,(classification x r hx.1 hx.2 (by linarith)).mpr yes⟩

private theorem negative_region {r : ℝ} (hr : r < 0) : region r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨_,a,e,hit⟩
  rw [count] at hit
  have empty : (Finset.univ.filter fun w : Word 6 =>
      ‖a + (∑ i ∈ w, e i) - value w • (x : Phase)‖ ≤ r) = ∅ := by
    apply Finset.filter_false_of_mem
    intro w _
    exact not_le.mpr (lt_of_lt_of_le hr (norm_nonneg _))
  simp [empty] at hit

/-- Membership and Lebesgue measure in one turn, including saturation and empty windows. -/
def diagramLaw (s : Set ℝ) (r : ℝ) : Prop :=
  (∀ x : ℝ, x∈s ↔ x∈Icc (0:ℝ) 1 ∧ bands r x) ∧
    volume s = min 1 (ENNReal.ofReal (20*r))

/-- The six-bit parity phase diagram at every real radius. The four neighbourhoods
fill the circle at radius one twentieth, after which the measure stays one. -/
theorem parity_phase_diagram (r : ℝ) : diagramLaw (region r) r := by
  by_cases rr : 0 ≤ r
  · refine ⟨fun x => and_congr_right (fun hx =>
      classification x r hx.1 hx.2 rr), ?_⟩
    by_cases small : r < 1/20
    · rw [length r rr small, min_eq_right]
      exact (ENNReal.ofReal_le_one).2 (by linarith)
    · rw [saturated (le_of_not_gt small), Real.volume_Icc, min_eq_left]
      · norm_num
      · exact (ENNReal.one_le_ofReal).2 (by linarith)
  · rw [negative_region (lt_of_not_ge rr)]
    refine ⟨?_,?_⟩
    · intro x
      simp only [Set.mem_empty_iff_false,false_iff,not_and]
      intro hx
      obtain ⟨lo,hi⟩ := hx
      unfold bands
      rintro (h|⟨l,u⟩|⟨l,u⟩|⟨l,u⟩|h) <;> linarith
    · simp [ENNReal.ofReal_of_nonpos (show 20*r ≤ 0 by linarith)]

end D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
