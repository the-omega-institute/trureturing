/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/CategoricalSequentialInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/CategoricalSequentialInterval
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Pure-lex quadratic reduction on literal running-intersection categorical tables gives exact sequential intervals for every feasible prefix. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-! Exact finite running-intersection marginal table version of the question
posed by Chen, Dinwoodie and Sullivant, Annals of Statistics 34 (2006), §7.
The recursive carrier uses actual Cartesian cells and literal categorical
facet readouts; old separators are factor maps through earlier facets. -/

set_option autoImplicit false

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {I K T : Type*} [Fintype I] [DecidableEq T] [LinearOrder I]

def margins (lab : K → I → T) (x : I → ℕ) (k : K) (t : T) : ℤ :=
  marginal (lab k) (fun i => (x i : ℤ)) t

def sameMargins (lab : K → I → T) (x y : I → ℕ) : Prop :=
  ∀ k t, margins lab x k t = margins lab y k t

private def lexDown (x y : I → ℕ) : Prop := Pi.Lex (· < ·) (· < ·) y x
private def unitStep (x y : I → ℕ) : Prop := ∀ i, x i ≤ y i + 1 ∧ y i ≤ x i + 1
private def terminal (Q : (I → ℕ) → (I → ℕ) → Prop) (x : I → ℕ) : Prop := ∀ y, ¬ Q x y

private theorem reachesTerminal (Q : (I → ℕ) → (I → ℕ) → Prop)
    (hd : ∀ x y, Q x y → lexDown x y) (x : I → ℕ) :
    ∃ z, Relation.ReflTransGen Q x z ∧ terminal Q z := by
  classical
  have hw : WellFounded (@Pi.Lex I (fun _ => ℕ) (· < ·) (fun {_} => (· < ·))) :=
    Pi.Lex.wellFounded (· < ·)
  induction x using hw.induction with
  | h x ih =>
    by_cases h : terminal Q x
    · exact ⟨x, .refl, h⟩
    · simp only [terminal, not_forall, not_not] at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨z,hz,ht⟩ := ih y (hd x y hy)
      exact ⟨z, (Relation.ReflTransGen.single hy).trans hz, ht⟩

private theorem rtcMargins {lab : K → I → T} {Q : (I → ℕ) → (I → ℕ) → Prop}
    (hm : ∀ x y, Q x y → sameMargins lab x y) {x y : I → ℕ}
    (h : Relation.ReflTransGen Q x y) : sameMargins lab x y := by
  induction h with
  | refl => intro k t; rfl
  | tail hxy hyz ih => intro k t; exact (ih k t).trans (hm _ _ hyz k t)

private theorem zeroPrefixStep {x y : I → ℕ} (h : lexDown x y) (c : I)
    (hx : ∀ i, i < c → x i = 0) : ∀ i, i < c → y i = 0 := by
  obtain ⟨a,ha,hlt⟩ := h
  by_cases hac : a < c
  · rw [hx a hac] at hlt
    omega
  · intro i hi
    rw [ha i (lt_of_lt_of_le hi (le_of_not_gt hac)), hx i hi]

private theorem rtcZeroPrefix {Q : (I → ℕ) → (I → ℕ) → Prop}
    (hd : ∀ x y, Q x y → lexDown x y) {x y : I → ℕ}
    (h : Relation.ReflTransGen Q x y) (c : I) (hx : ∀ i, i < c → x i = 0) :
    ∀ i, i < c → y i = 0 := by
  induction h with
  | refl => exact hx
  | tail hxy hyz ih => exact zeroPrefixStep (hd _ _ hyz) c ih

private theorem hitAlong {Q : (I → ℕ) → (I → ℕ) → Prop}
    (hs : ∀ x y, Q x y → unitStep x y) {x y : I → ℕ}
    (h : Relation.ReflTransGen Q x y) (c : I) (m : ℕ)
    (hsides : x c ≤ m ∧ m ≤ y c ∨ y c ≤ m ∧ m ≤ x c) :
    ∃ z, Relation.ReflTransGen Q x z ∧ z c = m := by
  induction h with
  | refl => exact ⟨x,.refl,by omega⟩
  | @tail y z hxy hyz ih =>
    by_cases hy : y c ≤ m ∧ m ≤ x c ∨ x c ≤ m ∧ m ≤ y c
    · rcases ih (by tauto) with ⟨w,hw,hm⟩
      exact ⟨w,hw,hm⟩
    · have hu := hs y z hyz c
      have hz : z c = m := by omega
      exact ⟨z,hxy.tail hyz,hz⟩

private theorem margins_add (lab : K → I → T) (x y : I → ℕ) (k : K) (t : T) :
    margins lab (fun i => x i + y i) k t = margins lab x k t + margins lab y k t := by
  unfold margins marginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

/-- An actual categorical marginal fibre with a fixed unit-change, pure-lex
descent system having unique irreducibles has interval-valued next entries
for every fixed feasible prefix. -/
private theorem actual_sequential_interval_of_unique_terminal
    (lab : K → I → T) (Q : (I → ℕ) → (I → ℕ) → Prop)
    (hd : ∀ x y, Q x y → lexDown x y)
    (hm : ∀ x y, Q x y → sameMargins lab x y)
    (hs : ∀ x y, Q x y → unitStep x y)
    (hu : ∀ x y, terminal Q x → terminal Q y → sameMargins lab x y → x = y)
    (x y : I → ℕ) (hxy : sameMargins lab x y) (c : I)
    (hp : ∀ i, i < c → x i = y i) (m : ℕ) (hxm : x c ≤ m) (hmy : m ≤ y c) :
    ∃ z, sameMargins lab x z ∧ (∀ i, i < c → z i = x i) ∧ z c = m := by
  classical
  let p : I → ℕ := fun i => if i < c then x i else 0
  let rx : I → ℕ := fun i => if i < c then 0 else x i
  let ry : I → ℕ := fun i => if i < c then 0 else y i
  have ex : x = fun i => p i + rx i := by
    funext i; by_cases h : i < c <;> simp [p,rx,h]
  have ey : y = fun i => p i + ry i := by
    funext i; by_cases h : i < c <;> simp [p,ry,h,hp i]
  have hr : sameMargins lab rx ry := by
    intro k t
    have H := hxy k t
    rw [ex,ey,margins_add,margins_add] at H
    omega
  obtain ⟨tx,hx,htx⟩ := reachesTerminal Q hd rx
  obtain ⟨ty,hy,hty⟩ := reachesTerminal Q hd ry
  have ht : tx = ty := hu tx ty htx hty (fun k t =>
    (rtcMargins hm hx k t).symm.trans ((hr k t).trans (rtcMargins hm hy k t)))
  subst ty
  have hrcx : rx c = x c := by simp [rx]
  have hrcy : ry c = y c := by simp [ry]
  have hex : ∃ z, sameMargins lab rx z ∧ (∀ i, i < c → z i = 0) ∧ z c = m := by
    by_cases ht' : m ≤ tx c
    · obtain ⟨z,hz,hzm⟩ := hitAlong hs hx c m (Or.inl ⟨by omega,ht'⟩)
      exact ⟨z,rtcMargins hm hz,rtcZeroPrefix hd hz c (by intro i hi; simp [rx,hi]),hzm⟩
    · obtain ⟨z,hz,hzm⟩ := hitAlong hs hy c m (Or.inr ⟨by omega,by omega⟩)
      exact ⟨z,fun k t => (hr k t).trans (rtcMargins hm hz k t),
        rtcZeroPrefix hd hz c (by intro i hi; simp [ry,hi]),hzm⟩
  obtain ⟨z,hz,hzp,hzm⟩ := hex
  refine ⟨fun i => p i + z i, ?_, ?_, ?_⟩
  · intro k t
    rw [ex,margins_add,margins_add,hz k t]
  · intro i hi
    simp [p,hi,hzp i hi]
  · simp [p,hzm]

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
variable {I J S : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  [DecidableEq S]

private def rowTotal (x : I → J → ℕ) (i : I) : ℕ := ∑ j, x i j

private def segCol (sep : I → S) (x : I → J → ℕ) (s : S) (j : J) : ℕ :=
  ∑ i, if sep i = s then x i j else 0

private def noInversion (sep : I → S) (x : I → J → ℕ) : Prop :=
  ∀ i i' j j', i < i' → j < j' → sep i = sep i' →
    0 < x i j → x i' j' = 0

private theorem row_witness (x y : I → J → ℕ) (i : I) (j : J)
    (hr : rowTotal x i = rowTotal y i) (hj : y i j < x i j) :
    ∃ j', x i j' < y i j' := by
  classical
  by_contra! h
  have h' := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => h k)
    ⟨j,Finset.mem_univ _,hj⟩
  unfold rowTotal at hr
  omega

private theorem col_witness (sep : I → S) (x y : I → J → ℕ)
    (i : I) (j : J) (hc : segCol sep x (sep i) j = segCol sep y (sep i) j)
    (hj : x i j < y i j) :
    ∃ i', sep i' = sep i ∧ y i' j < x i' j := by
  classical
  by_contra! h
  have h' := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun k => if sep k = sep i then x k j else 0)
    (g := fun k => if sep k = sep i then y k j else 0)
    (fun k _ => by split <;> simp_all)
    ⟨i,Finset.mem_univ _,by simpa using hj⟩
  unfold segCol at hc
  omega

private theorem inversion_from_first_difference (sep : I → S) (x y : I → J → ℕ)
    (hr : ∀ i, rowTotal x i = rowTotal y i)
    (hc : ∀ s j, segCol sep x s j = segCol sep y s j)
    (i : I) (j : J)
    (hi : ∀ i', i' < i → x i' = y i')
    (hj : ∀ j', j' < j → x i j' = y i j')
    (hlt : y i j < x i j) : ¬ noInversion sep x := by
  intro hno
  obtain ⟨j',hj'⟩ := row_witness x y i j (hr i) hlt
  have hltj : j < j' := by
    rcases lt_trichotomy j j' with h | h | h
    · exact h
    · subst j'; omega
    · rw [hj j' h] at hj'; omega
  obtain ⟨i',hsep,hi'⟩ := col_witness sep x y i j' (hc _ _) hj'
  have hlti : i < i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact h
    · subst i'; omega
    · rw [hi i' h] at hi'; omega
  have H := hno i i' j j' hlti hltj hsep.symm (by omega)
  omega

/-- The separator transport rectangles have at most one inversion-free table
with prescribed row and separator-column totals. -/
private theorem separator_transport_terminal_unique
    (sep : I → S) (x y : I → J → ℕ)
    (hr : ∀ i, rowTotal x i = rowTotal y i)
    (hc : ∀ s j, segCol sep x s j = segCol sep y s j)
    (hx : noInversion sep x) (hy : noInversion sep y) : x = y := by
  classical
  by_contra hne
  have hex : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  let rows := Finset.univ.filter (fun i => x i ≠ y i)
  have hrows : rows.Nonempty := Finset.filter_nonempty_iff.mpr
    (by obtain ⟨i,hi⟩ := hex; exact ⟨i,Finset.mem_univ _,hi⟩)
  let i := rows.min' hrows
  have hi_mem : i ∈ rows := Finset.min'_mem _ _
  have hi_ne : x i ≠ y i := (Finset.mem_filter.mp hi_mem).2
  have hi : ∀ i', i' < i → x i' = y i' := by
    intro i' h
    by_contra hn
    have hh : i' ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact (not_le_of_gt h) (Finset.min'_le _ _ hh)
  have hexj : ∃ j, x i j ≠ y i j := by
    by_contra! h
    exact hi_ne (funext h)
  let cols := Finset.univ.filter (fun j => x i j ≠ y i j)
  have hcols : cols.Nonempty := Finset.filter_nonempty_iff.mpr
    (by obtain ⟨j,hj⟩ := hexj; exact ⟨j,Finset.mem_univ _,hj⟩)
  let j := cols.min' hcols
  have hj_mem : j ∈ cols := Finset.min'_mem _ _
  have hj_ne : x i j ≠ y i j := (Finset.mem_filter.mp hj_mem).2
  have hj : ∀ j', j' < j → x i j' = y i j' := by
    intro j' h
    by_contra hn
    have hh : j' ∈ cols := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact (not_le_of_gt h) (Finset.min'_le _ _ hh)
  rcases lt_or_gt_of_ne hj_ne with h | h
  · exact inversion_from_first_difference sep y x
      (fun i => (hr i).symm) (fun s j => (hc s j).symm) i j
      (fun i hi' => (hi i hi').symm) (fun j hj' => (hj j hj').symm) h hy
  · exact inversion_from_first_difference sep x y hr hc i j hi hj h hx

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]
private def ind (a i : I) : ℤ := if i = a then 1 else 0
private def quadDelta (a b c d : I) (i : I) : ℤ := -ind a i - ind b i + ind c i + ind d i
private def distinct4 (a b c d : I) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
private def Quad (x y : I → ℕ) : Prop := ∃ a b c d, distinct4 a b c d ∧
  ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i

private theorem quad_unit {x y : I → ℕ} (h : Quad x y) : unitStep x y := by
  obtain ⟨a,b,c,d,⟨hab,hac,had,hbc,hbd,hcd⟩,h⟩ := h
  intro i
  have H := h i
  have hbound : -1 ≤ quadDelta a b c d i ∧ quadDelta a b c d i ≤ 1 := by
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      by_cases hc : i = c <;> by_cases hd : i = d <;>
        simp_all [quadDelta,ind] <;> omega
  omega

private theorem quad_positive_removed {x y : I → ℕ} {a b c d : I}
    (hd : distinct4 a b c d)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i) :
    0 < x a ∧ 0 < x b := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have ha := h a
  have hb := h b
  simp [quadDelta,ind,hab,hac,had] at ha
  simp [quadDelta,ind,Ne.symm hab,hbc,hbd] at hb
  omega

private theorem exists_quad (x : I → ℕ) (a b c d : I) (hd : distinct4 a b c d)
    (ha : 0 < x a) (hb : 0 < x b) :
    ∃ y : I → ℕ, ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have hn : ∀ i, 0 ≤ (x i : ℤ) + quadDelta a b c d i := by
    intro i
    by_cases h1 : i = a <;> by_cases h2 : i = b <;>
      by_cases h3 : i = c <;> by_cases h4 : i = d <;>
      simp_all [quadDelta,ind] <;> omega
  exact ⟨fun i => ((x i : ℤ) + quadDelta a b c d i).toNat,
    fun i => Int.toNat_of_nonneg (hn i)⟩

private theorem marginal_ind (f : I → T) (a : I) (t : T) :
    marginal f (ind a) t = if f a = t then 1 else 0 := by
  unfold marginal ind
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [hi]
  · simp

private theorem marginal_quad (f : I → T) (x y : I → ℕ) (a b c d : I)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i) (t : T) :
    marginal f (fun i => (y i : ℤ)) t =
    marginal f (fun i => (x i : ℤ)) t -
      (if f a = t then 1 else 0) - (if f b = t then 1 else 0) +
      (if f c = t then 1 else 0) + (if f d = t then 1 else 0) := by
  have he : (fun i => (y i : ℤ)) = fun i => (x i : ℤ) - ind a i - ind b i + ind c i + ind d i := by
    funext i; rw [h]; unfold quadDelta; ring
  have hAdd (u v : I → ℤ) : marginal f (fun i => u i + v i) t = marginal f u t + marginal f v t := by
    unfold marginal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; split <;> simp_all
  have hSub (u v : I → ℤ) : marginal f (fun i => u i - v i) t = marginal f u t - marginal f v t := by
    unfold marginal
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; split <;> simp_all
  rw [he,hAdd,hAdd,hSub,hSub]
  simp only [marginal_ind]

private theorem separator_match (f : I → T) (x y : I → ℕ) (a b c d : I)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i)
    (hm : ∀ t, marginal f (fun i => (x i : ℤ)) t = marginal f (fun i => (y i : ℤ)) t) :
    (f a = f c ∧ f b = f d) ∨ (f a = f d ∧ f b = f c) := by
  have H (t : T) := (hm t).trans (marginal_quad f x y a b c d h t)
  by_cases hac : f a = f c
  · left; refine ⟨hac,?_⟩
    by_contra hbd
    have ht := H (f b)
    rw [← hac] at ht
    simp [Ne.symm hbd] at ht
    omega
  · right
    have had : f a = f d := by
      by_contra hn
      have ht := H (f a)
      simp [Ne.symm hac,Ne.symm hn] at ht
      split at ht <;> omega
    refine ⟨had,?_⟩
    by_contra hbc
    have ht := H (f b)
    rw [← had] at ht
    simp [Ne.symm hbc] at ht
    omega

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
variable {I : Type*} [LinearOrder I]

private theorem quad_down_of_first {x y : I → ℕ} {a b c d : I} (hd : distinct4 a b c d)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i)
    (hab : a < b) (hac : a < c) (had : a < d) : lexDown x y := by
  refine ⟨a,?_,?_⟩
  · intro i hi
    have hi1 : i ≠ a := ne_of_lt hi
    have hi2 : i ≠ b := ne_of_lt (lt_trans hi hab)
    have hi3 : i ≠ c := ne_of_lt (lt_trans hi hac)
    have hi4 : i ≠ d := ne_of_lt (lt_trans hi had)
    have H := h i
    simp [quadDelta,ind,hi1,hi2,hi3,hi4] at H
    exact_mod_cast H
  · have H := h a
    simp [quadDelta,ind,ne_of_lt hab,ne_of_lt hac,ne_of_lt had] at H
    omega

private theorem quad_earliest {x y : I → ℕ} {a b c d : I} (hd : distinct4 a b c d)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta a b c d i)
    (hx : lexDown x y) :
    (a < b ∧ a < c ∧ a < d) ∨ (b < a ∧ b < c ∧ b < d) := by
  obtain ⟨r,hr,hlt⟩ := hx
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have hRa : r = a ∨ r = b := by
    by_contra! hn
    have H := h r
    have hnon : 0 ≤ ind c r + ind d r := by
      unfold ind; split <;> split <;> omega
    simp only [quadDelta,ind,hn.1,hn.2,if_false,neg_zero,zero_sub,sub_zero] at H
    unfold ind at hnon
    omega
  have hchangeA : x a ≠ y a := by
    have H := h a; simp [quadDelta,ind,hab,hac,had] at H; omega
  have hchangeB : x b ≠ y b := by
    have H := h b; simp [quadDelta,ind,Ne.symm hab,hbc,hbd] at H; omega
  have hchangeC : x c ≠ y c := by
    have H := h c; simp [quadDelta,ind,Ne.symm hac,Ne.symm hbc,hcd] at H; omega
  have hchangeD : x d ≠ y d := by
    have H := h d; simp [quadDelta,ind,Ne.symm had,Ne.symm hbd,Ne.symm hcd] at H; omega
  have hge (i : I) (hi : x i ≠ y i) : r ≤ i := by
    by_contra! hlt
    exact hi (hr i hlt).symm
  rcases hRa with rfl | rfl
  · exact Or.inl ⟨lt_of_le_of_ne (hge b hchangeB) hab,lt_of_le_of_ne (hge c hchangeC) hac,
      lt_of_le_of_ne (hge d hchangeD) had⟩
  · exact Or.inr ⟨lt_of_le_of_ne (hge a hchangeA) hab.symm,lt_of_le_of_ne (hge c hchangeC) hbc,
      lt_of_le_of_ne (hge d hchangeD) hbd⟩

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {I J S K T : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
 [DecidableEq S] [DecidableEq T]

private def goodStep (lab : K → I → T) (x y : I → ℕ) : Prop :=
  Quad x y ∧ sameMargins lab x y ∧ lexDown x y

private def UniqueTerm (lab : K → I → T) : Prop :=
  ∀ x y, terminal (goodStep lab) x → terminal (goodStep lab) y →
    sameMargins lab x y → x = y

private abbrev Cells (I J : Type*) := Lex (I × J)
private def cell (i : I) (j : J) : Cells I J := toLex (i,j)
private def curry (x : Cells I J → ℕ) (i : I) (j : J) : ℕ := x (cell i j)

private def project (x : Cells I J → ℕ) : I → ℕ := rowTotal (curry x)

private def leafLab (lab : K → I → T) (sep : I → S) :
    Sum K Unit → Cells I J → Sum T (S × J)
  | .inl k, p => .inl (lab k (ofLex p).1)
  | .inr _, p => .inr (sep (ofLex p).1,(ofLex p).2)

private theorem old_margins (lab : K → I → T) (sep : I → S) (x : Cells I J → ℕ)
    (k : K) (t : T) :
    margins (leafLab (J:=J) lab sep) x (.inl k) (.inl t) =
      margins lab (project x) k t := by
  classical
  unfold margins marginal
  rw [Fintype.sum_equiv ofLex _ (fun p : I × J =>
    if lab k p.1 = t then (x (toLex p) : ℤ) else 0)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : lab k i = t
    · simp [h,project,rowTotal,curry,cell]
    · simp [h]
  · intro p; simp [leafLab]

private theorem new_margins (lab : K → I → T) (sep : I → S) (x : Cells I J → ℕ)
    (s : S) (j : J) :
    margins (leafLab lab sep) x (.inr ()) (.inr (s,j)) =
      (segCol sep (curry x) s j : ℤ) := by
  classical
  unfold margins marginal
  rw [Fintype.sum_equiv ofLex _ (fun p : I × J =>
    if sep p.1 = s ∧ p.2 = j then (x (toLex p) : ℤ) else 0)]
  · rw [Fintype.sum_prod_type]
    unfold segCol
    push_cast
    apply Finset.sum_congr rfl; intro i _
    by_cases h : sep i = s <;> simp [h,curry,cell]
  · intro p; simp [leafLab]

private theorem row_quad (x y : Cells I J → ℕ)
    (a b c d : I) (u v w z : J)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) + quadDelta (cell a u) (cell b v) (cell c w) (cell d z) i) :
    ∀ i, (project y i : ℤ) = (project x i : ℤ) + quadDelta a b c d i := by
  classical
  intro i
  unfold project rowTotal curry
  push_cast
  simp_rw [h]
  simp only [quadDelta,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  have hs (a : I) (u : J) : (∑ j, ind (cell a u) (cell i j)) = ind a i := by
    by_cases hi : i = a
    · subst i; simp [ind,cell]
    · simp [ind,cell,hi]
  rw [hs,hs,hs,hs]

private theorem leaf_same_iff (lab : K → I → T) (sep : I → S)
    (x y : Cells I J → ℕ) :
    sameMargins (leafLab lab sep) x y ↔ sameMargins lab (project x) (project y) ∧
      ∀ s j, segCol sep (curry x) s j = segCol sep (curry y) s j := by
  constructor
  · intro h; refine ⟨?_,?_⟩
    · intro k t; simpa only [old_margins] using h (.inl k) (.inl t)
    · intro s j
      have hh := h (.inr ()) (.inr (s,j))
      rw [new_margins,new_margins] at hh
      exact_mod_cast hh
  · rintro ⟨h1,h2⟩ k t
    cases k <;> cases t
    · simpa only [old_margins] using h1 _ _
    · simp [margins,marginal,leafLab]
    · simp [margins,marginal,leafLab]
    · rename_i h j
      cases h; obtain ⟨s,j⟩ := j
      rw [new_margins,new_margins,h2]

private theorem lift_sep_preserve
    (lab : K → I → T) (sep : I → S) (x y : Cells I J → ℕ)
    (a b c d : I) (u v : J)
    (hac : sep a = sep c) (hbd : sep b = sep d)
    (h : ∀ i, (y i : ℤ) = (x i : ℤ) +
      quadDelta (cell a u) (cell b v) (cell c u) (cell d v) i) :
    ∀ s j, segCol sep (curry x) s j = segCol sep (curry y) s j := by
  intro s j
  have H := marginal_quad (leafLab lab sep (.inr ())) x y
    (cell a u) (cell b v) (cell c u) (cell d v) h (.inr (s,j))
  change margins (leafLab lab sep) y (.inr ()) (.inr (s,j)) =
    margins (leafLab lab sep) x (.inr ()) (.inr (s,j)) - _ - _ + _ + _ at H
  rw [new_margins,new_margins] at H
  have h1 : leafLab lab sep (.inr ()) (cell a u) = leafLab lab sep (.inr ()) (cell c u) := by
    change Sum.inr (sep a,u) = Sum.inr (sep c,u)
    rw [hac]
  have h2 : leafLab lab sep (.inr ()) (cell b v) = leafLab lab sep (.inr ()) (cell d v) := by
    change Sum.inr (sep b,v) = Sum.inr (sep d,v)
    rw [hbd]
  rw [h1,h2] at H
  omega


private theorem cell_lt_of_row {a b : I} (h : a < b) (u v : J) :
    cell a u < cell b v := by
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem cell_lt_of_col (a : I) {u v : J} (h : u < v) :
    cell a u < cell a v := by
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)

private theorem cell_ne_of_row {a b : I} (h : a ≠ b) (u v : J) :
    cell a u ≠ cell b v := by
  intro he
  exact h (congrArg (fun p => (ofLex p).1) he)

private theorem row_pos (x : Cells I J → ℕ) (i : I) (h : 0 < project x i) :
    ∃ j, 0 < x (cell i j) := by
  classical
  by_contra! hn
  have hzero : ∀ j, x (cell i j) = 0 := fun j => by have hh := hn j; omega
  simp [project,rowTotal,curry,hzero] at h

private theorem lift_matched_step (lab : K → I → T) (sep : I → S)
    (x : Cells I J → ℕ) (y : I → ℕ) (a b c d : I)
    (hd : distinct4 a b c d)
    (hq : ∀ i, (y i : ℤ) = (project x i : ℤ) + quadDelta a b c d i)
    (hm : sameMargins lab (project x) y)
    (hl : lexDown (project x) y)
    (hac : sep a = sep c) (hbd : sep b = sep d) :
    ∃ x', goodStep (leafLab lab sep) x x' := by
  have hp := quad_positive_removed hd hq
  obtain ⟨u,hu⟩ := row_pos x a hp.1
  obtain ⟨v,hv⟩ := row_pos x b hp.2
  have hd' : distinct4 (cell a u) (cell b v) (cell c u) (cell d v) :=
    ⟨cell_ne_of_row hd.1 _ _,cell_ne_of_row hd.2.1 _ _,
      cell_ne_of_row hd.2.2.1 _ _,cell_ne_of_row hd.2.2.2.1 _ _,
      cell_ne_of_row hd.2.2.2.2.1 _ _,cell_ne_of_row hd.2.2.2.2.2 _ _⟩
  obtain ⟨x',hx'⟩ := exists_quad x (cell a u) (cell b v) (cell c u) (cell d v) hd' hu hv
  have hproj : project x' = y := by
    funext i
    have H := row_quad x x' a b c d u v u v hx' i
    have H' := hq i
    omega
  refine ⟨x',⟨cell a u, cell b v, cell c u, cell d v, hd',hx'⟩,?_,?_⟩
  · exact (leaf_same_iff lab sep x x').mpr ⟨by rw [hproj]; exact hm,
      lift_sep_preserve lab sep x x' a b c d u v hac hbd hx'⟩
  · rcases quad_earliest hd hq hl with h | h
    · exact quad_down_of_first hd' hx' (cell_lt_of_row h.1 _ _)
        (cell_lt_of_row h.2.1 _ _) (cell_lt_of_row h.2.2 _ _)
    · have hd'' : distinct4 (cell b v) (cell a u) (cell c u) (cell d v) :=
        ⟨hd'.1.symm,hd'.2.2.2.1,hd'.2.2.2.2.1,hd'.2.1,hd'.2.2.1,hd'.2.2.2.2.2⟩
      have he (i : Cells I J) :
          (x' i : ℤ) = (x i : ℤ) + quadDelta (cell b v) (cell a u) (cell c u) (cell d v) i := by
        rw [hx']
        unfold quadDelta; ring
      exact quad_down_of_first hd'' he (cell_lt_of_row h.1 _ _)
        (cell_lt_of_row h.2.1 _ _) (cell_lt_of_row h.2.2 _ _)

private theorem terminal_projects (lab : K → I → T) (sep : I → S)
    (hsep : ∀ x y, sameMargins lab x y → ∀ t,
      marginal sep (fun i => (x i : ℤ)) t = marginal sep (fun i => (y i : ℤ)) t)
    (x : Cells I J → ℕ) (hx : terminal (goodStep (leafLab lab sep)) x) :
    terminal (goodStep lab) (project x) := by
  intro y hy
  obtain ⟨⟨a,b,c,d,hd,hq⟩,hm,hl⟩ := hy
  rcases separator_match sep (project x) y a b c d hq (hsep _ _ hm) with h | h
  · obtain ⟨x',hs⟩ := lift_matched_step lab sep x y a b c d hd hq hm hl h.1 h.2
    exact hx x' hs
  · have hd' : distinct4 a b d c :=
      ⟨hd.1,hd.2.2.1,hd.2.1,hd.2.2.2.2.1,hd.2.2.2.1,hd.2.2.2.2.2.symm⟩
    have hq' (i : I) : (y i : ℤ) = (project x i : ℤ) + quadDelta a b d c i := by
      rw [hq]; unfold quadDelta; ring
    obtain ⟨x',hs⟩ := lift_matched_step lab sep x y a b d c hd' hq' hm hl h.1 h.2
    exact hx x' hs

private theorem terminal_no_inversion (lab : K → I → T) (sep : I → S)
    (x : Cells I J → ℕ) (hx : terminal (goodStep (leafLab lab sep)) x) :
    noInversion sep (curry x) := by
  intro a b u v hab huv hsep ha
  by_contra hb
  have hv : 0 < x (cell b v) := by
    change x (cell b v) ≠ 0 at hb
    omega
  have hu : 0 < x (cell a u) := ha
  have hd : distinct4 (cell a u) (cell b v) (cell b u) (cell a v) :=
    ⟨cell_ne_of_row hab.ne _ _,cell_ne_of_row hab.ne _ _,
      (cell_lt_of_col a huv).ne,(cell_lt_of_col b huv).ne.symm,
      cell_ne_of_row hab.ne.symm _ _,cell_ne_of_row hab.ne.symm _ _⟩
  obtain ⟨y,hy⟩ := exists_quad x (cell a u) (cell b v) (cell b u) (cell a v) hd hu hv
  have hproj : project x = project y := by
    funext i
    have H := row_quad x y a b b a u v u v hy i
    unfold quadDelta at H
    omega
  have hsame := (leaf_same_iff lab sep x y).mpr
    ⟨by rw [← hproj]; intro k t; rfl,
      lift_sep_preserve lab sep x y a b b a u v hsep hsep.symm hy⟩
  have hl := quad_down_of_first hd hy (cell_lt_of_row hab _ _)
    (cell_lt_of_row hab _ _) (cell_lt_of_col a huv)
  exact hx y ⟨⟨_,_,_,_,hd,hy⟩,hsame,hl⟩

/-- Actual categorical leaf gluing preserves unique pure-lex irreducibles.
The separator equality hypothesis is the standard containment in an earlier
facet, expressed as preservation under the old actual marginal system. -/
private theorem actual_leaf_glue_unique (lab : K → I → T) (sep : I → S)
    (hsep : ∀ x y, sameMargins lab x y → ∀ t,
      marginal sep (fun i => (x i : ℤ)) t = marginal sep (fun i => (y i : ℤ)) t)
    (hu : UniqueTerm lab) : UniqueTerm (leafLab (J:=J) lab sep) := by
  intro x y hx hy hm
  obtain ⟨hr,hc⟩ := (leaf_same_iff lab sep x y).mp hm
  have hpr := hu _ _ (terminal_projects lab sep hsep x hx) (terminal_projects lab sep hsep y hy) hr
  have hrows : ∀ i, rowTotal (curry x) i = rowTotal (curry y) i := fun i => congrFun hpr i
  have hcurr := separator_transport_terminal_unique sep _ _ hrows hc
    (terminal_no_inversion lab sep x hx) (terminal_no_inversion lab sep y hy)
  funext p
  obtain ⟨i,j⟩ := ofLex p
  have H := congrFun (congrFun hcurr (ofLex p).1) (ofLex p).2
  exact H

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {I K T S : Type*} [Fintype I] [Fintype T] [DecidableEq T] [DecidableEq S]

private theorem marginal_comp (f : I → T) (g : T → S) (x : I → ℤ) (s : S) :
    marginal (g ∘ f) x s = ∑ t, if g t = s then marginal f x t else 0 := by
  classical
  unfold marginal
  have he (t : T) : (if g t = s then (∑ i, if f i = t then x i else 0) else 0) =
    ∑ i, if f i = t ∧ g t = s then x i else 0 := by
    by_cases h : g t = s <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp [Function.comp_def]
  · intro t _ ht; simp [Ne.symm ht]
  · simp

private theorem factor_separator_preserved (lab : K → I → T) (k : K) (g : T → S)
    (x y : I → ℕ) (h : sameMargins lab x y) (s : S) :
    marginal (g ∘ lab k) (fun i => (x i : ℤ)) s =
      marginal (g ∘ lab k) (fun i => (y i : ℤ)) s := by
  rw [marginal_comp,marginal_comp]
  apply Finset.sum_congr rfl
  intro t _
  have H := h k t
  unfold margins at H
  rw [H]

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval

namespace D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

/-- A finite categorical table model. Its carrier order is the declared cell
order, and each facet label maps a literal cell to one categorical readout. -/
structure Model where
  I : Type
  K : Type
  T : Type
  iFin : Fintype I
  iOrder : LinearOrder I
  tFin : Fintype T
  tDec : DecidableEq T
  lab : K → I → T

def Model.base (I : Type) [Fintype I] [LinearOrder I] : Model where
  I := I
  K := Unit
  T := I
  iFin := inferInstance
  iOrder := inferInstance
  tFin := inferInstance
  tDec := inferInstance
  lab := fun _ i => i

def Model.attach (M : Model) (J S : Type) [Fintype J] [LinearOrder J]
    [Fintype S] [DecidableEq S] (k : M.K) (g : M.T → S) : Model := by
  letI := M.iFin
  letI := M.iOrder
  letI := M.tFin
  letI := M.tDec
  exact {
    I := Cells M.I J
    K := M.K ⊕ Unit
    T := M.T ⊕ S × J
    iFin := inferInstance
    iOrder := inferInstance
    tFin := inferInstance
    tDec := inferInstance
    lab := leafLab M.lab (g ∘ M.lab k) }

/-- Running-intersection presentations start at one full facet, then attach
new Cartesian coordinates along a separator which is a readout of one
earlier facet. Empty separators are represented by constant readouts. -/
inductive Running : Model → Prop
  | base (I : Type) [Fintype I] [LinearOrder I] : Running (Model.base I)
  | attach {M : Model} (h : Running M) (J S : Type) [Fintype J] [LinearOrder J]
      [Fintype S] [DecidableEq S] (k : M.K) (g : M.T → S) :
        Running (Model.attach M J S k g)

private def Model.unique (M : Model) : Prop :=
  @UniqueTerm M.I M.K M.T M.iFin M.iOrder M.tDec M.lab

def Model.sequentialInterval (M : Model) : Prop := by
  letI := M.iFin
  letI := M.iOrder
  letI := M.tDec
  exact ∀ (x y : M.I → ℕ), sameMargins M.lab x y → ∀ c : M.I,
    (∀ i < c, x i = y i) → ∀ m : ℕ, x c ≤ m → m ≤ y c →
      ∃ z, sameMargins M.lab x z ∧ (∀ i < c, z i = x i) ∧ z c = m

private theorem base_unique (I : Type) [Fintype I] [LinearOrder I] :
    (Model.base I).unique := by
  change UniqueTerm (fun (_ : Unit) (i : I) => i)
  intro x y _ _ h
  funext i
  have H := h () i
  change marginal id (fun i => (x i : ℤ)) i = marginal id (fun i => (y i : ℤ)) i at H
  simpa [marginal] using H

private theorem running_unique {M : Model} (h : Running M) : M.unique := by
  induction h with
  | base I => exact base_unique I
  | @attach M h J S jFin jOrder sFin sDec k g ih =>
    letI := M.iFin
    letI := M.iOrder
    letI := M.tFin
    letI := M.tDec
    exact actual_leaf_glue_unique M.lab (g ∘ M.lab k)
      (fun x y hm t => factor_separator_preserved M.lab k g x y hm t) ih

/-- Full sequential interval theorem for arbitrary finite running-intersection
categorical presentations, with the recursively constructed pure lex order. -/
theorem actual_running_sequential_interval {M : Model} (h : Running M) :
    M.sequentialInterval := by
  letI := M.iFin
  letI := M.iOrder
  letI := M.tDec
  exact actual_sequential_interval_of_unique_terminal M.lab (goodStep M.lab)
    (fun x y h => h.2.2) (fun x y h => h.2.1) (fun x y h => quad_unit h.1)
    (running_unique h)

end D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval
#print axioms D5.S3.Combinatorics.Probability.GraphicalModels.CategoricalSequentialInterval.actual_running_sequential_interval
