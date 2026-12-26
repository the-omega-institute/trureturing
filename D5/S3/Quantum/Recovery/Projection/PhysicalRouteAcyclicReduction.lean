/- GID: D5/S3/Quantum/Recovery/Projection/PhysicalRouteAcyclicReduction
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/PhysicalRouteAcyclicReduction
   mirror-E: none(waiver:physical-route-acyclic-reduction)
   anchors: []
   utility: none
   digest: Actual mixed reference rank route-budget redistribution and diagonally symmetrizable row gate. -/
import D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.PhysicalRouteAcyclicReduction
open IncidenceRecoveryCone SymmetricRowRisk ReferenceRiskGrowth
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Literal physical source column mass of an effective row, with the
protected unequal integer Schmidt/depolarized denominators. -/
def physicalColumn (N : J → I → ℕ) (k : ℕ) (j : J)
    (B : I → I → ℝ) (i : I) : ℝ :=
  ∑ l, referenceDenom N k j l i * B l i

/-- A cycle refund in the actual effective row. The same physical
mass is removed and restored for each source. -/
def mixedRefund (N : J → I → ℕ) (k : ℕ) (j : J) (α : ℝ)
    (σ : Equiv.Perm I) (B : I → I → ℝ) (l i : I) : ℝ :=
  B l i + (if l=i then (if σ i=i then 0 else α/(N j i : ℝ)) /
      referenceDenom N k j i i else 0) -
    (if l=σ i then (if σ i=i then 0 else α/(N j i : ℝ)) /
      referenceDenom N k j l i else 0)

/-- The actual mixed-rank cycle move preserves every source's
physical column mass, changes only its own and designated cross
entry, remains nonnegative, and deletes an attained arc. -/
theorem actual_mixed_rank_refund_budget
    (N : J → I → ℕ) (k : ℕ) (j : J) (α : ℝ)
    (σ : Equiv.Perm I) (B : I → I → ℝ)
    (hn : ∀ i, 0 < N j i) (hk : 0 < k) (ha : 0 < α)
    (hB : ∀ l i, 0 ≤ B l i)
    (hrem : ∀ i, σ i≠i →
      α/(N j i : ℝ)/referenceDenom N k j (σ i) i ≤ B (σ i) i)
    (hattain : ∃ i, σ i≠i ∧
      α/(N j i : ℝ)/referenceDenom N k j (σ i) i = B (σ i) i) :
    (∀ l i, 0 ≤ mixedRefund N k j α σ B l i) ∧
    (∀ i, physicalColumn N k j (mixedRefund N k j α σ B) i =
      physicalColumn N k j B i) ∧
    (∃ i, σ i≠i ∧ mixedRefund N k j α σ B (σ i) i=0) ∧
    (∀ l i, l≠i → l≠σ i → mixedRefund N k j α σ B l i=B l i) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro l i
    by_cases hs : σ i=i
    · simp [mixedRefund,hs,hB]
    · by_cases hli : l=i
      · subst l
        have hN : 0 < (N j i : ℝ) := by exact_mod_cast hn i
        simp only [mixedRefund,if_pos rfl,if_neg hs,if_neg (Ne.symm hs),sub_zero]
        exact add_nonneg (hB _ _) (div_nonneg (div_nonneg ha.le hN.le)
          ((denom_compare N k k hk le_rfl j i i (hn i)).1).le)
      · by_cases hl : l=σ i
        · subst l
          simpa [mixedRefund,hs] using sub_nonneg.mpr (hrem i hs)
        · simpa [mixedRefund,hli,hl] using hB l i
  · intro i
    let a : ℝ := if σ i=i then 0 else α/(N j i : ℝ)
    have hterm (l : I) :
        referenceDenom N k j l i * mixedRefund N k j α σ B l i =
        referenceDenom N k j l i * B l i +
        (if l=i then a else 0) - (if l=σ i then a else 0) := by
      by_cases hli : l=i
      · subst l
        by_cases hs : σ i=i
        · simp [mixedRefund,a,hs]
        · simp only [mixedRefund,a,hs,if_false,if_true,Ne.symm hs,sub_zero]
          field_simp [((denom_compare N k k hk le_rfl j i i (hn i)).1).ne'] <;> ring
      · by_cases hl : l=σ i
        · subst l
          simp only [mixedRefund,a,hli,if_false,if_true,zero_add,add_zero]
          field_simp [((denom_compare N k k hk le_rfl j (σ i) i (hn (σ i))).1).ne'] <;> ring
        · simp [mixedRefund,a,hli,hl]
    unfold physicalColumn
    simp_rw [hterm,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp
  · obtain ⟨i,hi,he⟩ := hattain
    refine ⟨i,hi,?_⟩
    simp [mixedRefund,hi,he]
  · intro l i hli hl
    simp [mixedRefund,hli,hl]

/-- Exact return change of the mixed physical refund, evaluated at
the normalized reciprocal-partner form. No claim about arbitrary
unmatched p,q. -/
theorem actual_mixed_rank_reciprocal_return
    (N : J → I → ℕ) (k : ℕ) (j : J) (α L : ℝ)
    (σ : Equiv.Perm I) (B : I → I → ℝ) (p b : I → ℝ)
    (hn : ∀ i,0<N j i) (hk : 0<k) (hL : 0<L)
    (hb : ∀ i,0<b i) :
    let z := fun i => p i/((N j i : ℝ)*b i)
    let g := fun i => (k : ℝ)/min (N j i : ℝ) (k : ℝ)
    let q := fun i => p i/(L*(b i)^2)
    bilinear (mixedRefund N k j α σ B) p q - bilinear B p q =
      α/((k : ℝ)*L) *
      ∑ i, if σ i=i then 0 else g i*(z i)^2-z i*z (σ i)*(b i/b (σ i)) := by
  classical
  dsimp only
  have hK : 0<(k:ℝ) := by exact_mod_cast hk
  have hN (i : I) : 0<(N j i:ℝ) := by exact_mod_cast hn i
  have hmin (i : I) : 0<min (N j i:ℝ) (k:ℝ) := lt_min (hN i) hK
  have hswap (C : I → I → ℝ) :
      bilinear C p (fun l => p l/(L*(b l)^2)) =
        ∑ i,∑ l,C l i*p i*(p l/(L*(b l)^2)) := by
    unfold bilinear
    exact Finset.sum_comm
  rw [hswap,hswap]
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib]
  have he (l : I) :
      mixedRefund N k j α σ B l i*p i*(p l/(L*(b l)^2)) -
        B l i*p i*(p l/(L*(b l)^2)) =
      (if l=i then (if σ i=i then 0 else α/(N j i:ℝ)) /
        referenceDenom N k j i i * p i*(p l/(L*(b l)^2)) else 0) -
      (if l=σ i then (if σ i=i then 0 else α/(N j i:ℝ)) /
        referenceDenom N k j l i * p i*(p l/(L*(b l)^2)) else 0) := by
    by_cases hσ : σ i = i
    · simp [mixedRefund,hσ]
    · by_cases hli : l=i <;> by_cases hl : l=σ i <;>
        simp [mixedRefund,hli,hl,hσ,Ne.symm hσ] <;> ring
  simp_rw [he,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases hs : σ i=i
  · simp [hs]
  · simp only [hs,if_false,referenceDenom,ite_true,Ne.symm hs]
    field_simp [(hK.ne'),(hN i).ne',(hN (σ i)).ne',(hmin i).ne',
      hL.ne',(hb i).ne',(hb (σ i)).ne'] <;> ring

/- The actual balanced row construction, independent of reciprocal qstar. -/
def similarity (w : I → ℝ) (t : ℝ) (B : I → I → ℝ) (l i : I) : ℝ :=
  (w i/w l)*(t+B l i)

def floor (w : I → ℝ) (t : ℝ) (l i : I) : ℝ :=
  t*max (w l/w i) (w i/w l)

def freed (w : I → ℝ) (t : ℝ) (B : I → I → ℝ) (l i : I) : ℝ :=
  if l=i then 0 else similarity w t B l i-floor w t l i

def balancedRefund (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ) (l i : I) : ℝ :=
  B l i + (if l=i then ∑ h, freed w t B h i *
      (referenceDenom N k j h i/referenceDenom N k j i i)*(w h/w i)
      else 0) - freed w t B l i*(w l/w i)

private theorem freed_symm (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hs : ∀ i l, similarity w t B l i=similarity w t B i l) :
    ∀ i l, freed w t B l i=freed w t B i l := by
  intro i l
  by_cases h : l=i
  · simp [h]
  · simp [freed,h,Ne.symm h,hs i l,floor,max_comm]

private theorem freed_nonneg (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hw : ∀ i,0<w i) (ht : 0≤t) (hB : ∀ l i,0≤B l i)
    (hs : ∀ i l,similarity w t B l i=similarity w t B i l) :
    ∀ l i,0≤freed w t B l i := by
  intro l i
  by_cases h : l=i
  · simp [freed,h]
  · simp only [freed,h,if_false,floor]
    apply sub_nonneg.mpr
    by_cases hmax : w l/w i≤w i/w l
    · rw [max_eq_right hmax]
      unfold similarity
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hB l i))
        (div_nonneg (hw i).le (hw l).le)
    · rw [max_eq_left (le_of_not_ge hmax),hs i l]
      unfold similarity
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hB i l))
        (div_nonneg (hw l).le (hw i).le)

/-- Exact minimal off-diagonal threshold forced by a positive
diagonal similarity. -/
private theorem balanced_cross (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ) (hw : ∀ i,0<w i)
    (ht : 0≤t) {l i : I} (h : l≠i) :
    balancedRefund N k j w t B l i=t*max 0 ((w l/w i)^2-1) := by
  simp only [balancedRefund,h,if_false,add_zero,freed,similarity,floor]
  by_cases hl : w l≤w i
  · have h1 : w l/w i≤1 := (div_le_one (hw i)).2 hl
    have h2 : 1≤w i/w l := (le_div_iff₀ (hw l)).2 (by simpa using hl)
    have hsq : (w l/w i)^2-1≤0 := by
      have H := mul_nonneg (sub_nonneg.mpr h1)
        (add_nonneg zero_le_one (div_nonneg (hw l).le (hw i).le))
      nlinarith only [H]
    rw [max_eq_right (h1.trans h2),max_eq_left hsq]
    field_simp [(hw l).ne',(hw i).ne'] <;> ring
  · have h1 : 1≤w l/w i := (le_div_iff₀ (hw i)).2 (by linarith)
    have h2 : w i/w l≤1 := (div_le_one (hw l)).2 (by linarith)
    rw [max_eq_left (h2.trans h1),max_eq_right (by nlinarith only [h1,sq_nonneg (w l/w i-1)])]
    field_simp [(hw l).ne',(hw i).ne'] <;> ring

private theorem balanced_column (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hn : ∀ i,0<N j i) (hk : 0<k) (i : I) :
    physicalColumn N k j (balancedRefund N k j w t B) i =
      physicalColumn N k j B i := by
  classical
  have he (l : I) :
      referenceDenom N k j l i*balancedRefund N k j w t B l i =
        referenceDenom N k j l i*B l i +
        (if l=i then ∑ h,referenceDenom N k j h i*freed w t B h i*(w h/w i) else 0) -
        referenceDenom N k j l i*freed w t B l i*(w l/w i) := by
    by_cases h : l=i
    · subst l
      simp only [balancedRefund,if_true,freed,sub_zero,mul_zero,zero_mul]
      rw [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      field_simp [((denom_compare N k k hk le_rfl j i i (hn i)).1).ne'] <;> ring
    · simp only [balancedRefund,h,if_false,add_zero,mul_sub]
      ring
  unfold physicalColumn
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

private theorem balanced_similarity_change (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ) (hw : ∀ i,0<w i)
    (l i : I) :
    similarity w t (balancedRefund N k j w t B) l i =
      similarity w t B l i +
        (if l=i then ∑ h,freed w t B h i *
          (referenceDenom N k j h i/referenceDenom N k j i i)*(w h/w i)
          else 0) - freed w t B l i := by
  by_cases h : l=i
  · subst l
    simp [similarity,balancedRefund,freed,(hw i).ne'] <;> ring
  · simp only [similarity,balancedRefund,h,if_false,add_zero]
    field_simp [(hw i).ne',(hw l).ne'] <;> ring

private theorem balanced_quadratic_gain (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hn : ∀ i,0<N j i) (hk : 0<k) (hw : ∀ i,0<w i)
    (ht : 0≤t) (hB : ∀ l i,0≤B l i)
    (hs : ∀ i l,similarity w t B l i=similarity w t B i l) (z : I → ℝ) :
    bilinear (similarity w t B) z z ≤
      bilinear (similarity w t (balancedRefund N k j w t B)) z z := by
  classical
  let c := freed w t B
  let h := fun i => (N j i:ℝ)*w i
  let g := fun i => (k:ℝ)/min (N j i:ℝ) (k:ℝ)
  have hK : 0<(k:ℝ) := by exact_mod_cast hk
  have hN (i : I) : 0<(N j i:ℝ) := by exact_mod_cast hn i
  have hh (i : I) : 0<h i := mul_pos (hN i) (hw i)
  have hmin (i : I) : 0<min (N j i:ℝ) (k:ℝ) := lt_min (hN i) hK
  have hg (i : I) : 1≤g i := (le_div_iff₀ (hmin i)).2 (by simpa using min_le_right (N j i:ℝ) (k:ℝ))
  have hc (l i : I) : 0≤c l i := freed_nonneg w t B hw ht hB hs l i
  have hcs (l i : I) : c l i=c i l := freed_symm w t B hs i l
  have hf (l i : I) :
      c l i*(referenceDenom N k j l i/referenceDenom N k j i i)*(w l/w i) =
      c l i*g i*(h l/h i) := by
    by_cases he : l=i
    · subst l
      simp [c,freed]
    · simp only [referenceDenom,ite_true,if_neg (Ne.symm he),g,h]
      field_simp [(hN i).ne',(hmin i).ne',(hw i).ne'] <;> ring
  have H (l i : I) :
      c l i*(g i*(h l/h i)*(z i)^2+g l*(h i/h l)*(z l)^2-2*z i*z l) ≥ 0 := by
    apply mul_nonneg (hc l i)
    have h0 : 0≤(h l/h i)*(z i)^2+(h i/h l)*(z l)^2-2*z i*z l := by
      have he : (h l/h i)*(z i)^2+(h i/h l)*(z l)^2-2*z i*z l =
          (h l*z i-h i*z l)^2/(h i*h l) := by
        field_simp [(hh i).ne',(hh l).ne'] <;> ring
      rw [he]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (hh i).le (hh l).le)
    have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg i))
      (div_nonneg (hh l).le (hh i).le)) (sq_nonneg (z i))
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg l))
      (div_nonneg (hh i).le (hh l).le)) (sq_nonneg (z l))
    nlinarith only [h0,h1,h2]
  let S : ℝ := ∑ i,∑ l,c l i*(g i*(h l/h i)*(z i)^2-z i*z l)
  have hS : 0≤S := by
    have ha : 0≤∑ i,∑ l,c l i*(g i*(h l/h i)*(z i)^2+
        g l*(h i/h l)*(z l)^2-2*z i*z l) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => H l i
    have he (l i : I) :
        c l i*(g i*(h l/h i)*(z i)^2+g l*(h i/h l)*(z l)^2-2*z i*z l) =
        c l i*(g i*(h l/h i)*(z i)^2-z i*z l)+
        c i l*(g l*(h i/h l)*(z l)^2-z l*z i) := by
      rw [hcs i l]; ring
    have hswap : (∑ i,∑ l,c i l*(g l*(h i/h l)*(z l)^2-z l*z i))=S := by
      unfold S
      exact Finset.sum_comm
    simp_rw [he,Finset.sum_add_distrib] at ha
    rw [hswap] at ha
    change 0≤S+S at ha
    linarith
  have hchange : bilinear (similarity w t (balancedRefund N k j w t B)) z z -
      bilinear (similarity w t B) z z = S := by
    have hswap (C : I → I → ℝ) :
        bilinear C z z = ∑ i,∑ l,C l i*z i*z l := by
      unfold bilinear
      exact Finset.sum_comm
    rw [hswap,hswap]
    rw [←Finset.sum_sub_distrib]
    unfold S
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_sub_distrib]
    have he (l : I) :
        similarity w t (balancedRefund N k j w t B) l i*z i*z l-
          similarity w t B l i*z i*z l =
          (if l=i then (∑ l', c l' i*g i*(h l'/h i))*z i*z l else 0)-c l i*z i*z l := by
      rw [balanced_similarity_change N k j w t B hw]
      change _ = _
      simp_rw [show (∑ h',freed w t B h' i *
          (referenceDenom N k j h' i/referenceDenom N k j i i)*(w h'/w i)) =
          ∑ h',c h' i*g i*(h h'/h i) by exact Finset.sum_congr rfl (fun l _ => hf l i)]
      by_cases hl : l=i <;> simp [hl,c] <;> ring
    simp_rw [he,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  linarith

private theorem quartic_similarity (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hw : ∀ i,0<w i) (x y : I → ℝ) :
    rowQuartic t B x y =
      rowQuartic 0 (similarity w t B)
        (fun i => x i/Real.sqrt (w i)) (fun i => y i*Real.sqrt (w i)) := by
  have hs (i : I) : 0<Real.sqrt (w i) := Real.sqrt_pos.2 (hw i)
  have he (l i : I) :
      (similarity w t B l i)*(x i/Real.sqrt (w i))^2*
        (y l*Real.sqrt (w l))^2 = (t+B l i)*(x i)^2*(y l)^2 := by
    unfold similarity
    rw [div_pow,mul_pow,Real.sq_sqrt (hw i).le,Real.sq_sqrt (hw l).le]
    field_simp [(hw i).ne',(hw l).ne'] <;> ring
  have hxy (i : I) : (x i/Real.sqrt (w i))*(y i*Real.sqrt (w i))=x i*y i := by
    field_simp [(hs i).ne'] <;> ring
  have hc : (∑ l,∑ i,t*(x i)^2*(y l)^2)=t*(∑ i,(x i)^2)*(∑ l,(y l)^2) := by
    calc
      _ = ∑ l,(t*(∑ i,(x i)^2))*(y l)^2 := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum,Finset.sum_mul]
      _ = _ := by simp only [Finset.mul_sum]
  unfold rowQuartic
  simp_rw [he,hxy,zero_mul,zero_add,add_mul,Finset.sum_add_distrib]
  rw [hc]

/-- Symmetry and nonnegative entries allow the protected full
quartic to be bounded below by the aligned quadratic at x_i y_i.
No unit-upper-entry bound is assumed. -/
private theorem symmetric_quartic_from_aligned (M : I → I → ℝ)
    (hs : ∀ l i,M l i=M i l) (hM : ∀ l i,0≤M l i)
    (H : ∀ z : I → ℝ,(∀ i,0≤z i) → (∑ i,z i)^2≤bilinear M z z) :
    ∀ x y : I → ℝ,0≤rowQuartic 0 M x y := by
  intro x y
  apply le_trans _ (quartic_abs_le 0 M x y)
  let z := fun i => |x i| * |y i|
  have hz (i : I) : 0≤z i := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum : (∑ l,∑ i,M l i*(|x i|)^2*(|y l|)^2) ≥ bilinear M z z := by
    have hp (l i : I) :
        2*M l i*z i*z l ≤
          M l i*(|x i|)^2*(|y l|)^2+M i l*(|x l|)^2*(|y i|)^2 := by
      rw [hs i l]
      have h := mul_nonneg (hM l i) (sq_nonneg (|x i| * |y l| - |x l| * |y i|))
      dsimp [z]
      nlinarith only [h]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp l i))
    have hswap : (∑ l,∑ i,M i l*(|x l|)^2*(|y i|)^2) =
      ∑ l,∑ i,M l i*(|x i|)^2*(|y l|)^2 := Finset.sum_comm
    simp_rw [Finset.sum_add_distrib] at h
    rw [hswap] at h
    have he : (∑ l,∑ i,2*M l i*z i*z l)=2*bilinear M z z := by
      unfold bilinear
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he] at h
    linarith
  have h := H z hz
  unfold rowQuartic
  simp only [zero_mul,zero_add]
  change 0≤(∑ l,∑ i,M l i*(|x i|)^2*(|y l|)^2)-(∑ i,z i)^2
  linarith

/-- Actual all-probability row gate, exact physical column budgets
and strictly ordered off-diagonal support for a symmetrizable row. -/
theorem actual_balanced_row_acyclic
    (N : J → I → ℕ) (k : ℕ) (j : J)
    (w : I → ℝ) (t : ℝ) (B : I → I → ℝ)
    (hn : ∀ i,0<N j i) (hk : 0<k) (hw : ∀ i,0<w i)
    (ht : 0≤t) (hB : ∀ l i,0≤B l i)
    (hs : ∀ i l,similarity w t B l i=similarity w t B i l)
    (H : ∀ p q,prob p → prob q → rowProbability t B p q) :
    let B' := balancedRefund N k j w t B
    (∀ l i,0≤B' l i) ∧
    (∀ i,physicalColumn N k j B' i=physicalColumn N k j B i) ∧
    (∀ l i,l≠i → B' l i=t*max 0 ((w l/w i)^2-1)) ∧
    (∀ l i,l≠i → 0<B' l i → w i<w l) ∧
    (∀ l i,similarity w t B' l i=similarity w t B' i l) ∧
    (∀ p q,prob p → prob q → rowProbability t B' p q) := by
  classical
  dsimp only
  let B' := balancedRefund N k j w t B
  let M := similarity w t B
  let M' := similarity w t B'
  have hCross (l i : I) (h : l≠i) :
      B' l i=t*max 0 ((w l/w i)^2-1) :=
    balanced_cross N k j w t B hw ht h
  have hB' (l i : I) : 0≤B' l i := by
    by_cases h : l=i
    · subst l
      simp only [B',balancedRefund,if_true,freed,sub_zero,zero_mul]
      apply add_nonneg (hB i i)
      exact Finset.sum_nonneg fun l _ => mul_nonneg
        (mul_nonneg (freed_nonneg w t B hw ht hB hs l i)
          (div_nonneg ((denom_compare N k k hk le_rfl j l i (hn l)).1).le ((denom_compare N k k hk le_rfl j i i (hn i)).1).le))
        (div_nonneg (hw l).le (hw i).le)
    · rw [hCross l i h]
      exact mul_nonneg ht (le_max_left _ _)
  have hMs (l i : I) : M' l i=M' i l := by
    by_cases h : l=i
    · simp [h]
    · dsimp [M',B']
      rw [balanced_similarity_change N k j w t B hw,
        balanced_similarity_change N k j w t B hw]
      simp [h,Ne.symm h,hs i l,freed_symm w t B hs i l]
  have hM' (l i : I) : 0≤M' l i := by
    exact mul_nonneg (div_nonneg (hw i).le (hw l).le) (add_nonneg ht (hB' l i))
  have hOld := (quartic_all_iff_probability t B).2 H
  have hAlign (z : I → ℝ) (hz : ∀ i,0≤z i) :
      (∑ i,z i)^2≤bilinear M z z := by
    let X : I → ℝ := fun i => Real.sqrt (z i)*Real.sqrt (w i)
    let Y : I → ℝ := fun i => Real.sqrt (z i)/Real.sqrt (w i)
    have h := hOld X Y
    rw [quartic_similarity w t B hw X Y] at h
    have hx (i : I) : X i/Real.sqrt (w i)=Real.sqrt (z i) := by
      dsimp [X]; field_simp [(Real.sqrt_pos.2 (hw i)).ne'] <;> ring
    have hy (i : I) : Y i*Real.sqrt (w i)=Real.sqrt (z i) := by
      dsimp [Y]; field_simp [(Real.sqrt_pos.2 (hw i)).ne'] <;> ring
    simp_rw [hx,hy] at h
    unfold rowQuartic at h
    simp_rw [Real.sq_sqrt (hz _),show ∀ i,Real.sqrt (z i)*Real.sqrt (z i)=z i by
      intro i; rw [←sq,Real.sq_sqrt (hz i)]] at h
    simp only [zero_mul,zero_add] at h
    unfold bilinear M
    linarith
  have hAlign' (z : I → ℝ) (hz : ∀ i,0≤z i) :
      (∑ i,z i)^2≤bilinear M' z z :=
    (hAlign z hz).trans (balanced_quadratic_gain N k j w t B hn hk hw ht hB hs z)
  have hQ := symmetric_quartic_from_aligned M' hMs hM' hAlign'
  refine ⟨hB',balanced_column N k j w t B hn hk,hCross,?_,hMs,?_⟩
  · intro l i h hpos
    by_contra! hnle
    have hdiv : w l/w i≤1 := (div_le_one (hw i)).2 hnle
    have hs0 : (w l/w i)^2-1≤0 := by
      have H := mul_nonneg (sub_nonneg.mpr hdiv)
        (add_nonneg zero_le_one (div_nonneg (hw l).le (hw i).le))
      nlinarith only [H]
    change 0 < B' l i at hpos
    rw [hCross l i h,max_eq_left hs0,mul_zero] at hpos
    exact (lt_irrefl 0 hpos)
  · apply (quartic_all_iff_probability t B').1
    intro x y
    rw [quartic_similarity w t B' hw]
    exact hQ _ _

end
end D5.S3.Quantum.Recovery.Projection.PhysicalRouteAcyclicReduction
#print axioms D5.S3.Quantum.Recovery.Projection.PhysicalRouteAcyclicReduction.actual_mixed_rank_refund_budget
#print axioms D5.S3.Quantum.Recovery.Projection.PhysicalRouteAcyclicReduction.actual_mixed_rank_reciprocal_return
#print axioms D5.S3.Quantum.Recovery.Projection.PhysicalRouteAcyclicReduction.actual_balanced_row_acyclic
