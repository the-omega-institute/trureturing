/- GID: D5/S3/Quantum/Recovery/Projection/PerronReferenceSaturation
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/PerronReferenceSaturation
   mirror-E: none(waiver:actual-perron-reference-saturation)
   anchors: []
   utility: none
   digest: Exact positive Perron own route and actual reference dual crossing certificate. -/
import D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.PerronReferenceSaturation
open IncidenceRecoveryCone
open IncidenceSupportHierarchy (supportedProb routeBudget)
open ReferenceRiskGrowth
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I]

def perronOwn (A : J → I → ℝ) (u : J → ℝ) (v : I → ℝ) (lam : ℝ)
    (i : I) (j : J) (l : I) : ℝ :=
  if l=i then A j i*u j/(lam*v i) else 0

def perronProb (A : J → I → ℝ) (u : J → ℝ) (v : I → ℝ)
    (j : J) (i : I) : ℝ := A j i*v i/u j

def perronMass (u : J → ℝ) (v : I → ℝ) (lam : ℝ) (j : J) : ℝ :=
  (u j)^2/(lam*(∑ i,(v i)^2))

def perronReturn (v : I → ℝ) (lam : ℝ) (i : I) : ℝ :=
  (v i)^2/(lam*(∑ l,(v l)^2))

/-- Actual finite reference incidence certificate from a positive
Perron pair. The own route passes every physical row test. Its explicit
finite dual has equal own source returns; crossing dominance is exactly
the displayed weighted local condition. When it holds, every compatible
route has at least the certified loss, by the protected dual growth theorem
at equal reference dimensions. Perron existence and necessity using the
unique supported tight pairs remain written mathematics. -/
theorem actual_positive_perron_reference_certificate
    (N : J → I → ℕ) (k : ℕ) (hk : 0<k)
    (A : J → I → ℝ) (u : J → ℝ) (v : I → ℝ) (lam : ℝ)
    (hlam : 1<lam) (hA : ∀ j i,0≤A j i)
    (hAsq : ∀ j i,(A j i)^2=referenceDenom N k j i i)
    (hu : ∀ j,0<u j) (hv : ∀ i,0<v i)
    (hrow : ∀ j,∑ i,A j i*v i=u j)
    (hcol : ∀ i,∑ j,A j i*u j=lam*v i) :
    routeBudget (referenceSupport N) (perronOwn A u v lam) ∧
    referenceTests N k (1-1/lam) (perronOwn A u v lam) ∧
    (∀ j,supportedProb (referenceSupport N j) (Fintype.card I) (perronProb A u v j)) ∧
    (∀ j,(∑ l,∑ i,referenceKernel N k (perronOwn A u v lam) j l i*
      perronProb A u v j i*perronProb A u v j l)=1/lam) ∧
    (∀ j,0≤perronMass u v lam j) ∧
    (∑ j,perronMass u v lam j)=1 ∧
    (∀ i j,0<N j i →
      expectedReferenceCoeff N k (id : J→J) (perronMass u v lam)
        (perronProb A u v) (perronProb A u v) j i i=perronReturn v lam i) ∧
    (∀ i l j,i≠l → 0<N j i → 0<N j l →
      (expectedReferenceCoeff N k (id : J→J) (perronMass u v lam)
        (perronProb A u v) (perronProb A u v) j l i≤perronReturn v lam i ↔
        A j i*A j l*v l≤(N j l:ℝ)*(k:ℝ)*v i)) ∧
    ((∀ i l j,i≠l → 0<N j i → 0<N j l →
        A j i*A j l*v l≤(N j l:ℝ)*(k:ℝ)*v i) →
      ∀ (a : I → J → I → ℝ) (t : ℝ),
        routeBudget (referenceSupport N) a → referenceTests N k t a → 1-1/lam≤t) := by
  classical
  let a0 := perronOwn A u v lam
  let w := perronProb A u v
  let m := perronMass u v lam
  let L := lam*(∑ i,(v i)^2)
  let rho := perronReturn v lam
  let t0 : ℝ := 1-1/lam
  have hlam0 : 0<lam := by linarith
  have ht0 : 0<t0 := by
    dsimp [t0]
    exact sub_pos.mpr ((div_lt_one hlam0).2 hlam)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hV : 0<∑ i,(v i)^2 := by
    let i : I := Classical.choice ‹Nonempty I›
    exact (sq_pos_of_pos (hv i)).trans_le
      (Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ i))
  have hL : 0<L := mul_pos hlam0 hV
  have hzero (j : J) (i : I) (hn : N j i=0) : A j i=0 := by
    have hh := hAsq j i
    simp [referenceDenom,hn] at hh
    nlinarith
  have hpos (j : J) (i : I) (hn : 0<N j i) : 0<A j i := by
    have hnR : 0<(N j i:ℝ) := by exact_mod_cast hn
    have hc : 0<referenceDenom N k j i i := by
      simp only [referenceDenom,if_pos rfl]
      exact mul_pos hnR (lt_min_iff.mpr ⟨hnR,hkR⟩)
    by_contra! h
    have he : A j i=0 := le_antisymm h (hA j i)
    rw [←hAsq,he] at hc
    norm_num at hc
  have hw0 (j : J) (i : I) : 0≤w j i :=
    div_nonneg (mul_nonneg (hA j i) (hv i).le) (hu j).le
  have hws (j : J) : ∑ i,w j i=1 := by
    dsimp [w,perronProb]
    rw [←Finset.sum_div,hrow]
    exact div_self (hu j).ne'
  have hw (j : J) : supportedProb (referenceSupport N j) (Fintype.card I) (w j) := by
    refine ⟨⟨hw0 j,hws j⟩,referenceSupport N j,(fun _ hi=>hi),
      Finset.card_le_card (Finset.subset_univ _),?_⟩
    intro i hi
    have hn : N j i=0 := by
      have hn' : ¬0<N j i := by simpa [referenceSupport] using hi
      omega
    simp [w,perronProb,hzero j i hn]
  have ha0 (i : I) (j : J) (l : I) : 0≤a0 i j l := by
    dsimp [a0,perronOwn]
    split
    · exact div_nonneg (mul_nonneg (hA j i) (hu j).le) (mul_pos hlam0 (hv i)).le
    · exact le_rfl
  have hbudget : routeBudget (referenceSupport N) a0 := by
    refine ⟨ha0,?_,?_⟩
    · intro i j l h
      by_cases he : l=i
      · subst l
        have hi : i∉referenceSupport N j := h.elim id id
        have hn : N j i=0 := by
          have hnp : ¬0<N j i := by simpa [referenceSupport] using hi
          omega
        simp [a0,perronOwn,hzero j i hn]
      · simp [a0,perronOwn,he]
    · intro i
      have hsingle (j : J) : (∑ l,a0 i j l)=A j i*u j/(lam*v i) := by
        rw [Finset.sum_eq_single i]
        · simp [a0,perronOwn]
        · intro l _ hl
          simp [a0,perronOwn,hl]
        · simp
      simp_rw [hsingle]
      rw [←Finset.sum_div,hcol]
      exact div_self (mul_pos hlam0 (hv i)).ne'
  let b := fun j i=>referenceKernel N k a0 j i i
  have hb (j : J) (i : I) : 0≤b j i := by
    apply div_nonneg (ha0 i j i)
    rw [←hAsq]
    exact sq_nonneg _
  have hdiag (j : J) (i : I) (p : I → ℝ) :
      (∑ l,referenceKernel N k a0 j i l*p l)=b j i*p i := by
    change (∑ l,referenceKernel N k a0 j i l*p l)=referenceKernel N k a0 j i i*p i
    apply Finset.sum_eq_single i
    · intro l _ hl
      simp [referenceKernel,a0,perronOwn,Ne.symm hl]
    · simp
  have hbw (j : J) (i : I) (hn : 0<N j i) : b j i*w j i=1/lam := by
    have hp := hpos j i hn
    dsimp [b,referenceKernel,a0,perronOwn,w,perronProb]
    simp only [ite_true]
    rw [←hAsq]
    field_simp [hp.ne',hlam0.ne',(hv i).ne',(hu j).ne'] <;> ring
  have htests : referenceTests N k t0 a0 := by
    intro j p q hp hq
    have hpz (i : I) (hn : N j i=0) : p i=0 := by
      obtain ⟨U,hU,_,hz⟩ := hp.2
      apply hz
      intro hi
      have hh := hU hi
      simpa [referenceSupport,hn] using hh
    have he (i : I) : p i/(t0+b j i*p i)≤w j i+t0*(p i-w j i) := by
      by_cases hn : N j i=0
      · simp [hpz i hn,w,perronProb,hzero j i hn]
      · have hg : t0+b j i*w j i=1 := by
          rw [hbw j i (Nat.pos_of_ne_zero hn)]
          dsimp [t0]
          ring
        have hh := schmidt_tangent_identity t0 (b j i) (p i) (w j i)
          ht0 (hb j i) (hp.1.1 i) (hw0 j i)
        rw [hg] at hh
        norm_num at hh
        have hden : 0<t0+b j i*p i :=
          add_pos_of_pos_of_nonneg ht0 (mul_nonneg (hb j i) (hp.1.1 i))
        have hnon : 0≤t0*b j i*(p i-w j i)^2/(t0+b j i*p i) :=
          div_nonneg (mul_nonneg (mul_nonneg ht0.le (hb j i)) (sq_nonneg _)) hden.le
        linarith only [hh,hnon]
    have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>he i)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hws,hp.1.2,
      sub_self,mul_zero,add_zero] at hsum
    apply DoublyStochasticDirectedRisk.reciprocal_row _ p q hq.1 hp.1 t0
    · intro i
      rw [hdiag]
      exact add_pos_of_pos_of_nonneg ht0 (mul_nonneg (hb j i) (hp.1.1 i))
    · simpa only [hdiag] using hsum
  have htight (j : J) :
      (∑ l,∑ i,referenceKernel N k a0 j l i*w j i*w j l)=1/lam := by
    calc
      _ = ∑ l,(b j l*w j l)*w j l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [←Finset.sum_mul,hdiag]
      _ = ∑ l,w j l/lam := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hn : N j l=0
        · simp [w,perronProb,hzero j l hn]
        · rw [hbw j l (Nat.pos_of_ne_zero hn)]
          ring
      _ = 1/lam := by rw [←Finset.sum_div,hws]
  have hm0 (j : J) : 0≤m j := div_nonneg (sq_nonneg _) hL.le
  have huSq : (∑ j,(u j)^2)=L := by
    calc
      _ = ∑ j,∑ i,A j i*v i*u j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.sum_mul,hrow]
        ring
      _ = ∑ i,∑ j,A j i*u j*v i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = L := by
        simp_rw [←Finset.sum_mul,hcol]
        dsimp [L]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hms : ∑ j,m j=1 := by
    change (∑ j,(u j)^2/L)=1
    rw [←Finset.sum_div,huSq]
    exact div_self hL.ne'
  let C := expectedReferenceCoeff N k (id : J→J) m w w
  have hsingle (i l : I) (j : J) :
      C j l i=m j*w j i*w j l/referenceDenom N k j l i := by
    dsimp [C,expectedReferenceCoeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hraw (i l : I) (j : J) :
      C j l i=(A j i*A j l*v i*v l/referenceDenom N k j l i)/L := by
    rw [hsingle]
    change ((u j)^2/L)*(A j i*v i/u j)*(A j l*v l/u j)/_ = _
    have hcancel : ((u j)^2/L)*(A j i*v i/u j)*(A j l*v l/u j)=
        A j i*A j l*v i*v l/L := by
      field_simp [hL.ne',(hu j).ne'] <;> ring
    rw [hcancel]
    ring
  have hown (i : I) (j : J) (hn : 0<N j i) : C j i i=rho i := by
    have hc : 0<referenceDenom N k j i i := by rw [←hAsq]; exact sq_pos_of_pos (hpos j i hn)
    have h := (weighted_branch_coefficient (A j i) (A j i) (v i) (v i)
      (referenceDenom N k j i i) 1 1 (hAsq j i) hc (hv i)
      (by norm_num) (by norm_num)).1
    rw [hraw,h]
    rfl
  have hcross (i l : I) (j : J) (he : i≠l) (hi : 0<N j i) (hl : 0<N j l) :
      (C j l i≤rho i ↔ A j i*A j l*v l≤(N j l:ℝ)*(k:ℝ)*v i) := by
    have hnR : 0<(N j l:ℝ) := by exact_mod_cast hl
    have hc : 0<referenceDenom N k j i i := by rw [←hAsq]; exact sq_pos_of_pos (hpos j i hi)
    rw [hraw]
    simp only [referenceDenom,he,if_false]
    change (A j i*A j l*v i*v l/((N j l:ℝ)*(k:ℝ)))/L≤(v i)^2/L ↔ _
    rw [div_le_div_iff_of_pos_right hL]
    exact (weighted_branch_coefficient (A j i) (A j l) (v i) (v l)
      (referenceDenom N k j i i) (N j l:ℝ) (k:ℝ) (hAsq j i) hc (hv i) hnR hkR).2
  refine ⟨hbudget,htests,hw,htight,hm0,hms,hown,hcross,?_⟩
  intro hdom a t ha H
  have hrho (i : I) : 0≤rho i := div_nonneg (sq_nonneg _) hL.le
  have hmax (i : I) (j : J) (l : I) : C j l i≤rho i := by
    by_cases hi : N j i=0
    · rw [hraw,hzero j i hi]
      simpa using hrho i
    by_cases hl : N j l=0
    · rw [hraw,hzero j l hl]
      simpa using hrho i
    by_cases he : i=l
    · subst l
      exact (hown i j (Nat.pos_of_ne_zero hi)).le
    · exact (hcross i l j he (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hl)).2
        (hdom i l j he (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hl))
  have hd := actual_reference_dual_growth N k k hk le_rfl (id : J→J)
    m w w hm0 hms hw hw rho hrho hmax hown a ha t H
  have hF (j : J) : (∑ i,Real.sqrt (w j i*w j i))^2=1 := by
    simp_rw [←sq,Real.sqrt_sq (hw0 j _),hws,one_pow]
  have hR : ∑ i,rho i=1/lam := by
    change (∑ i,(v i)^2/L)=1/lam
    rw [←Finset.sum_div]
    dsimp [L]
    field_simp [hlam0.ne',hV.ne'] <;> ring
  simp only [sub_self,mul_zero,Finset.sum_const_zero,add_zero,div_one,hF,mul_one,hms,hR] at hd
  exact hd

#print axioms actual_positive_perron_reference_certificate
end
end D5.S3.Quantum.Recovery.Projection.PerronReferenceSaturation
