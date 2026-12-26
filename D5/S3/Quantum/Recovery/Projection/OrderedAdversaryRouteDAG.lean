/- GID: D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG
   mirror-E: none(waiver:ordered-adversary-route-dag)
   anchors: []
   utility: none
   digest: Exact nonnegative triangular moment factorization and weighted ordered leading recovery certificate. -/
import D5.S3.Quantum.Recovery.Projection.SymmetricRowRisk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.OrderedAdversaryRouteDAG
open IncidenceRecoveryCone SymmetricRowRisk
noncomputable section

/-- Cumulative eliminated coefficient of the ordered moment Gram matrix. -/
def eliminated (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => k^2*(1+(2*k-1)^2)^n
def pivot (k : ℝ) (i : ℕ) : ℝ := if i=0 then 1 else eliminated k i
def slope (k : ℝ) (i : ℕ) : ℝ := if i=0 then k else 2*k-1
def triangular (k : ℝ) (r i : ℕ) : ℝ :=
  if i < r then 0 else if i=r then 1 else slope k r
def diagonal (g : ℕ) (k : ℝ) (i : ℕ) : ℝ :=
  if i=g then eliminated k i else if i=0 then 1 else 2*eliminated k i

private theorem eliminated_step (k : ℝ) (i : ℕ) :
    eliminated k (i+1)=eliminated k i+pivot k i*(slope k i)^2 := by
  cases i with
  | zero => simp [eliminated,pivot,slope]
  | succ i =>
    simp only [eliminated,pivot,slope,Nat.succ_ne_zero,if_false,pow_succ]
    ring

private theorem eliminated_sum (k : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range n,pivot k r*(slope k r)^2)=eliminated k n := by
  induction n with
  | zero => simp [eliminated]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,eliminated_step]

private theorem pivot_positive (k : ℝ) (hk : 1 < k) (i : ℕ) : 0 < pivot k i := by
  cases i with
  | zero => simp [pivot]
  | succ i =>
    simp only [pivot,Nat.succ_ne_zero,if_false,eliminated]
    positivity

private theorem factor_nonneg (k : ℝ) (hk : 1 < k) (r i : ℕ) :
    0 ≤ triangular k r i := by
  by_cases h : i < r
  · simp [triangular,h]
  · by_cases h' : i=r
    · simp [triangular,h,h']
    · by_cases hr : r=0
      · have hi : i ≠ 0 := by omega
        simp [triangular,h,h',slope,hr,hi] <;> linarith
      · simp [triangular,h,h',slope,hr] <;> linarith


private theorem eliminated_mono (k : ℝ) (hk : 1 < k) : Monotone (eliminated k) :=
  monotone_nat_of_le_succ (fun i => by
    rw [eliminated_step]
    exact le_add_of_nonneg_right (mul_nonneg (pivot_positive k hk i).le (sq_nonneg _)))

private theorem eliminated_double (k : ℝ) (hk : 1 < k) {i : ℕ} (hi : i ≠ 0) :
    2*eliminated k i ≤ eliminated k (i+1) := by
  have hp : 0 ≤ eliminated k i := by
    have h := (pivot_positive k hk i).le
    simpa [pivot,hi] using h
  have hα : 1 ≤ (2*k-1)^2 := by nlinarith only [hk,sq_nonneg (2*k-2)]
  rw [eliminated_step]
  simp only [pivot,slope,hi,if_false]
  nlinarith only [mul_nonneg hp (sub_nonneg.mpr hα)]

private theorem diagonal_nonneg (g : ℕ) (k : ℝ) (hk : 1 < k) (i : ℕ) :
    0 ≤ diagonal g k i := by
  have h := eliminated_mono k hk (Nat.zero_le i)
  have hi : 0 ≤ eliminated k i := by simpa [eliminated] using h
  by_cases hg : i=g
  · simpa only [diagonal,if_pos hg] using hi
  · by_cases h0 : i=0
    · simp only [diagonal,if_neg hg,if_pos h0]; norm_num
    · simp only [diagonal,if_neg hg,if_neg h0]; linarith

private theorem diagonal_mono (g : ℕ) (k : ℝ) (hk : 1 < k) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ g) : diagonal g k i ≤ diagonal g k j := by
  by_cases he : i=j
  · simp [he]
  · have hlt : i < j := lt_of_le_of_ne hij he
    have hig : i ≠ g := by omega
    have hj0 : j ≠ 0 := by omega
    have hm := eliminated_mono k hk
    have h1 : 1 ≤ eliminated k j := by
      have ha : 1 ≤ eliminated k 1 := by
        change 1 ≤ k^2* (1+(2*k-1)^2)^0
        rw [pow_zero,mul_one]
        nlinarith only [hk,sq_nonneg (k-1)]
      exact ha.trans (hm (by omega : 1 ≤ j))
    by_cases hi0 : i=0
    · rw [show diagonal g k i=1 by simp only [diagonal,if_neg hig,if_pos hi0]]
      by_cases hjg : j=g
      · simpa only [diagonal,if_pos hjg] using h1
      · simp only [diagonal,if_neg hjg,if_neg hj0]; linarith
    · by_cases hjg : j=g
      · simp [diagonal,hig,hi0,hjg]
        exact (eliminated_double k hk hi0).trans (hm (by omega : i+1 ≤ g))
      · simp [diagonal,hig,hi0,hjg,hj0]
        linarith only [hm hij]

private theorem prefix_diagonal (k : ℝ) (i : ℕ) :
    eliminated k i+pivot k i = (if i=0 then 1 else 2*eliminated k i) := by
  by_cases h : i=0
  · subst i; simp [eliminated,pivot]
  · simp [pivot,h]; ring

private theorem prefix_cross (k : ℝ) (i : ℕ) :
    eliminated k i+pivot k i*slope k i =
      k*(if i=0 then 1 else 2*eliminated k i) := by
  by_cases h : i=0
  · subst i; simp [eliminated,pivot,slope]
  · simp [pivot,slope,h]; ring

private theorem factor_prefix (k : ℝ) {g i j : ℕ} (hij : i ≤ j) (hig : i < g) :
    (∑ r ∈ Finset.range g,pivot k r*triangular k r i*triangular k r j) =
      eliminated k i+pivot k i*triangular k i j := by
  classical
  have hs : Finset.range (i+1) ⊆ Finset.range g := Finset.range_subset_range.mpr (by omega)
  rw [←Finset.sum_subset hs (fun r hr hnot => by
    have hr' : i < r := by simp only [Finset.mem_range] at hr hnot; omega
    simp [triangular,hr'])]
  rw [Finset.sum_range_succ]
  have he : (∑ r ∈ Finset.range i,pivot k r*triangular k r i*triangular k r j)=
      ∑ r ∈ Finset.range i,pivot k r*(slope k r)^2 := by
    apply Finset.sum_congr rfl
    intro r hr
    have hri : r < i := Finset.mem_range.mp hr
    have hrj : r < j := lt_of_lt_of_le hri hij
    simp [triangular,not_lt_of_ge hri.le,ne_of_gt hri,
      not_lt_of_ge hrj.le,ne_of_gt hrj] <;> ring
  rw [he,eliminated_sum]
  simp [triangular]

/-- For g+1 ordered types, g nonnegative triangular factors have
exact diagonal and forward tied moments, with g positive pivots. -/
theorem actual_ordered_moment_factorization (g : ℕ) (k : ℝ) (hk : 1 < k) :
    (∀ r : Fin g,0 < pivot k r.val) ∧
    (∀ (r : Fin g) (i : Fin (g+1)),0 ≤ triangular k r.val i.val) ∧
    (∀ i j : Fin (g+1),
      (∑ r : Fin g,pivot k r.val*triangular k r.val i.val*triangular k r.val j.val)=
      if i=j then diagonal g k i.val
      else if i < j then k*diagonal g k i.val else k*diagonal g k j.val) := by
  refine ⟨fun r => pivot_positive k hk r.val,fun r i => factor_nonneg k hk r.val i.val,?_⟩
  intro i j
  have haux (a b : Fin (g+1)) (hab : a ≤ b) :
      (∑ r : Fin g,pivot k r.val*triangular k r.val a.val*triangular k r.val b.val)=
      if a=b then diagonal g k a.val else k*diagonal g k a.val := by
    rw [show (∑ r : Fin g,pivot k r.val*triangular k r.val a.val*triangular k r.val b.val)=
      ∑ r ∈ Finset.range g,pivot k r*triangular k r a.val*triangular k r b.val from
        Fin.sum_univ_eq_sum_range (fun r => pivot k r*triangular k r a.val*triangular k r b.val) g]
    have ha : a.val ≤ g := by omega
    by_cases hag : a.val=g
    · have hab' : a=b := Fin.ext (by omega)
      subst b
      have he : (∑ r ∈ Finset.range g,pivot k r*triangular k r a.val*triangular k r a.val)=
          ∑ r ∈ Finset.range g,pivot k r*(slope k r)^2 := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : r < a.val := by have := Finset.mem_range.mp hr; omega
        simp [triangular,not_lt_of_ge hr'.le,ne_of_gt hr'] <;> ring
      rw [he,eliminated_sum]
      simp [diagonal,hag]
    · have hag' : a.val < g := lt_of_le_of_ne ha hag
      have h := factor_prefix k (show a.val ≤ b.val from hab) hag'
      rw [h]
      by_cases he : a=b
      · subst b
        simpa [triangular,diagonal,hag] using prefix_diagonal k a.val
      · have hlt : a.val < b.val := lt_of_le_of_ne (show a.val ≤ b.val from hab) (fun h => he (Fin.ext h))
        simpa [triangular,not_lt_of_ge hlt.le,ne_of_gt hlt,he,diagonal,hag] using prefix_cross k a.val
  rcases le_total i j with h|h
  · rw [haux i j h]
    by_cases he : i=j
    · simp [he]
    · have hlt := lt_of_le_of_ne h he
      simp [he,hlt]
  · have hs : (∑ r : Fin g,pivot k r.val*triangular k r.val i.val*triangular k r.val j.val)=
        ∑ r : Fin g,pivot k r.val*triangular k r.val j.val*triangular k r.val i.val := by
        apply Finset.sum_congr rfl; intro r _; ring
    rw [hs,haux j i h]
    by_cases he : i=j
    · simp [he]
    · have hlt : j < i := lt_of_le_of_ne h (Ne.symm he)
      simp [he,Ne.symm he,not_lt_of_ge hlt.le]


/-- Suffix sums of the canonical rational kernel of the triangular
factor matrix. The last suffix equals one and the next suffix zero. -/
def kernelSuffix (g : ℕ) (k : ℝ) (i : ℕ) : ℝ :=
  if g < i then 0 else if i=0 then (1-k)*(2-2*k)^(g-1)
  else (2-2*k)^(g-i)

def canonicalKernel (g : ℕ) (k : ℝ) (i : Fin (g+1)) : ℝ :=
  kernelSuffix g k i.val-kernelSuffix g k (i.val+1)

private theorem kernel_suffix_step (g : ℕ) (k : ℝ) {r : ℕ} (hr : r < g) :
    kernelSuffix g k r=(1-slope k r)*kernelSuffix g k (r+1) := by
  have h1 : ¬g < r := by omega
  have h2 : ¬g < r+1 := by omega
  by_cases h : r=0
  · subst r
    simp [kernelSuffix,slope,h1,h2]
  · have he : g-r=(g-(r+1))+1 := by omega
    simp only [kernelSuffix,slope,h1,h2,if_false,h,Nat.succ_ne_zero]
    rw [he,pow_succ]
    ring

private theorem tail_telescope (f : ℕ → ℝ) (r n : ℕ) (hr : r ≤ n) :
    (∑ i ∈ Finset.range n,if r ≤ i then f i-f (i+1) else 0)=f r-f n := by
  induction n with
  | zero =>
    have h : r=0 := by omega
    subst r; simp
  | succ n ih =>
    by_cases h : r ≤ n
    · rw [Finset.sum_range_succ,ih h,if_pos h]
      ring
    · have he : r=n+1 := by omega
      subst r
      have hz : (∑ i ∈ Finset.range (n+1),if n+1 ≤ i then f i-f (i+1) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have h' : ¬n+1 ≤ i := by have := Finset.mem_range.mp hi; omega
        simp [h']
      rw [hz,sub_self]

/-- The explicit rational kernel is orthogonal to every triangular
factor, with no hypothesis on an externally supplied null vector. -/
theorem actual_canonical_kernel_orthogonal (g : ℕ) (k : ℝ) (r : Fin g) :
    (∑ i : Fin (g+1),canonicalKernel g k i*triangular k r.val i.val)=0 := by
  rw [show (∑ i : Fin (g+1),canonicalKernel g k i*triangular k r.val i.val)=
    ∑ i ∈ Finset.range (g+1),
      (kernelSuffix g k i-kernelSuffix g k (i+1))*triangular k r.val i from
        Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          (kernelSuffix g k i-kernelSuffix g k (i+1))*triangular k r.val i) (g+1)]
  let f := kernelSuffix g k
  let a := slope k r.val
  have he (i : ℕ) : (f i-f (i+1))*triangular k r.val i=
      (if i = r.val then f i-f (i+1) else 0)+a*(if r.val + 1 ≤ i then f i-f (i+1) else 0) := by
    rcases lt_trichotomy i r.val with h|h|h
    · simp [triangular,h,ne_of_lt h,show ¬r.val + 1 ≤ i by omega]
    · subst i; simp [triangular]
    · simp [triangular,not_lt_of_ge h.le,ne_of_gt h,show r.val + 1 ≤ i by omega,a] <;> ring
  change (∑ i ∈ Finset.range (g+1),(f i-f (i+1))*triangular k r.val i)=0
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum]
  have hsingle : (∑ i ∈ Finset.range (g+1),if i = r.val then f i-f (i+1) else 0)=
      f r.val-f (r.val+1) := by
    rw [Finset.sum_eq_single r.val]
    · simp
    · intro b _ hb; simp [hb]
    · intro hr
      exact False.elim (hr (Finset.mem_range.mpr (by have := r.isLt; omega)))
  rw [hsingle,tail_telescope f (r.val+1) (g+1) (by have := r.isLt; omega)]
  have hz : f (g+1)=0 := by simp [f,kernelSuffix]
  rw [hz,sub_zero]
  have hstep : f r.val=(1-a)*f (r.val+1) :=
    kernel_suffix_step g k r.isLt
  rw [hstep]
  ring

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Positive forward edges give a prescribed symmetric quadratic rank-one gap. -/
def orderedRoute (x a : ℝ) (u : I → ℝ) (l i : I) : ℝ :=
  if l=i then x*(1+a*(u i)^2)
  else if i < l then 2*x*(1+a*u i*u l) else 0

private theorem ordered_sum (x a : ℝ) (u : I → ℝ) (i j : I) :
    orderedRoute x a u i j+orderedRoute x a u j i=2*x*(1+a*u i*u j) := by
  rcases lt_trichotomy i j with h|h|h
  · simp only [orderedRoute,if_neg (ne_of_lt h),if_neg (ne_of_gt h),if_neg (not_lt_of_ge h.le),if_pos h,zero_add] <;> ring
  · subst j; simp [orderedRoute] <;> ring
  · simp only [orderedRoute,if_neg (ne_of_lt h),if_neg (ne_of_gt h),if_neg (not_lt_of_ge h.le),if_pos h,add_zero] <;> ring

private theorem ordered_quadratic (x a : ℝ) (u p : I → ℝ) :
    bilinear (orderedRoute x a u) p p=
      x*((∑ i,p i)^2+a*(∑ i,u i*p i)^2) := by
  let G := orderedRoute x a u
  have hs : (∑ l,∑ i,G i l*p i*p l)=bilinear G p p := by
    unfold bilinear
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro i _
    ring
  have he : (∑ l,∑ i,(G l i+G i l)*p i*p l)=2*bilinear G p p := by
    simp_rw [add_mul,Finset.sum_add_distrib,hs]
    unfold bilinear
    ring
  have ht : (∑ l,∑ i,(G l i+G i l)*p i*p l)=
      2*x*((∑ i,p i)^2+a*(∑ i,u i*p i)^2) := by
    simp_rw [show ∀ l i,G l i+G i l=2*x*(1+a*u l*u i) from ordered_sum x a u]
    have hh (l i : I) : 2*x*(1+a*u l*u i)*p i*p l=
        2*x*p i*p l+2*x*a*(u i*p i)*(u l*p l) := by ring
    simp_rw [hh,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
    ring
  change bilinear G p p=_
  linarith only [he,ht]

/-- The true aligned row test of the prescribed ordered route has
the exact nonnegative rank-one margin. -/
theorem actual_ordered_route_row (x a ε : ℝ) (u p : I → ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hε : 0≤ε) (hp : prob p) :
    rowProbability (1-ε*x) (fun l i => ε*orderedRoute x a u l i) p p := by
  have hr := ordered_quadratic x a u p
  rw [hp.2,one_pow] at hr
  unfold rowProbability
  have hsq (i : I) : Real.sqrt (p i*p i)=p i := by
    rw [←sq,Real.sqrt_sq (hp.1 i)]
  simp_rw [hsq,hp.2]
  have he : (∑ l,∑ i,ε*orderedRoute x a u l i*p i*p l)=
      ε*bilinear (orderedRoute x a u) p p := by
    unfold bilinear
    simp_rw [mul_assoc,←Finset.mul_sum]
  rw [he,hr]
  nlinarith only [mul_nonneg (mul_nonneg hε hx) (mul_nonneg ha (sq_nonneg (∑ i,u i*p i)))]

/-- A positive moment with the ordered pair ties and actual weighted
column budgets certifies the quadratic return against every competing
nonnegative route. The moment is a finite sum of real probability-test
factor quadratics; no global adversary discretization is assumed. -/
private theorem ordered_mixed_return
    {J : Type*} [Fintype J] (k x a : ℝ) (u : I → ℝ)
    (w : J → ℝ) (v : J → I → ℝ) (d : I → ℝ) (B : I → I → ℝ)
    (hk : 1 < k) (hx : 0 < x) (ha : 0 ≤ a)
    (hw : ∀ r,0 ≤ w r) (hv : ∀ r i,0 ≤ v r i)
    (hd : ∀ i,0 ≤ d i) (hB : ∀ l i,0 ≤ B l i)
    (hm : ∀ l i,(∑ r,w r*v r l*v r i)=
      if l=i then d i else if i < l then k*d i else k*d l)
    (hmono : ∀ i l,i ≤ l → d i ≤ d l)
    (hbudget : ∀ i,(∑ l,(if l=i then 1 else k)*B l i)≤
      ∑ l,(if l=i then 1 else k)*orderedRoute x a u l i)
    (horth : ∀ r,(∑ i,u i*v r i)=0) :
    (∑ r,w r*bilinear B (v r) (v r))≤
      x*(∑ r,w r*(∑ i,v r i)^2) := by
  let G := orderedRoute x a u
  let M (l i : I) := ∑ r,w r*v r l*v r i
  have hcol (i : I) : (∑ l,M l i*B l i)≤∑ l,M l i*G l i := by
    have hle (l : I) : M l i ≤ d i*(if l=i then 1 else k) := by
      dsimp [M]
      rw [hm]
      rcases lt_trichotomy i l with h|h|h
      · simp [h,ne_of_gt h,mul_comm]
      · subst l; simp
      · simp [ne_of_lt h,not_lt_of_ge h.le]
        simpa only [mul_comm] using (mul_le_mul_of_nonneg_left (hmono l i h.le) (show 0 ≤ k by linarith))
    have hge (l : I) : M l i*G l i=d i*((if l=i then 1 else k)*G l i) := by
      dsimp [M,G]
      rw [hm]
      rcases lt_trichotomy i l with h|h|h
      · simp [orderedRoute,h,ne_of_gt h] <;> ring
      · subst l; simp
      · simp [orderedRoute,ne_of_lt h,not_lt_of_ge h.le]
    calc
      _≤∑ l,d i*((if l=i then 1 else k)*B l i) := by
        apply Finset.sum_le_sum
        intro l _
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hle l) (hB l i)
      _≤∑ l,d i*((if l=i then 1 else k)*G l i) := by
        rw [←Finset.mul_sum,←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hbudget i) (hd i)
      _ = _ := by simp_rw [hge]
  have hmarg (C : I → I → ℝ) :
      (∑ r,w r*bilinear C (v r) (v r))=∑ i,∑ l,M l i*C l i := by
    calc
      _=∑ r,∑ l,∑ i,w r*(C l i*v r i*v r l) := by
        simp only [bilinear,Finset.mul_sum]
      _=∑ l,∑ r,∑ i,w r*(C l i*v r i*v r l) := Finset.sum_comm
      _=∑ l,∑ i,∑ r,w r*(C l i*v r i*v r l) := by
        apply Finset.sum_congr rfl; intro l _
        exact Finset.sum_comm
      _=∑ i,∑ l,∑ r,w r*(C l i*v r i*v r l) := Finset.sum_comm
      _=∑ i,∑ l,M l i*C l i := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        dsimp [M]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        ring
  calc
    _=∑ i,∑ l,M l i*B l i := hmarg B
    _≤∑ i,∑ l,M l i*G l i := Finset.sum_le_sum (fun i _ => hcol i)
    _=∑ r,w r*bilinear G (v r) (v r) := (hmarg G).symm
    _=x*(∑ r,w r*(∑ i,v r i)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [show bilinear G (v r) (v r)=
        x*((∑ i,v r i)^2+a*(∑ i,u i*v r i)^2) from ordered_quadratic x a u (v r)]
      rw [horth r]
      ring

/-- Actual triangular family: the nonnegative factors and ordered pair
ties are supplied by the exact recurrence rather than assumed as an
arbitrary moment certificate. The literal column budget has equal type
weight, so multiplying by the common type population cancels it. -/
theorem actual_factorized_ordered_mixed_return (g : ℕ) (k x a : ℝ)
    (B : Fin (g+1) → Fin (g+1) → ℝ)
    (hk : 1 < k) (hx : 0 < x) (ha : 0 ≤ a)
    (hB : ∀ l i,0 ≤ B l i)
    (hbudget : ∀ i,(∑ l,(if l=i then 1 else k)*B l i)≤
      ∑ l,(if l=i then 1 else k)*orderedRoute x a (canonicalKernel g k) l i) :
    (∑ r : Fin g,pivot k r.val*bilinear B
      (fun i => triangular k r.val i.val) (fun i => triangular k r.val i.val))≤
      x*(∑ r : Fin g,pivot k r.val*(∑ i : Fin (g+1),triangular k r.val i.val)^2) := by
  obtain ⟨hp,hv,hm⟩ := actual_ordered_moment_factorization g k hk
  have hm' (l i : Fin (g+1)) :
      (∑ r : Fin g,pivot k r.val*triangular k r.val l.val*triangular k r.val i.val)=
        if l=i then diagonal g k i.val else if i < l then k*diagonal g k i.val
        else k*diagonal g k l.val := by
    rw [hm l i]
    rcases lt_trichotomy i l with h|h|h
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
    · subst l; simp
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
  exact ordered_mixed_return k x a (canonicalKernel g k) (fun r : Fin g => pivot k r.val)
    (fun r i => triangular k r.val i.val) (fun i => diagonal g k i.val) B
    hk hx ha (fun r => (hp r).le) hv (fun i => diagonal_nonneg g k hk i.val) hB hm'
    (fun i l hil => diagonal_mono g k hk (show i.val ≤ l.val from hil) (by omega)) hbudget (actual_canonical_kernel_orthogonal g k)


/-- A maximizing positive cross return tied to its own moment forces
strict increase of the destination's diagonal moment for k > 1. -/
theorem ordered_one_arc_moment_growth
    {J : Type*} [Fintype J] (k A B : ℝ) (f g : J → ℝ)
    (hk : 1 < k) (hA : 0 < A)
    (hf : (∑ i,(f i)^2)=A) (hg : (∑ i,(g i)^2)=B)
    (hfg : (∑ i,f i*g i)=k*A) :
    k^2*A ≤ B ∧ A < B := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hfg,hf,hg] at hc
  have h1 : A*(k^2*A) ≤ A*B := by nlinarith only [hc]
  have hB := (mul_le_mul_iff_right₀ hA).mp h1
  have hk2 : 1 < k^2 := by nlinarith only [hk,sq_nonneg (k-1)]
  have hlt : A < k^2*A := by
    nlinarith only [mul_pos hA (sub_pos.mpr hk2)]
  exact ⟨hB,hlt.trans_le hB⟩

/-- Two successive ordered return ties force a stronger moment spread
than multiplying the one-arc Cauchy bounds. The three moment vectors
may be weighted finite adversary densities (weights absorbed by their
square roots). -/
theorem ordered_two_step_moment_spread
    {J : Type*} [Fintype J] (k A B C T : ℝ) (f g h : J → ℝ)
    (hk : 1 < k) (hA : 0 < A) (hB : 0 < B)
    (hf : (∑ i,(f i)^2)=A) (hg : (∑ i,(g i)^2)=B)
    (hh : (∑ i,(h i)^2)=C)
    (hfg : (∑ i,f i*g i)=k*A) (hgh : (∑ i,g i*h i)=k*B)
    (hfh : (∑ i,f i*h i)=T) (hcap : T ≤ k*A) :
    k^2*A < B ∧ k^2*B < C ∧
      (B-k^2*A)*(C-k^2*B)≥k^2*(k-1)^2*A*B := by
  let R : J → ℝ := fun i => B*f i-k*A*g i
  let S : J → ℝ := fun i => h i-k*g i
  have hrs : (∑ i,R i*S i)=B*(T-k^2*A) := by
    have he (i : J) : R i*S i =
        B*(f i*h i)-B*k*(f i*g i)-k*A*(g i*h i)+k^2*A*(g i)^2 := by
      dsimp [R,S]; ring
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      hfg,hgh,hfh,hg]
    ring
  have hr : (∑ i,(R i)^2)=A*B*(B-k^2*A) := by
    have he (i : J) : (R i)^2 =
        B^2*(f i)^2-2*B*k*A*(f i*g i)+k^2*A^2*(g i)^2 := by
      dsimp [R]; ring
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      hf,hg,hfg]
    ring
  have hs : (∑ i,(S i)^2)=C-k^2*B := by
    have he (i : J) : (S i)^2 =
        (h i)^2-2*k*(g i*h i)+k^2*(g i)^2 := by
      dsimp [S]; ring
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      hh,hg,hgh]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R S
  rw [hrs,hr,hs] at hc
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := sub_pos.mpr hk
  have hK : 0 ≤ k*(k-1)*A := by positivity
  have hD : k*(k-1)*A ≤ k^2*A-T := by nlinarith only [hcap]
  have hsq : (k*(k-1)*A)^2 ≤ (k^2*A-T)^2 :=
    by simpa only [pow_two] using mul_self_le_mul_self hK hD
  have h1 : B^2*(k*(k-1)*A)^2 ≤ B^2*(k^2*A-T)^2 :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg B)
  have H : A*B*(k^2*(k-1)^2*A*B) ≤ A*B*((B-k^2*A)*(C-k^2*B)) := by
    calc
      _=B^2*(k*(k-1)*A)^2 := by ring
      _ ≤ B^2*(k^2*A-T)^2 := h1
      _=(B*(T-k^2*A))^2 := by ring
      _ ≤ (A*B*(B-k^2*A))*(C-k^2*B) := hc
      _=_ := by ring
  have he := (mul_le_mul_iff_right₀ (mul_pos hA hB)).mp H
  have hfirst := (ordered_one_arc_moment_growth k A B f g hk hA hf hg hfg).1
  have hsecond := (ordered_one_arc_moment_growth k B C g h hk hB hg hh hgh).1
  have hstrict : 0 < k^2*(k-1)^2*A*B := by positivity
  refine ⟨lt_of_le_of_ne hfirst (fun h => ?_),lt_of_le_of_ne hsecond (fun h => ?_),he⟩
  · have hz : B-k^2*A=0 := sub_eq_zero.mpr h.symm
    rw [hz,zero_mul] at he
    exact (not_le_of_gt hstrict) he
  · have hz : C-k^2*B=0 := sub_eq_zero.mpr h.symm
    rw [hz,mul_zero] at he
    exact (not_le_of_gt hstrict) he

end
end D5.S3.Quantum.Recovery.Projection.OrderedAdversaryRouteDAG
