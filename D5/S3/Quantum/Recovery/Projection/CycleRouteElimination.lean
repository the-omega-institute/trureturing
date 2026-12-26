/- GID: D5/S3/Quantum/Recovery/Projection/CycleRouteElimination
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/CycleRouteElimination
   mirror-E: none(waiver:actual-ordered-cycle-elimination)
   anchors: []
   utility: none
   digest: Literal source-budget preserving cycle elimination for the actual arbitrary probability row gate. -/
import D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.CycleRouteElimination
open IncidenceRecoveryCone SymmetricRowRisk
open D5.S3.Quantum.Recovery.Projection.DoublyStochasticDirectedRisk (reciprocal_row score_denom)
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def movedMass (σ : Equiv.Perm I) (a : ℝ) (i : I) : ℝ :=
  if σ i=i then 0 else a

/-- The actual equal-type-coordinate source budget, keeping the
type-weight factor on the destination and reference cost on crossings. -/
def weightedColumn (θ : I → ℝ) (k : ℝ) (G : I → I → ℝ) (i : I) : ℝ :=
  ∑ l,θ l*(if l=i then 1 else k)*G l i

/-- Redistribute the crossing mass on a permutation cycle to own
routes; fixed points are untouched. -/
def redirect (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (l i : I) : ℝ :=
  G l i+(if l=i then k*movedMass σ a i/(θ i)^2 else 0)-
    (if l=σ i then movedMass σ a i/(θ i*θ l) else 0)

private theorem redirect_nonneg (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (hθ : ∀ i,0<θ i) (hk : 0≤k) (ha : 0≤a)
    (hG : ∀ l i,0≤G l i)
    (hrem : ∀ i,σ i≠i → a/(θ i*θ (σ i))≤G (σ i) i) :
    ∀ l i,0≤redirect θ k a σ G l i := by
  intro l i
  by_cases hs : σ i=i
  · simpa [redirect,movedMass,hs] using hG l i
  · by_cases hli : l=i
    · subst l
      simp [redirect,movedMass,hs,Ne.symm hs]
      exact add_nonneg (hG i i) (by positivity)
    · by_cases h : l=σ i
      · subst l
        simp [redirect,movedMass,hs]
        exact hrem i hs
      · simpa [redirect,movedMass,hs,hli,h] using hG l i

private theorem redirect_budget (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (hθ : ∀ i,0<θ i) (i : I) :
    weightedColumn θ k (redirect θ k a σ G) i=weightedColumn θ k G i := by
  by_cases hs : σ i=i
  · simp [weightedColumn,redirect,movedMass,hs]
  · have hd : θ i*(k*a/(θ i)^2)=
        θ (σ i)*k*(a/(θ i*θ (σ i))) := by
      field_simp [(hθ i).ne',(hθ (σ i)).ne'] <;> ring
    unfold weightedColumn
    simp_rw [redirect,movedMass,if_neg hs,mul_sub,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp [hs,hd]

private theorem moved_invariant (σ : Equiv.Perm I) (a : ℝ) (i : I) :
    movedMass σ a (σ i)=movedMass σ a i := by
  have h : σ (σ i)=σ i ↔ σ i=i := σ.injective.eq_iff
  simp [movedMass,h]

/-- A weighted cyclic Kantorovich estimate by a scaled square and
permutation invariance, with no generic Cauchy theorem duplicated. -/
private theorem cyclic_interval_bound (σ : Equiv.Perm I) (a lo hi k : ℝ)
    (z b : I → ℝ) (ha : 0 ≤ a) (hlo : 0 < lo) (hhi : 0 < hi)
    (hloB : ∀ i, lo ≤ b i) (hhiB : ∀ i, b i ≤ hi)
    (hcap : lo^2+hi^2 ≤ 2*k*lo*hi) :
    (∑ i, movedMass σ a i*(z i*z (σ i)*(b i/b (σ i)))) ≤
      k*(∑ i, movedMass σ a i*(z i)^2) := by
  classical
  have hb (i : I) : 0 < b i := hlo.trans_le (hloB i)
  have hm (i : I) : 0 ≤ movedMass σ a i := by
    unfold movedMass
    split <;> linarith
  have hC (i : I) :
      2*lo*hi*(movedMass σ a i*(z i*z (σ i)*(b i/b (σ i)))) ≤
        movedMass σ a i*((b i*z i)^2+(lo*hi*z (σ i)/b (σ i))^2) := by
    have hs := mul_nonneg (hm i) (sq_nonneg (b i*z i-lo*hi*z (σ i)/b (σ i)))
    ring_nf at hs ⊢
    linarith only [hs]
  have hperm :
      (∑ i,movedMass σ a i*(lo*hi*z (σ i)/b (σ i))^2) =
        ∑ i,movedMass σ a i*(lo*hi*z i/b i)^2 := by
    calc
      _ = ∑ i,movedMass σ a (σ i)*(lo*hi*z (σ i)/b (σ i))^2 := by
        simp_rw [moved_invariant]
      _ = _ := Equiv.sum_comp σ (fun i => movedMass σ a i*(lo*hi*z i/b i)^2)
  have hs :
      2*lo*hi*(∑ i,movedMass σ a i*(z i*z (σ i)*(b i/b (σ i)))) ≤
        ∑ i,movedMass σ a i*((b i*z i)^2+(lo*hi*z i/b i)^2) := by
    have h : (∑ i,2*lo*hi*(movedMass σ a i*(z i*z (σ i)*(b i/b (σ i))))) ≤
        ∑ i,movedMass σ a i*((b i*z i)^2+(lo*hi*z (σ i)/b (σ i))^2) :=
      Finset.sum_le_sum fun i _ => hC i
    rw [←Finset.mul_sum] at h
    simp_rw [mul_add,Finset.sum_add_distrib] at h ⊢
    rw [hperm] at h
    exact h
  have hU (i : I) :
      movedMass σ a i*((b i*z i)^2+(lo*hi*z i/b i)^2) ≤
        (lo^2+hi^2)*(movedMass σ a i*(z i)^2) := by
    have h1 : lo^2 ≤ (b i)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hloB i)) (add_nonneg hlo.le (hb i).le)]
    have h2 : (b i)^2 ≤ hi^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hhiB i)) (add_nonneg hhi.le (hb i).le)]
    have hpoly : (b i)^2*(b i)^2+(lo*hi)^2 ≤
        (lo^2+hi^2)*(b i)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    have hpoint : (b i)^2+(lo*hi/b i)^2 ≤ lo^2+hi^2 := by
      calc
        _ = ((b i)^2*(b i)^2+(lo*hi)^2)/(b i)^2 := by
          field_simp [(hb i).ne'] <;> ring
        _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (hb i))).2 hpoly
    have h := mul_le_mul_of_nonneg_left hpoint (mul_nonneg (hm i) (sq_nonneg (z i)))
    convert h using 1 <;> ring
  have hsum :
      (∑ i,movedMass σ a i*((b i*z i)^2+(lo*hi*z i/b i)^2)) ≤
      (lo^2+hi^2)*(∑ i,movedMass σ a i*(z i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hU i
  have hz : 0 ≤ ∑ i,movedMass σ a i*(z i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have h := hs.trans (hsum.trans (mul_le_mul_of_nonneg_right hcap hz))
  have hpos : 0 < 2*lo*hi := by positivity
  by_contra! hn
  have hh := mul_pos hpos (sub_pos.mpr hn)
  nlinarith only [h,hh]

private theorem redirect_return (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (p q : I → ℝ) :
    bilinear (redirect θ k a σ G) p q=bilinear G p q+
      ∑ i,movedMass σ a i*(k*(p i*q i/(θ i)^2)-
        p i*q (σ i)/(θ i*θ (σ i))) := by
  have hswap (C : I → I → ℝ) :
      bilinear C p q=∑ i,∑ l,C l i*p i*q l := by
    unfold bilinear; exact Finset.sum_comm
  rw [hswap,hswap]
  have hterm (i : I) :
      (∑ l,redirect θ k a σ G l i*p i*q l)=
      (∑ l,G l i*p i*q l)+movedMass σ a i*(k*(p i*q i/(θ i)^2)-
        p i*q (σ i)/(θ i*θ (σ i))) := by
    simp_rw [redirect,sub_mul,add_mul,ite_mul,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp <;> ring
  simp_rw [hterm,Finset.sum_add_distrib]

/-- Literal cycle redistribution preserves each weighted column cap
and creates a zero on a crossing where the removed mass is attained. -/
theorem actual_cycle_redirect_budget_and_delete
    (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I) (G : I → I → ℝ)
    (hθ : ∀ i,0<θ i) (hk : 0≤k) (ha : 0<a)
    (hG : ∀ l i,0≤G l i)
    (hrem : ∀ i,σ i≠i → a/(θ i*θ (σ i))≤G (σ i) i)
    (hattain : ∃ i,σ i≠i ∧ a/(θ i*θ (σ i))=G (σ i) i) :
    (∀ l i,0≤redirect θ k a σ G l i) ∧
    (∀ i,weightedColumn θ k (redirect θ k a σ G) i=weightedColumn θ k G i) ∧
    (∃ i,σ i≠i ∧ redirect θ k a σ G (σ i) i=0) ∧
    (∀ l i,l≠i → l≠σ i → redirect θ k a σ G l i=G l i) := by
  refine ⟨redirect_nonneg θ k a σ G hθ hk ha.le hG hrem,
    redirect_budget θ k a σ G hθ,?_,?_⟩
  · obtain ⟨i,hi,he⟩ := hattain
    refine ⟨i,hi,?_⟩
    simp [redirect,movedMass,hi,he]
  · intro l i hli hlσ
    simp [redirect,hli,hlσ]

private theorem qstar_return (θ : I → ℝ) (k a : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (p b : I → ℝ) (L : ℝ)
    (hθ : ∀ i,0<θ i) (hb : ∀ i,0<b i)
    (hL : 0<L) (ha : 0≤a)
    (lo hi : ℝ) (hlo : 0 < lo) (hhi : 0 < hi)
    (hloB : ∀ i,lo ≤ b i) (hhiB : ∀ i,b i ≤ hi)
    (hratio : lo^2+hi^2 ≤ 2*k*lo*hi) :
    bilinear G p (fun i => p i/(L*(b i)^2))≤
      bilinear (redirect θ k a σ G) p (fun i => p i/(L*(b i)^2)) := by
  let z : I → ℝ := fun i => p i/(θ i*b i)
  have he (i : I) :
      p i*(p i/(L*(b i)^2))/(θ i)^2=(z i)^2/L := by
    dsimp [z]
    field_simp [hL.ne',(hb i).ne',(hθ i).ne'] <;> ring
  have hc (i : I) :
      p i*(p (σ i)/(L*(b (σ i))^2))/(θ i*θ (σ i))=
        z i*z (σ i)*(b i/b (σ i))/L := by
    dsimp [z]
    field_simp [hL.ne',(hb i).ne',(hb (σ i)).ne',
      (hθ i).ne',(hθ (σ i)).ne'] <;> ring
  rw [redirect_return]
  apply le_add_of_nonneg_right
  simp_rw [he,hc]
  have hc := div_le_div_of_nonneg_right
    (cyclic_interval_bound σ a lo hi k z b ha hlo hhi hloB hhiB hratio) hL.le
  have hcross :
      (∑ i,movedMass σ a i*(z i*z (σ i)*(b i/b (σ i))/L)) ≤
        ∑ i,movedMass σ a i*(k*(z i)^2/L) := by
    calc
      _ = (∑ i,movedMass σ a i*(z i*z (σ i)*(b i/b (σ i))))/L := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ k*(∑ i,movedMass σ a i*(z i)^2)/L := hc
      _ = _ := by
        rw [Finset.mul_sum,Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  exact sub_nonneg.mpr (by
    simpa only [mul_div_assoc] using hcross)

/-- For the actual rowProbability, if the new row coefficients have
a bounded interval satisfying the Kantorovich ratio cap, a
permutation-cycle refund preserves all tests.
The proof evaluates the original gate at the exact new reciprocal
partner; it does not assert return monotonicity at arbitrary pairs. -/
theorem actual_cycle_redirect_row_gate
    (θ : I → ℝ) (k a t ε U : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (hθ : ∀ i,0<θ i)
    (hk : 1≤k) (ha : 0≤a) (ht : 0<t) (hε : 0≤ε)
    (hU : 0≤U) (hratio : t^2+(t+ε*U)^2≤2*k*t*(t+ε*U))
    (hG : ∀ l i,0≤G l i)
    (hrem : ∀ i,σ i≠i → a/(θ i*θ (σ i))≤G (σ i) i)
    (hcap : ∀ i l,weightedColumn θ k G i≤θ l*U)
    (H : ∀ p q,prob p → prob q → rowProbability t (fun l i=>ε*G l i) p q) :
    ∀ p q,prob p → prob q →
      rowProbability t (fun l i=>ε*redirect θ k a σ G l i) p q := by
  let G' := redirect θ k a σ G
  have hG' : ∀ l i,0≤G' l i := redirect_nonneg θ k a σ G hθ (by linarith) ha hG hrem
  have hG'U (l i : I) : G' l i≤U := by
    have H1 : θ l*G' l i≤θ l*(if l=i then 1 else k)*G' l i := by
      by_cases h : l=i
      · simp [h]
      · simp only [h,if_false]
        nlinarith only [mul_nonneg (mul_nonneg (hθ l).le (hG' l i)) (sub_nonneg.mpr hk)]
    have H2 : θ l*(if l=i then 1 else k)*G' l i≤weightedColumn θ k G' i := by
      unfold weightedColumn
      exact Finset.single_le_sum (fun j _=>mul_nonneg (mul_nonneg (hθ j).le
        (show 0 ≤ (if j=i then 1 else k) by split <;> linarith)) (hG' j i)) (Finset.mem_univ l)
    have H3 : weightedColumn θ k G' i≤θ l*U := by
      dsimp [G']; rw [redirect_budget θ k a σ G hθ]; exact hcap i l
    exact (mul_le_mul_iff_right₀ (hθ l)).mp (H1.trans (H2.trans H3))
  intro p q hp hq
  haveI : Nonempty I := by
    have hn : ∃ i, 0 < p i := by
      by_contra! hn
      have hz (i : I) : p i=0 := le_antisymm (hn i) (hp.1 i)
      have hs := hp.2
      simp [hz] at hs
    exact ⟨hn.choose⟩
  let b : I → ℝ := fun i=>t+∑ j,ε*G' i j*p j
  have hb (i : I) : t≤b i := by
    dsimp [b]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>mul_nonneg
      (mul_nonneg hε (hG' i j)) (hp.1 j))
  have hbU (i : I) : b i≤t+ε*U := by
    have hh : (∑ j,ε*G' i j*p j)≤∑ j,ε*U*p j :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hG'U i j) hε) (hp.1 j)
    rw [←Finset.mul_sum,hp.2,mul_one] at hh
    dsimp [b]; linarith
  have hb0 (i : I) : 0<b i := ht.trans_le (hb i)
  let L : ℝ := ∑ i,p i/(b i)^2
  have hL : 0<L := by
    have hn : ∃ i,0<p i := by
      by_contra! hn
      have hz (i : I) : p i=0 := le_antisymm (hn i) (hp.1 i)
      have hs := hp.2
      simp [hz] at hs
    obtain ⟨i,hi⟩ := hn
    exact (div_pos hi (sq_pos_of_pos (hb0 i))).trans_le
      (Finset.single_le_sum (fun j _=>div_nonneg (hp.1 j) (sq_nonneg _)) (Finset.mem_univ i))
  let q0 : I → ℝ := fun i=>p i/(L*(b i)^2)
  have hq0 : prob q0 := by
    refine ⟨fun i=>div_nonneg (hp.1 i) (mul_nonneg hL.le (sq_nonneg _)),?_⟩
    dsimp [q0]
    have he (i : I) : p i/(L*(b i)^2)=(p i/(b i)^2)/L := by
      field_simp [hL.ne',(hb0 i).ne'] <;> ring
    simp_rw [he,←Finset.sum_div]
    exact div_self hL.ne'
  have hinc : bilinear G p q0≤bilinear G' p q0 :=
    qstar_return θ k a σ G p b L hθ hb0 hL ha t (t+ε*U)
      ht (by positivity) hb hbU hratio
  have hscale (C : I→I→ℝ) :
      bilinear (fun l i=>ε*C l i) p q0=ε*bilinear C p q0 := by
    unfold bilinear
    simp_rw [mul_assoc,←Finset.mul_sum]
  have htest := H p q0 hp hq0
  change (∑ i,Real.sqrt (p i*q0 i))^2≤t+bilinear (fun l i=>ε*G l i) p q0 at htest
  rw [hscale] at htest
  have hnew : (∑ i,Real.sqrt (p i*q0 i))^2≤t+ε*bilinear G' p q0 :=
    htest.trans (add_le_add_right (mul_le_mul_of_nonneg_left hinc hε) t)
  let R : ℝ := ∑ i,p i/b i
  have hR : 0≤R := Finset.sum_nonneg fun i _=>div_nonneg (hp.1 i) (hb0 i).le
  have hroot (i : I) : Real.sqrt (p i*q0 i)=(p i/b i)/Real.sqrt L := by
    have he : p i*q0 i=(p i/b i)^2/L := by
      dsimp [q0]
      field_simp [hL.ne',(hb0 i).ne'] <;> ring
    rw [he,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (div_nonneg (hp.1 i) (hb0 i).le)]
  have hF : (∑ i,Real.sqrt (p i*q0 i))^2=R^2/L := by
    simp_rw [hroot,←Finset.sum_div,div_pow,Real.sq_sqrt hL.le]
    rfl
  have hscore : t+ε*bilinear G' p q0=R/L := by
    have he : (∑ i,b i*q0 i)=R/L := by
      have hx (i : I) : b i*q0 i=(p i/b i)/L := by
        dsimp [q0]; field_simp [hL.ne',(hb0 i).ne'] <;> ring
      simp_rw [hx,←Finset.sum_div]
      rfl
    have hh₀ := score_denom (fun l i=>ε*G' l i) p q0 hq0 t
    have hh : (∑ i,b i*q0 i)=t+ε*bilinear G' p q0 := by
      rw [hscale G'] at hh₀
      simpa only [b,mul_comm] using hh₀
    exact hh.symm.trans he
  rw [hF,hscore] at hnew
  have hs : R^2≤R := (div_le_div_iff_of_pos_right hL).1 hnew
  have hR1 : R≤1 := by
    by_contra! h
    have hh := mul_pos (show 0<R by linarith) (sub_pos.mpr h)
    nlinarith only [hs,hh]
  exact reciprocal_row (fun l i=>ε*G' l i) p q hq hp t hb0 hR1

/-- The all-physical-size coefficient regime is t ≥ 1/2 and
ε U ≤ 1: every integer reference cost k ≥ 2 preserves the full gate.
This is the local cycle step, prior to finite iteration. -/
theorem actual_cycle_redirect_physical_row_gate
    (θ : I → ℝ) (k a t ε U : ℝ) (σ : Equiv.Perm I)
    (G : I → I → ℝ) (hθ : ∀ i,0<θ i)
    (hk : 2≤k) (ha : 0≤a) (ht : 1/2≤t) (hε : 0≤ε)
    (hU : 0≤U) (hsize : ε*U≤1)
    (hG : ∀ l i,0≤G l i)
    (hrem : ∀ i,σ i≠i → a/(θ i*θ (σ i))≤G (σ i) i)
    (hcap : ∀ i l,weightedColumn θ k G i≤θ l*U)
    (H : ∀ p q,prob p → prob q → rowProbability t (fun l i=>ε*G l i) p q) :
    ∀ p q,prob p → prob q →
      rowProbability t (fun l i=>ε*redirect θ k a σ G l i) p q := by
  have hv : 0≤ε*U := mul_nonneg hε hU
  have hvt : ε*U≤2*t := by linarith
  have hpos : 0<t := by linarith
  have hbound : t^2+(t+ε*U)^2≤2*k*t*(t+ε*U) := by
    have h1 : (ε*U)^2≤2*t*(ε*U) := by
      nlinarith only [mul_nonneg hv (sub_nonneg.mpr hvt)]
    have h2 : 0≤(k-2)*t*(t+ε*U) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hpos.le) (by positivity)
    nlinarith only [h1,h2,sq_nonneg t]
  exact actual_cycle_redirect_row_gate θ k a t ε U σ G hθ (by linarith) ha
    hpos hε hU hbound hG hrem hcap H

end
end D5.S3.Quantum.Recovery.Projection.CycleRouteElimination
