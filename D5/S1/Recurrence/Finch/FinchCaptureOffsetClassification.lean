/- GID: D5/S1/Recurrence/Finch/FinchCaptureOffsetClassification
   generality: I
   mirror-B: D5/B/S1/Recurrence/Finch/FinchCaptureOffsetClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Source recurrence A with least eventual period four has capture offset 9 at k=2 and 6 for k>=3 -/

import D5.S0.Certificates.FinchConjecture23CaptureOffsetRefutation
import Mathlib.Data.Nat.Find

/-! The capture offset in Finch recurrence (A), arXiv:2610.34300v1, section 7.
The source definitions are imported unchanged. Least eventual period four forces
the residue class 2 or 3 modulo four. The offset is nine at k=2 and six otherwise.
The original universal offset-six statement remains refuted. -/

namespace D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification

open Trureturing.OpenProblems.FinchConjecture23CaptureOffset

private abbrev F := ZMod 3

private def pat (k n : ℕ) : F :=
  if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else
  if n % 4 = 2 ∧ k % 4 = 2 then 1 else 2

private theorem pat_zero {k n : ℕ} : pat k n = 0 ↔ n % 4 = 0 := by
  unfold pat
  split
  · simp_all
  · split <;> simp_all
    split <;> decide

private theorem pat_step {k n : ℕ} (hk : k % 4 = 2 ∨ k % 4 = 3) (hn : k ≤ n) :
    pat k n = pat k (n-1) + pat k (n-k)^2 := by
  have h : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hk with hk|hk <;> rcases h with h|h|h|h
  · simp only [pat,hk,h,show (n-1)%4=3 by omega,show (n-k)%4=2 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=0 by omega,show (n-k)%4=3 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=1 by omega,show (n-k)%4=0 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=2 by omega,show (n-k)%4=1 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=3 by omega,show (n-k)%4=1 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=0 by omega,show (n-k)%4=2 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=1 by omega,show (n-k)%4=3 by omega]; decide
  · simp only [pat,hk,h,show (n-1)%4=2 by omega,show (n-k)%4=0 by omega]; decide

private theorem bits (x y : F) : x^2 = y^2 ↔ (x = 0 ↔ y = 0) := by
  revert x y
  decide

private theorem block (a b c u v w t : F) (h1 : a = 0 + u^2)
    (h2 : b = a + v^2) (h3 : c = b + w^2) (h4 : 0 = c + t^2)
    (ha : a ≠ 0) (_hb : b ≠ 0) (hc : c ≠ 0) :
    a = 1 ∧ c = 2 ∧ (v = 0 → b = 1) ∧ (w = 0 → b = 2) := by
  have sq (z : F) : z^2 = 0 ∨ z^2 = 1 := by revert z; decide
  have z₁ : a = 1 := by
    rcases sq u with h|h
    · exact (ha (by rw [h1,h,add_zero])).elim
    · rw [h1,h,zero_add]
  have z₂ : c = 2 := by
    rcases sq t with h|h
    · rw [h,add_zero] at h4; exact (hc h4.symm).elim
    rw [h] at h4
    revert h4
    exact (by decide : ∀ q : F, 0 = q + 1 → q = 2) c
  refine ⟨z₁,z₂,fun h => by simpa [h,z₁] using h2,?_⟩
  intro h
  simpa [h,z₂] using h3.symm

private theorem early {k : ℕ} {x : ℕ → F} (hk : 3 ≤ k) (hx : IsSourceSequence k x) :
    (∀ n, k ≤ n → n < 2*k → x n = 1) ∧ x (2*k) = 2 ∧ x (2*k+1) = 0 := by
  have one (n : ℕ) (h : k ≤ n) (u : n < 2*k) : x n = 1 := by
    induction n, h using Nat.le_induction with
    | base => exact hx.2.1
    | succ n hn ih =>
      rw [hx.2.2 _ (by omega),hx.1 (n+1-k) (by omega) (by omega)]
      simpa using ih (by omega)
  have two : x (2*k) = 2 := by
    rw [hx.2.2 _ (by omega),one _ (by omega) (by omega),one _ (by omega) (by omega)]
    decide
  refine ⟨one,two,?_⟩
  rw [hx.2.2 _ (by omega),Nat.add_sub_cancel,two,one _ (by omega) (by omega)]
  decide




private theorem run_iff {k s z : ℕ} {x : ℕ → F} (run : IsRun k x s (gaps k))
    (ez : z = s + 4 * gaps k) {n : ℕ} (lo : s ≤ n) (hi : n ≤ z) :
    x n = 0 ↔ (n-s)%4 = 0 := by
  constructor
  · intro h
    by_contra bad
    exact run.2.2.2 n (by omega) (by omega) bad h
  · intro h
    have e : n = s + 4*((n-s)/4) := by omega
    exact e.symm ▸ run.2.2.1 ((n-s)/4) (by omega)

private theorem four {k s z : ℕ} {x : ℕ → F} (hx : IsSourceSequence k x)
    (run : IsRun k x s (gaps k)) (ez : z = s + 4 * gaps k)
    {t : ℕ} (lo : s+4 ≤ t) (hi : t ≤ z) (phase : (t-s)%4=0) :
    x (t-3) = 1 ∧ x (t-1) = 2 ∧ (x (t-2-k) = 0 → x (t-2) = 1) ∧
      (x (t-1-k) = 0 → x (t-2) = 2) := by
  have sk := run.1
  have a := hx.2.2 (t-3) (by omega)
  have b := hx.2.2 (t-2) (by omega)
  have c := hx.2.2 (t-1) (by omega)
  have d := hx.2.2 t (by omega)
  rw [show t-3-1=t-4 by omega,(run_iff run ez (n:=t-4) (by omega) (by omega)).2 (by omega)] at a
  rw [show t-2-1=t-3 by omega] at b
  rw [show t-1-1=t-2 by omega] at c
  rw [(run_iff run ez (n:=t) (by omega) hi).2 phase] at d
  apply block _ _ _ _ _ _ _ a b c d
  all_goals rw [Ne,run_iff run ez (by omega) (by omega)]; omega

private theorem tail_pat {k s z : ℕ} {x : ℕ → F} (hk : k % 4 = 2 ∨ k % 4 = 3)
    (hx : IsSourceSequence k x) (run : IsRun k x s (gaps k)) (ez : z = s + 4 * gaps k) :
    ∀ n, z-3 ≤ n → x n = pat k (n-s) := by
  have sk := run.1
  have ar : (k%4=2 ∧ z=s+k+2) ∨ (k%4=3 ∧ z=s+k+1) := by
    unfold gaps at ez; omega
  obtain ⟨a,d,b,c⟩ := four hx run ez (t:=z) (by omega) le_rfl (by omega)
  have zs : x s = 0 := by simpa using run.2.2.1 0 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases e : n ≤ z
    · rcases (show n=z-3 ∨ n=z-2 ∨ n=z-1 ∨ n=z by omega) with e|e|e|e
      · rw [e,a]; simp [pat,show (z-3-s)%4=1 by omega]
      · rw [e]
        rcases ar with ⟨r,h⟩|⟨r,h⟩
        · rw [b (by rwa [show z-2-k=s by omega])]
          simp [pat,r,show (z-2-s)%4=2 by omega]
        · rw [c (by rwa [show z-1-k=s by omega])]
          simp [pat,r,show (z-2-s)%4=2 by omega]
      · rw [e,d]; simp [pat,show (z-1-s)%4=3 by omega]
      · rw [e,(run_iff run ez (n:=z) (by omega) le_rfl).2 (by omega)]
        simp [pat,show (z-s)%4=0 by omega]
    have sq : x (n-k)^2 = pat k (n-k-s)^2 := by
      by_cases h : n-k ≤ z
      · rw [bits,pat_zero,run_iff run ez (by omega) h]
      · rw [ih (n-k) (by omega) (by omega)]
    rw [hx.2.2 n (by omega), ih (n-1) (by omega) (by omega),sq,
        pat_step hk (n:=n-s) (by omega),show n-1-s=n-s-1 by omega,show n-k-s=n-s-k by omega]




private theorem before {k s z : ℕ} {x : ℕ → F} (hk : 6 ≤ k)
    (h : k % 4 = 2 ∨ k % 4 = 3) (hx : IsSourceSequence k x)
    (run : IsRun k x s (gaps k)) (ez : z = s + 4*gaps k) :
    ∀ n, z-5 ≤ n → x n = pat k (n-s) := by
  have sk := run.1
  have len : 8 ≤ 4 * gaps k := by unfold gaps; omega
  have prev := four hx run ez (t:=z-4) (by omega) (by omega) (by omega)
  intro n hn
  rcases (show n=z-5 ∨ n=z-4 ∨ z-3≤n by omega) with e|e|e
  · rw [e,show z-5=z-4-1 by omega,prev.2.1]
    simp [pat,show (z-4-1-s)%4=3 by omega]
  · rw [e,(run_iff run ez (n:=z-4) (by omega) (by omega)).2 (by omega)]
    simp [pat,show (z-4-s)%4=0 by omega]
  exact tail_pat h hx run ez n e

private theorem large_offset {k s z : ℕ} {x : ℕ → F} (hk : 6 ≤ k)
    (h : k % 4 = 2 ∨ k % 4 = 3) (hx : IsSourceSequence k x)
    (run : IsRun k x s (gaps k)) (ez : z = s + 4*gaps k)
    (cap : IsCapturePoint k x z) : IsPreperiod x (z-6) := by
  have sk := run.1
  have len : 8 ≤ 4 * gaps k := by unfold gaps; omega
  have zs : x s = 0 := by simpa using run.2.2.1 0 (by omega)
  have late : 2*k < s := by
    obtain ⟨one,two,_⟩ := early (by omega) hx
    by_contra! e
    rcases eq_or_lt_of_le e with e|e
    · rw [e,two] at zs; contradiction
    · rw [one s (by omega) e] at zs; contradiction
  have p := before hk h hx run ez
  constructor
  · intro n hn
    rw [p (n+4) (by omega),p n (by omega)]
    unfold pat
    rw [show (n+4-s)%4=(n-s)%4 by omega]
  intro m hm
  change ∀ n, m < n → x (n+4) = x n at hm
  by_contra! lt
  have eq (n : ℕ) (hn : z-6 ≤ n) : x n = pat k (n-s) := by
    rw [← hm n (by omega),p _ (by omega)]
    unfold pat
    rw [show (n+4-s)%4=(n-s)%4 by omega]
  have prev := four hx run ez (t:=z-4) (by omega) (by omega) (by omega)
  have e7 : x (z-7) = pat k (z-7-s) := by
    rw [show z-7=z-4-3 by omega,prev.1]
    simp [pat,show (z-4-3-s)%4=1 by omega]
  have prior (i : ℕ) (lo : s-4 ≤ i) (hi : i < s) : x i = 0 ↔ i = s-4 := by
    have hz : z = s+k+2 ∨ z=s+k+1 := by unfold gaps at ez; omega
    have r := hx.2.2 (i+k) (by omega)
    rw [Nat.add_sub_cancel,eq _ (by omega)] at r
    have aux : x (i+k-1) = pat k (i+k-1-s) := by
      by_cases ht : i+k-1 = z-7
      · rw [ht,e7]
      exact eq _ (by omega)
    rw [aux] at r
    have bit : x i ^ 2 = pat k (i+4-s)^2 := by
      have t : pat k (i+k+4-s) = pat k (i+k+4-s-1) + pat k (i+k+4-s-k)^2 :=
        pat_step h (by omega)
      rw [show i+k+4-s-k=i+4-s by omega] at t
      have rep (a b : ℕ) (hr : a%4=b%4) : pat k a = pat k b := by unfold pat; rw [hr]
      rw [rep (i+k+4-s) (i+k-s) (by omega),
          rep (i+k+4-s-1) (i+k-1-s) (by omega)] at t
      exact add_left_cancel (r.symm.trans t)
    rw [(bits _ _).mp bit,pat_zero]
    omega
  have earlier : IsRun k x (s-4) (gaps k) := by
    refine ⟨by omega, run.2.1,?_,?_⟩
    · intro i hi
      by_cases e : i=0
      · subst i
        simpa using (prior (s-4) le_rfl (by omega)).2 rfl
      exact (run_iff run ez (by omega) (by omega)).2 (by omega)
    intro n lo hi off
    by_cases e : n < s
    · exact fun q => off (by have := (prior n lo.le e).1 q; omega)
    exact fun q => off (by have := (run_iff run ez (n:=n) (by omega) (by omega)).1 q; omega)
  have hz := cap.2 (show s-4+4*gaps k ∈ {t : ℕ | ∃ r : ℕ, IsRun k x r (gaps k) ∧ t = r+4*gaps k}
    from ⟨_,earlier,rfl⟩)
  omega


private theorem periodic_mod {x : ℕ → F} {m : ℕ}
    (h : ∀ n, m < n → x (n+4) = x n)
    {a b : ℕ} (ha : m < a) (hb : m < b) (e : a%4=b%4) : x a = x b := by
  have go (n : ℕ) (hn : m < n) : x n = x (m+1+(n-(m+1))%4) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases t : n ≤ m+4
      · congr 1; omega
      have r := h (n-4) (by omega)
      rw [show n-4+4=n by omega] at r
      rw [r,ih (n-4) (by omega) (by omega)]
      congr 1; omega
  rw [go a ha,go b hb]
  congr 1; omega


set_option synthInstance.maxSize 4096 in
private theorem late_zeros {k : ℕ} {x : ℕ → F} (hk : 2 ≤ k)
    (hx : IsSourceSequence k x) (hp : HasLeastEventualPeriod x 4) :
    ∃ m s, (∀ n, m < n → x (n+4) = x n) ∧ m+k+1 ≤ s ∧
      ∀ n, m < n → (x n = 0 ↔ n%4 = s%4) := by
  obtain ⟨m,per⟩ := hp.1.2
  let a := m+k+1
  have ha : m < a := by unfold a; omega
  have not_all : ¬ (x a = 0 ∧ x (a+1) = 0 ∧ x (a+2) = 0 ∧ x (a+3) = 0) := by
    rintro ⟨ha0,ha1,ha2,ha3⟩
    have zero (n : ℕ) (hn : m < n) : x n = 0 := by
      have e : n%4=a%4 ∨ n%4=(a+1)%4 ∨ n%4=(a+2)%4 ∨ n%4=(a+3)%4 := by omega
      rcases e with e|e|e|e <;> rw [periodic_mod per hn (by omega) e] <;> assumption
    have low := hp.2 (show IsEventualPeriod x 1 from ⟨by decide,m,fun n hn =>
      (zero _ (by omega)).trans (zero n hn).symm⟩)
    omega
  have step (n : ℕ) (hn : m < n) : x (n+k) = x (n+k-1) + x n ^ 2 := by
    rw [hx.2.2 _ (by omega),Nat.add_sub_cancel]
  have sum : x a^2 + x (a+1)^2 + x (a+2)^2 + x (a+3)^2 = 0 := by
    have e := per (a+k-1) (by omega)
    rw [show a+k-1+4=a+3+k by omega,step (a+3) (by omega),
      show a+3+k-1=a+2+k by omega,step (a+2) (by omega),
      show a+2+k-1=a+1+k by omega,step (a+1) (by omega),
      show a+1+k-1=a+k by omega,step a ha] at e
    apply add_left_cancel (a := x (a+k-1))
    simpa only [add_assoc,add_zero] using e
  have local4 : ∀ u v w y : F, u^2+v^2+w^2+y^2=0 →
      ¬ (u=0 ∧ v=0 ∧ w=0 ∧ y=0) →
      (u=0 ∧ v≠0 ∧ w≠0 ∧ y≠0) ∨ (u≠0 ∧ v=0 ∧ w≠0 ∧ y≠0) ∨
      (u≠0 ∧ v≠0 ∧ w=0 ∧ y≠0) ∨ (u≠0 ∧ v≠0 ∧ w≠0 ∧ y=0) := by decide
  have pattern : ∃ s, a ≤ s ∧ ∀ n, m < n → (x n = 0 ↔ n%4=s%4) := by
    rcases local4 _ _ _ _ sum not_all with q|q|q|q
    · refine ⟨a,le_rfl,?_⟩
      intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := q
      have e : n%4=a%4 ∨ n%4=(a+1)%4 ∨ n%4=(a+2)%4 ∨ n%4=(a+3)%4 := by omega
      rcases e with e|e|e|e <;> rw [periodic_mod per hn (by omega) e] <;>
        simp only [h0,h1,h2,h3,true_iff,false_iff] <;> omega
    · refine ⟨a+1,by omega,?_⟩
      intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := q
      have e : n%4=a%4 ∨ n%4=(a+1)%4 ∨ n%4=(a+2)%4 ∨ n%4=(a+3)%4 := by omega
      rcases e with e|e|e|e <;> rw [periodic_mod per hn (by omega) e] <;>
        simp only [h0,h1,h2,h3,true_iff,false_iff] <;> omega
    · refine ⟨a+2,by omega,?_⟩
      intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := q
      have e : n%4=a%4 ∨ n%4=(a+1)%4 ∨ n%4=(a+2)%4 ∨ n%4=(a+3)%4 := by omega
      rcases e with e|e|e|e <;> rw [periodic_mod per hn (by omega) e] <;>
        simp only [h0,h1,h2,h3,true_iff,false_iff] <;> omega
    · refine ⟨a+3,by omega,?_⟩
      intro n hn
      obtain ⟨h0,h1,h2,h3⟩ := q
      have e : n%4=a%4 ∨ n%4=(a+1)%4 ∨ n%4=(a+2)%4 ∨ n%4=(a+3)%4 := by omega
      rcases e with e|e|e|e <;> rw [periodic_mod per hn (by omega) e] <;>
        simp only [h0,h1,h2,h3,true_iff,false_iff] <;> omega
  obtain ⟨s,hs,h⟩ := pattern
  exact ⟨m,s,per,hs,h⟩

private theorem residue {k : ℕ} {x : ℕ → F} (hk : 2 ≤ k)
    (hx : IsSourceSequence k x) (hp : HasLeastEventualPeriod x 4) :
    k%4=2 ∨ k%4=3 := by
  obtain ⟨m,s,_,hs,zeros⟩ := late_zeros hk hx hp
  have zs : x s = 0 := (zeros s (by omega)).2 rfl
  have cases : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases cases with h|h|h|h
  · have prev : x (s-1) ≠ 0 := fun e => by
      have := (zeros (s-1) (by omega)).1 e
      omega
    have delayed : x (s-k) = 0 := (zeros _ (by omega)).2 (by omega)
    have r := hx.2.2 s (by omega)
    rw [zs,delayed] at r
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at r
    exact (prev r.symm).elim
  · have next : x (s+1) ≠ 0 := fun e => by
      have := (zeros (s+1) (by omega)).1 e
      omega
    have delayed : x (s+1-k) = 0 := (zeros _ (by omega)).2 (by omega)
    have r := hx.2.2 (s+1) (by omega)
    rw [show s+1-1=s by omega,zs,delayed] at r
    simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at r
    exact (next r).elim
  · exact Or.inl h
  · exact Or.inr h


private theorem capture_exists {k : ℕ} {x : ℕ → F} (hk : 2 ≤ k)
    (hx : IsSourceSequence k x) (hp : HasLeastEventualPeriod x 4) :
    ∃ z, IsCapturePoint k x z := by
  obtain ⟨m,s,_,hs,h⟩ := late_zeros hk hx hp
  have run : IsRun k x s (gaps k) := by
    refine ⟨by omega,by unfold gaps; omega,?_,?_⟩
    · intro i _
      exact (h _ (by omega)).2 (by omega)
    · intro n hn _ off he
      have := (h n (by omega)).1 he
      omega
  classical
  let P (t : ℕ) := ∃ r : ℕ, IsRun k x r (gaps k) ∧ t = r+4*gaps k
  have ex : ∃ t, P t := ⟨_,s,run,rfl⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩




private theorem three {x : ℕ → F} (hx : IsSourceSequence 3 x) :
    IsCapturePoint 3 x 11 ∧ IsPreperiod x 5 := by
  obtain ⟨one,two,zero⟩ := early (by decide) hx
  have a : x 4 = 1 := one 4 (by decide) (by decide)
  have b : x 5 = 1 := one 5 (by decide) (by decide)
  change x 6 = 2 at two
  change x 7 = 0 at zero
  have e8 : x 8 = 1 := by
    have h : x 8 = x 7 + x 5 ^ 2 := hx.2.2 8 (by decide)
    rw [h,zero,b]; decide
  have e9 : x 9 = 2 := by
    have h : x 9 = x 8 + x 6 ^ 2 := hx.2.2 9 (by decide)
    rw [h,e8,two]; decide
  have e10 : x 10 = 2 := by
    have h : x 10 = x 9 + x 7 ^ 2 := hx.2.2 10 (by decide)
    rw [h,e9,zero]; decide
  have e11 : x 11 = 0 := by
    have h : x 11 = x 10 + x 8 ^ 2 := hx.2.2 11 (by decide)
    rw [h,e10,e8]; decide
  have r : IsRun 3 x 7 (gaps 3) := by
    change IsRun 3 x 7 1
    refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact zero
      · exact e11
    intro n lo hi _
    rcases (show n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl
    · rw [e8]; decide
    · rw [e9]; decide
    · rw [e10]; decide
  constructor
  · refine ⟨⟨7,r,rfl⟩,?_⟩
    rintro t ⟨s,run,rfl⟩
    have hs := run.1
    have h : x s = 0 := by simpa using run.2.2.1 0 (by omega)
    have gt : 7 ≤ s := by
      by_contra! low
      rcases (show s=4 ∨ s=5 ∨ s=6 by omega) with rfl|rfl|rfl
      · rw [a] at h; contradiction
      · rw [b] at h; contradiction
      · rw [two] at h; contradiction
    change 11 ≤ s+4*1
    omega
  constructor
  · intro n hn
    have p := tail_pat (k:=3) (by decide) hx r (z:=11) rfl
    rcases (show n=6 ∨ n=7 ∨ 8≤n by omega) with rfl|rfl|h
    · exact e10.trans two.symm
    · exact e11.trans zero.symm
    · rw [p _ (by omega),p n (by omega)]
      unfold pat
      rw [show (n+4-7)%4=(n-7)%4 by omega]
  intro m hm
  by_contra! bad
  have h : x 9 = x 5 := hm 5 bad
  rw [e9,b] at h
  contradiction

private theorem capture_offset {k : ℕ} {x : ℕ → F} (hk : 3 ≤ k)
    (hx : IsSourceSequence k x) (res : k%4=2 ∨ k%4=3)
    (per : HasLeastEventualPeriod x 4) :
    ∃ z μ, IsCapturePoint k x z ∧ IsPreperiod x μ ∧ (z : ℤ) - (μ : ℤ) = 6 := by
  by_cases e : k = 3
  · subst k
    exact ⟨11,5,(three hx).1,(three hx).2,by decide⟩
  obtain ⟨z,cap⟩ := capture_exists (by omega) hx per
  obtain ⟨s,run,ez⟩ := cap.1
  have len := run.2.1
  have sk := run.1
  exact ⟨z,z-6,cap,large_offset (by omega) res hx run ez cap,by omega⟩



private def seq (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : F :=
  if n < k then 0 else if n = k then 1 else
    seq k hk (n-1) + seq k hk (n-k)^2
termination_by n
decreasing_by all_goals omega

private theorem source (k : ℕ) (hk : 2 ≤ k) : IsSourceSequence k (seq k hk) := by
  refine ⟨fun n _ hn => ?_,?_,fun n hn => ?_⟩
  · rw [seq,ite_eq_left hn]
  · rw [seq,ite_eq_right (by omega),ite_eq_left rfl]
  · rw [seq,ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem two {x : ℕ → F} (hx : IsSourceSequence 2 x) :
    IsCapturePoint 2 x 9 ∧ IsPreperiod x 0 := by
  have form (n : ℕ) (hn : 1 ≤ n) : x n = pat 2 (n-1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n ≤ 2
      · rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
        · exact hx.1 1 (by decide) (by decide)
        · exact hx.2.1
      rw [hx.2.2 n (by omega),ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega),show n-2-1=n-1-2 by omega]
      exact (pat_step (by decide : 2%4=2 ∨ 2%4=3) (by omega : 2 ≤ n-1)).symm
  have zero (n : ℕ) (hn : 1 ≤ n) : x n = 0 ↔ (n-1)%4=0 := by
    rw [form n hn,pat_zero]
  constructor
  · change IsLeast {t : ℕ | ∃ s, IsRun 2 x s 1 ∧ t=s+4*1} 9
    refine ⟨⟨5,⟨by decide,by decide,?_,?_⟩,rfl⟩,?_⟩
    · intro i hi
      exact (zero _ (by omega)).2 (by omega)
    · intro n lo hi _ eq
      have := (zero n (by omega)).1 eq
      omega
    · rintro t ⟨s,r,rfl⟩
      have := r.1
      have zz : x s = 0 := by simpa using r.2.2.1 0 (by decide)
      have := (zero s (by omega)).1 zz
      omega
  refine ⟨?_, fun _ _ => Nat.zero_le _⟩
  intro n hn
  rw [form _ (by omega),form n hn]
  unfold pat
  rw [show (n+4-1)%4=(n-1)%4 by omega]

private theorem classify {k : ℕ} {x : ℕ → F} (hk : 2 ≤ k)
    (hx : IsSourceSequence k x) (res : k%4=2 ∨ k%4=3)
    (per : HasLeastEventualPeriod x 4) :
    ∃ z μ, IsCapturePoint k x z ∧ IsPreperiod x μ ∧
      (z : ℤ) - (μ : ℤ) = (if k = 2 then 9 else 6) := by
  by_cases e : k = 2
  · subst k
    exact ⟨9,0,(two hx).1,(two hx).2,by decide⟩
  rw [ite_eq_right e]
  exact capture_offset (by omega) hx res per

theorem result :
    (∀ k : ℕ, 2 ≤ k → ∃ x : ℕ → ZMod 3, IsSourceSequence k x) ∧
    (∀ k : ℕ, ∀ x : ℕ → ZMod 3, 2 ≤ k → IsSourceSequence k x →
      HasLeastEventualPeriod x 4 →
      ∃ z μ, IsCapturePoint k x z ∧ IsPreperiod x μ ∧
        (z : ℤ) - (μ : ℤ) = (if k = 2 then 9 else 6)) := by
  exact ⟨fun k hk => ⟨seq k hk, source k hk⟩, fun k x hk hx per =>
    classify hk hx (residue hk hx per) per⟩


end D5.S1.Recurrence.Finch.FinchCaptureOffsetClassification
