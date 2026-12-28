/- GID: D5/S3/Quantum/Recovery/Projection/DirectedThreeRoot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/DirectedThreeRoot
   mirror-E: none(waiver:exact-directed-root-finite-certificate)
   anchors: []
   utility: none
   digest: Exact finite closed directed ternary stationary Markov gate via cubic shift and binary boundary tests. -/
import D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
import Mathlib.Tactic
open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
noncomputable section
set_option autoImplicit false

def app (K : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ j,K i j*x j

def raw (r x y : Fin 3 → ℝ) : ℝ :=
  y 0*y 1*y 2-r 0*x 0*y 1*y 2-r 1*x 1*y 0*y 2-r 2*x 2*y 0*y 1

def curv (r x y : Fin 3 → ℝ) : ℝ := ∑ i,r i*(x i*y i-(y i)^2)

def cubic (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  raw r x (app K x)

def qform (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  curv r x (app K x)

theorem raw_shift_identity (r x y : Fin 3 → ℝ) (a : ℝ) :
    raw r (fun i=>a+x i) (fun i=>a+y i) =
      raw r x y+a*curv r x y+
      (1-∑ i,r i)*(a^3+a^2*(∑ i,y i)+a*(y 0*y 1+y 0*y 2+y 1*y 2))+
      (∑ i,r i*(y i-x i))*(a^2+a*(∑ i,y i)) := by
  simp [raw,curv,Fin.sum_univ_three]
  ring

theorem app_shift (K : Fin 3 → Fin 3 → ℝ) (hrow : ∀ i,∑ j,K i j=1)
    (x : Fin 3 → ℝ) (a : ℝ) (i : Fin 3) :
    app K (fun j=>a+x j) i=a+app K x i := by
  simp only [app,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hrow,one_mul]

theorem station_diff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (x : Fin 3 → ℝ) :
    ∑ i,r i*(app K x i-x i)=0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,app,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,hstat,sub_self]

theorem cubic_shift (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (x : Fin 3 → ℝ) (a : ℝ) :
    cubic r K (fun j=>a+x j)=cubic r K x+a*qform r K x := by
  unfold cubic qform
  have he : app K (fun j=>a+x j) = (fun i=>a+app K x i) :=
    funext (app_shift K hrow x a)
  rw [he,raw_shift_identity,hr,station_diff r K hstat x]
  ring

theorem cubic_orthant_iff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) :
    (∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → 0≤cubic r K x) ↔
    (∀ x : Fin 3 → ℝ,0≤qform r K x) ∧
    (∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → (∃ i,x i=0) → 0≤cubic r K x) := by
  constructor
  · intro H
    refine ⟨?_,fun x hx _=>H x hx⟩
    intro x
    by_contra! hn
    let a : ℝ := max (max |x 0| |x 1|) |x 2| + |cubic r K x|/(-qform r K x)+1
    have ha0 : 0≤|cubic r K x|/(-qform r K x) := div_nonneg (abs_nonneg _) (by linarith)
    have ham : ∀ i:Fin 3, |x i|≤max (max |x 0| |x 1|) |x 2| := by
      intro i
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hn0 : ∀ i:Fin 3,0≤a+x i := by
      intro i
      have hh := ham i
      have hh' := neg_abs_le (x i)
      dsimp [a]
      linarith
    have hp := H _ hn0
    rw [cubic_shift r K hr hrow hstat] at hp
    have ham0 : 0≤max (max |x 0| |x 1|) |x 2| := (abs_nonneg _).trans (ham 0)
    have hapos : |cubic r K x|/(-qform r K x)<a := by
      dsimp [a]
      linarith
    have hmul := mul_lt_mul_of_neg_right hapos hn
    have hh : |cubic r K x|/(-qform r K x)*qform r K x = -|cubic r K x| := by
      field_simp [show qform r K x≠0 by linarith]
    rw [hh] at hmul
    linarith [le_abs_self (cubic r K x)]
  · rintro ⟨Hq,Hb⟩ x hx
    let a : ℝ := min (min (x 0) (x 1)) (x 2)
    let u : Fin 3 → ℝ := fun i=>x i-a
    have ha : 0≤a := le_min (le_min (hx 0) (hx 1)) (hx 2)
    have hu : ∀ i,0≤u i := by
      intro i
      dsimp [u,a]
      apply sub_nonneg.mpr
      fin_cases i
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    have hzero : ∃ i,u i=0 := by
      rcases min_choice (min (x 0) (x 1)) (x 2) with h|h
      · rcases min_choice (x 0) (x 1) with h'|h'
        · exact ⟨0,by simp [u,a,h,h']⟩
        · exact ⟨1,by simp [u,a,h,h']⟩
      · exact ⟨2,by simp [u,a,h]⟩
    have he : x = (fun i=>a+u i) := by funext i; dsimp [u]; ring
    rw [he,cubic_shift r K hr hrow hstat]
    exact add_nonneg (Hb u hu hzero) (mul_nonneg ha (Hq u))

theorem app_pos (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j,0<K i j)
    (x : Fin 3 → ℝ) (hx : ∀ i,0≤x i) (hn : ∃ i,0<x i) (i : Fin 3) : 0<app K x i := by
  obtain ⟨j,hj⟩ := hn
  unfold app
  exact Finset.sum_pos' (fun l _=>mul_nonneg (hK i l).le (hx l))
    ⟨j,Finset.mem_univ j,mul_pos (hK i j) hj⟩

theorem raw_iff_resolvent (r x y : Fin 3 → ℝ) (hy : ∀ i,0<y i) :
    0≤raw r x y ↔ (∑ i,r i*x i/y i)≤1 := by
  have hp : 0<y 0*y 1*y 2 := mul_pos (mul_pos (hy 0) (hy 1)) (hy 2)
  have he : raw r x y = (1-∑ i,r i*x i/y i)*(y 0*y 1*y 2) := by
    simp [raw,Fin.sum_univ_three]
    field_simp [(hy 0).ne',(hy 1).ne',(hy 2).ne']
    ring
  rw [he,mul_nonneg_iff_of_pos_right hp,sub_nonneg]

def positiveGate (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → (∃ i,0<x i) → (∑ i,r i*x i/app K x i)≤1

theorem gate_iff_cubic (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ i j,0<K i j) :
    positiveGate r K ↔ (∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → 0≤cubic r K x) := by
  constructor
  · intro H x hx
    by_cases hn : ∃ i,0<x i
    · exact (raw_iff_resolvent r x (app K x) (app_pos K hK x hx hn)).2 (H x hx hn)
    · push Not at hn
      have he : ∀ i,x i=0 := fun i=>le_antisymm (hn i) (hx i)
      simp [cubic,raw,app,he]
  · intro H x hx hn
    exact (raw_iff_resolvent r x (app K x) (app_pos K hK x hx hn)).1 (H x hx)

theorem directed_gate_iff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (hK : ∀ i j,0<K i j) :
    positiveGate r K ↔
    (∀ x : Fin 3 → ℝ,0≤qform r K x) ∧
    (∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → (∃ i,x i=0) → (∃ i,0<x i) →
      (∑ i,r i*x i/app K x i)≤1) := by
  rw [gate_iff_cubic r K hK,cubic_orthant_iff r K hr hrow hstat]
  constructor
  · rintro ⟨Hq,Hb⟩
    exact ⟨Hq,fun x hx hz hn=>(raw_iff_resolvent r x (app K x)
      (app_pos K hK x hx hn)).1 (Hb x hx hz)⟩
  · rintro ⟨Hq,Hb⟩
    refine ⟨Hq,?_⟩
    intro x hx hz
    by_cases hn : ∃ i,0<x i
    · exact (raw_iff_resolvent r x (app K x) (app_pos K hK x hx hn)).2 (Hb x hx hz hn)
    · push Not at hn
      have he : ∀ i,x i=0 := fun i=>le_antisymm (hn i) (hx i)
      simp [cubic,raw,app,he]

theorem geometric_sum_test (X Y R : ℝ) (hX : 0≤X) (hY : 0≤Y) (hR : 0≤R) :
    -2*Real.sqrt (X*Y)≤X+Y-R^2 ↔ R≤Real.sqrt X+Real.sqrt Y := by
  rw [Real.sqrt_mul hX]
  have hx:=Real.sq_sqrt hX
  have hy:=Real.sq_sqrt hY
  have hxn:=Real.sqrt_nonneg X
  have hyn:=Real.sqrt_nonneg Y
  constructor
  · intro h
    by_contra! hh
    have hp:=mul_pos (sub_pos.mpr hh)
      (show 0<R+(Real.sqrt X+Real.sqrt Y) by linarith)
    nlinarith
  · intro h
    have hp:=mul_nonneg (show 0≤Real.sqrt X+Real.sqrt Y-R by linarith)
      (show 0≤Real.sqrt X+Real.sqrt Y+R by positivity)
    nlinarith

def pairPoly (d e b c R u v : ℝ) : ℝ :=
  c*d*u^2+(d*e+b*c-R^2)*u*v+b*e*v^2

theorem pair_poly_iff (d e b c R : ℝ)
    (hd : 0≤d) (he : 0≤e) (hb : 0≤b) (hc : 0≤c) (hR : 0≤R) :
    (∀ u v : ℝ,0≤u → 0≤v → 0≤pairPoly d e b c R u v) ↔
    R≤Real.sqrt (d*e)+Real.sqrt (b*c) := by
  have hquad : (∀ z : ℝ,0≤z → 0≤(c*d)*z^2+(d*e+b*c-R^2)*z+b*e) ↔
      R≤Real.sqrt (d*e)+Real.sqrt (b*c) := by
    rw [NestedStarReferenceOptimum.quadratic_test _ _ _ (mul_nonneg hc hd) (mul_nonneg hb he)]
    have hid : c*d*(b*e)=d*e*(b*c) := by ring
    rw [hid]
    exact geometric_sum_test _ _ _ (mul_nonneg hd he) (mul_nonneg hb hc) hR
  rw [←hquad]
  constructor
  · intro H z hz
    have ht := H z 1 hz (by norm_num)
    simpa [pairPoly] using ht
  · intro H u v hu hv
    by_cases hv0 : v=0
    · subst v
      unfold pairPoly
      simp
      positivity
    · have hvp : 0<v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hh := mul_nonneg (sq_nonneg v) (H (u/v) (div_nonneg hu hv))
      have hid : v^2*((c*d)*(u/v)^2+(d*e+b*c-R^2)*(u/v)+b*e) =
          pairPoly d e b c R u v := by
        unfold pairPoly
        field_simp [hv0]
      rwa [hid] at hh


theorem pair_resolvent_iff (r s a b c d : ℝ)
    (hr : 0≤r) (hs : 0≤s) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hra : r≤a) (hsd : s≤d) :
    (∀ u v : ℝ,0≤u → 0≤v → (0<u ∨ 0<v) →
      r*u/(a*u+b*v)+s*v/(c*u+d*v)≤1) ↔
    Real.sqrt (r*s)≤Real.sqrt ((a-r)*(d-s))+Real.sqrt (b*c) := by
  rw [←pair_poly_iff (a-r) (d-s) b c (Real.sqrt (r*s))
    (sub_nonneg.mpr hra) (sub_nonneg.mpr hsd) hb.le hc.le (Real.sqrt_nonneg _)]
  have hpoly (u v : ℝ) :
      pairPoly (a-r) (d-s) b c (Real.sqrt (r*s)) u v =
      (a*u+b*v)*(c*u+d*v)-r*u*(c*u+d*v)-s*v*(a*u+b*v) := by
    unfold pairPoly
    rw [Real.sq_sqrt (mul_nonneg hr hs)]
    ring
  have hpoint (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (hp : 0<u ∨ 0<v) :
      (r*u/(a*u+b*v)+s*v/(c*u+d*v)≤1) ↔
      0≤pairPoly (a-r) (d-s) b c (Real.sqrt (r*s)) u v := by
    have h1 : 0<a*u+b*v := by rcases hp with h|h <;> positivity
    have h2 : 0<c*u+d*v := by rcases hp with h|h <;> positivity
    have hid : pairPoly (a-r) (d-s) b c (Real.sqrt (r*s)) u v =
        (1-(r*u/(a*u+b*v)+s*v/(c*u+d*v)))*((a*u+b*v)*(c*u+d*v)) := by
      rw [hpoly]
      generalize hU : a*u+b*v = U at h1 ⊢
      generalize hV : c*u+d*v = V at h2 ⊢
      field_simp [h1.ne',h2.ne']
      ring
    rw [hid,mul_nonneg_iff_of_pos_right (mul_pos h1 h2),sub_nonneg]
  constructor
  · intro H u v hu hv
    by_cases hp : 0<u ∨ 0<v
    · exact (hpoint u v hu hv hp).1 (H u v hu hv hp)
    · push Not at hp
      have hu0 : u=0 := le_antisymm hp.1 hu
      have hv0 : v=0 := le_antisymm hp.2 hv
      subst u
      subst v
      simp [pairPoly]
  · intro H u v hu hv hp
    exact (hpoint u v hu hv hp).2 (H u v hu hv)


def pairVec (i j : Fin 3) (u v : ℝ) (l : Fin 3) : ℝ :=
  (if l=i then u else 0)+(if l=j then v else 0)

theorem pair_app (K : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3) (u v : ℝ) :
    app K (pairVec i j u v) l=K l i*u+K l j*v := by
  simp [app,pairVec,mul_add,Finset.sum_add_distrib,mul_ite]

theorem pair_sum (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (i j : Fin 3)
    (u v : ℝ) :
    (∑ l,r l*pairVec i j u v l/app K (pairVec i j u v) l)=
    r i*u/(K i i*u+K i j*v)+r j*v/(K j i*u+K j j*v) := by
  simp only [pairVec,mul_add,add_div,Finset.sum_add_distrib,mul_ite,mul_zero,ite_div,zero_div]
  simp [pair_app]

def boundaryGate (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ,(∀ i,0≤x i) → (∃ i,x i=0) → (∃ i,0<x i) →
    (∑ i,r i*x i/app K x i)≤1

def finitePairs (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i,r i≤K i i) ∧
  (∀ i j, i≠j → Real.sqrt (r i*r j)≤
    Real.sqrt ((K i i-r i)*(K j j-r j))+Real.sqrt (K i j*K j i))

theorem boundary_gate_iff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i,0≤r i) (hK : ∀ i j,0<K i j) :
    boundaryGate r K ↔ finitePairs r K := by
  constructor
  · intro H
    have hi : ∀ i,r i≤K i i := by
      intro i
      let x : Fin 3 → ℝ := fun l=>if l=i then 1 else 0
      have hx : ∀ l,0≤x l := by intro l; dsimp [x]; split <;> norm_num
      have hz : ∃ l,x l=0 := by
        refine ⟨i+1,?_⟩
        fin_cases i <;> norm_num [x]
      have hp : ∃ l,0<x l := ⟨i,by simp [x]⟩
      have hh := H x hx hz hp
      have hsum : (∑ l,r l*x l/app K x l)=r i/K i i := by
        dsimp [x]
        simp [app,mul_ite,ite_div]
      rw [hsum] at hh
      exact (div_le_one (hK i i)).1 hh
    refine ⟨hi,?_⟩
    intro i j hij
    apply (pair_resolvent_iff (r i) (r j) (K i i) (K i j) (K j i) (K j j)
      (hr i) (hr j) (hK i i) (hK i j) (hK j i) (hK j j) (hi i) (hi j)).1
    intro u v hu hv hp
    have hx : ∀ l,0≤pairVec i j u v l := by
      intro l
      unfold pairVec
      exact add_nonneg (by split <;> linarith) (by split <;> linarith)
    have hz : ∃ l,pairVec i j u v l=0 := by
      fin_cases i <;> fin_cases j
      all_goals try (exact (hij rfl).elim)
      all_goals first
        | (refine ⟨0,?_⟩; norm_num [pairVec]; done)
        | (refine ⟨1,?_⟩; norm_num [pairVec]; done)
        | (refine ⟨2,?_⟩; norm_num [pairVec])
    have hn : ∃ l,0<pairVec i j u v l := by
      rcases hp with h|h
      · exact ⟨i,by simp [pairVec,hij,h]⟩
      · exact ⟨j,by simp [pairVec,Ne.symm hij,h]⟩
    rw [←pair_sum]
    exact H _ hx hz hn
  · rintro ⟨hi,H⟩ x hx hz hn
    obtain ⟨l,hl⟩ := hz
    have hpair (i j : Fin 3) (hij : i≠j)
        (he : x=pairVec i j (x i) (x j)) :
        (∑ l,r l*x l/app K x l)≤1 := by
      have hp : 0<x i ∨ 0<x j := by
        by_contra! hp
        obtain ⟨m,hm⟩ := hn
        have hm0 : pairVec i j (x i) (x j) m≤0 := by
          unfold pairVec
          exact add_nonpos (by split <;> linarith) (by split <;> linarith)
        have he' := congrFun he m
        linarith
      have hh := (pair_resolvent_iff (r i) (r j) (K i i) (K i j) (K j i) (K j j)
        (hr i) (hr j) (hK i i) (hK i j) (hK j i) (hK j j) (hi i) (hi j)).2 (H i j hij)
        (x i) (x j) (hx i) (hx j) hp
      rw [←pair_sum] at hh
      conv_lhs => arg 2; ext m; rw [he]
      -- replace the original vector just once, not the pair's coordinates.
      exact hh
    fin_cases l
    · change x 0=0 at hl
      apply hpair 1 2 (by decide)
      funext m; fin_cases m <;> simp [pairVec]
      exact hl
    · change x 1=0 at hl
      apply hpair 2 0 (by decide)
      funext m; fin_cases m <;> simp [pairVec]
      exact hl
    · change x 2=0 at hl
      apply hpair 0 1 (by decide)
      funext m; fin_cases m <;> simp [pairVec]
      exact hl

theorem finite_directed_gate_iff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hr0 : ∀ i,0≤r i) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (hK : ∀ i j,0<K i j) :
    positiveGate r K ↔ (∀ x : Fin 3 → ℝ,0≤qform r K x) ∧ finitePairs r K := by
  rw [directed_gate_iff r K hr hrow hstat hK]
  exact and_congr Iff.rfl (boundary_gate_iff r K hr0 hK)


def hess (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (r i*K i j+r j*K j i)/2-∑ l,r l*K l i*K l j

theorem qform_shift (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (x : Fin 3 → ℝ) (a : ℝ) :
    qform r K (fun j=>a+x j)=qform r K x := by
  unfold qform curv
  simp_rw [app_shift K hrow x a]
  have he (i : Fin 3) :
      r i*((a+x i)*(a+app K x i)-(a+app K x i)^2)=
      r i*(x i*app K x i-(app K x i)^2)-a*(r i*(app K x i-x i)) := by ring
  simp_rw [he,Finset.sum_sub_distrib,←Finset.mul_sum,station_diff _ _ hstat x]
  ring

theorem qform_chart (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (x : Fin 3 → ℝ) :
    qform r K x =
    hess r K 0 0*(x 0-x 2)^2+
      2*hess r K 0 1*(x 0-x 2)*(x 1-x 2)+hess r K 1 1*(x 1-x 2)^2 := by
  have he : qform r K x=qform r K (fun i=> -x 2+x i) :=
    (qform_shift r K hrow hstat x (-x 2)).symm
  rw [he]
  simp [qform,curv,app,hess,Fin.sum_univ_three]
  ring

theorem real_binary_psd_iff (a b c : ℝ) :
    (∀ u v : ℝ,0≤a*u^2+2*b*u*v+c*v^2) ↔
    0≤a ∧ 0≤c ∧ 0≤a*c-b^2 := by
  constructor
  · intro H
    have ha : 0≤a := by simpa using H 1 0
    have hc : 0≤c := by simpa using H 0 1
    refine ⟨ha,hc,?_⟩
    by_cases ha0 : a=0
    · have hh := H (-(c+1)) b
      rw [ha0] at hh ⊢
      have he : (0:ℝ)*(-(c+1))^2+2*b*(-(c+1))*b+c*b^2 = -(c+2)*b^2 := by ring
      rw [he] at hh
      have hs := nonneg_of_mul_nonneg_left (show 0≤(-b^2)*(c+2) by linarith only [hh]) (show 0<c+2 by linarith)
      nlinarith only [hs,sq_nonneg b]
    · have hp : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hh := H (-b) a
      have he : a*(-b)^2+2*b*(-b)*a+c*a^2=a*(a*c-b^2) := by ring
      rw [he] at hh
      exact nonneg_of_mul_nonneg_right hh hp
  · rintro ⟨ha,hc,hd⟩ u v
    by_cases ha0 : a=0
    · have hb : b=0 := by rw [ha0] at hd; nlinarith
      simp [ha0,hb]
      positivity
    · have hp : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
      have he : a*(a*u^2+2*b*u*v+c*v^2)=(a*u+b*v)^2+(a*c-b^2)*v^2 := by ring
      have hh : 0≤a*(a*u^2+2*b*u*v+c*v^2) := by rw [he]; positivity
      exact nonneg_of_mul_nonneg_right hh hp

theorem hessian_iff_minors (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) :
    (∀ x : Fin 3 → ℝ,0≤qform r K x) ↔
    (0≤hess r K 0 0 ∧ 0≤hess r K 1 1 ∧
      0≤hess r K 0 0*hess r K 1 1-(hess r K 0 1)^2) := by
  rw [←real_binary_psd_iff]
  constructor
  · intro H u v
    have hh := H ![u,v,0]
    rw [qform_chart r K hrow hstat] at hh
    simpa using hh
  · intro H x
    rw [qform_chart r K hrow hstat]
    exact H _ _

theorem closed_directed_gate_iff (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hr0 : ∀ i,0≤r i) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (hK : ∀ i j,0<K i j) :
    positiveGate r K ↔
    (0≤hess r K 0 0 ∧ 0≤hess r K 1 1 ∧
      0≤hess r K 0 0*hess r K 1 1-(hess r K 0 1)^2) ∧ finitePairs r K := by
  rw [finite_directed_gate_iff r K hr hr0 hrow hstat hK,hessian_iff_minors r K hrow hstat]

open IncidenceRecoveryCone

def weightedForm (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (x y : Fin 3 → ℝ) : ℝ :=
  (∑ i,r i*app K (fun j=>x j^2) i*(y i)^2)-(∑ i,r i*x i*y i)^2

theorem gate_iff_weighted_form (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i,0<r i) (hK : ∀ i j,0<K i j) :
    positiveGate r K ↔ ∀ x y : Fin 3 → ℝ,0≤weightedForm r K x y := by
  constructor
  · intro H x y
    by_cases hn : ∃ i,0<(x i)^2
    · let p : Fin 3 → ℝ := fun i=>(x i)^2
      let D : Fin 3 → ℝ := app K p
      have hD (i : Fin 3) : 0<D i := app_pos K hK p (fun _=>sq_nonneg _) hn i
      let u : Fin 3 → ℝ := fun i=>Real.sqrt (r i)*x i/Real.sqrt (D i)
      let v : Fin 3 → ℝ := fun i=>Real.sqrt (r i)*Real.sqrt (D i)*y i
      have hu (i : Fin 3) : (u i)^2=r i*(x i)^2/D i := by
        simp [u,div_pow,mul_pow,Real.sq_sqrt (hr i).le,Real.sq_sqrt (hD i).le]
      have hv (i : Fin 3) : (v i)^2=r i*D i*(y i)^2 := by
        simp [v,mul_pow,Real.sq_sqrt (hr i).le,Real.sq_sqrt (hD i).le]
      have huv (i : Fin 3) : u i*v i=r i*x i*y i := by
        dsimp [u,v]
        field_simp [(Real.sqrt_pos.2 (hD i)).ne']
        rw [mul_assoc]
        have hs := Real.sq_sqrt (hr i).le
        nlinarith only [hs,congrArg (fun a : ℝ=>a*x i*y i) hs]
      have h1 : (∑ i,(u i)^2)≤1 := by
        simp_rw [hu]
        exact H p (fun _=>sq_nonneg _) hn
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have h3 := mul_le_mul_of_nonneg_right h1
        (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ)=>sq_nonneg (v i)))
      rw [one_mul] at h3
      have hsum := h2.trans h3
      simp_rw [huv,hv] at hsum
      exact sub_nonneg.mpr hsum
    · push Not at hn
      have he (i : Fin 3) : x i=0 := by nlinarith only [hn i,sq_nonneg (x i)]
      simp [weightedForm,app,he]
  · intro H p hp hn
    let D : Fin 3 → ℝ := app K p
    have hD (i : Fin 3) : 0<D i := app_pos K hK p hp hn i
    let x : Fin 3 → ℝ := fun i => Real.sqrt (p i)
    let y : Fin 3 → ℝ := fun i=>x i/D i
    have hx (i : Fin 3) : (x i)^2=p i := Real.sq_sqrt (hp i)
    have he : app K (fun j=>(x j)^2)=D := by
      funext i
      simp [app,D,hx]
    have h1 (i : Fin 3) : r i*D i*(y i)^2=r i*p i/D i := by
      simp only [y,div_pow,hx]
      field_simp [(hD i).ne']
    have h2 (i : Fin 3) : r i*x i*y i=r i*p i/D i := by
      dsimp [y]
      rw [←mul_div_assoc,mul_assoc,←pow_two,hx]
    have hh := H x y
    unfold weightedForm at hh
    rw [he] at hh
    simp_rw [h1,h2] at hh
    have hn0 : 0≤∑ i,r i*p i/D i :=
      Finset.sum_nonneg (fun i _=>div_nonneg (mul_nonneg (hr i).le (hp i)) (hD i).le)
    change (∑ i,r i*p i/D i)≤1
    by_contra! hbad
    have hmul := mul_pos (show 0<(∑ i,r i*p i/D i) by linarith) (sub_pos.mpr hbad)
    nlinarith only [hh,hmul]

def physicalB (t : ℝ) (h r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  h j/h i*K i j/r j-t

theorem physical_form_identity (t : ℝ) (h r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i,0<h i) (hr : ∀ i,0<r i) (x y : Fin 3 → ℝ) :
    weightedForm r K (fun i=>x i*Real.sqrt (h i)/Real.sqrt (r i))
        (fun i=>y i/(Real.sqrt (h i)*Real.sqrt (r i))) =
      rowQuartic t (physicalB t h r K) x y := by
  let u : Fin 3 → ℝ := fun i=>x i*Real.sqrt (h i)/Real.sqrt (r i)
  let v : Fin 3 → ℝ := fun i=>y i/(Real.sqrt (h i)*Real.sqrt (r i))
  have hu (i : Fin 3) : (u i)^2=(x i)^2*(h i/r i) := by
    simp [u,div_pow,mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (hr i).le]; ring
  have hv (i : Fin 3) : (v i)^2=(y i)^2/(h i*r i) := by
    simp [v,div_pow,mul_pow,Real.sq_sqrt (hh i).le,Real.sq_sqrt (hr i).le]
  have huv (i : Fin 3) : r i*u i*v i=x i*y i := by
    dsimp [u,v]
    field_simp [(Real.sqrt_pos.2 (hh i)).ne',(Real.sqrt_pos.2 (hr i)).ne']
    rw [Real.sq_sqrt (hr i).le]
    ring
  have he (i j : Fin 3) :
      r i*K i j*(u j)^2*(v i)^2=(h j/h i*K i j/r j)*(x j)^2*(y i)^2 := by
    rw [hu,hv]
    field_simp [(hh i).ne',(hr i).ne',(hr j).ne']
  change weightedForm r K u v = _
  unfold weightedForm app rowQuartic physicalB
  simp only [Finset.mul_sum,Finset.sum_mul,←mul_assoc,he,huv]
  simp only [Fin.sum_univ_three]
  ring

theorem physical_probability_iff (t : ℝ) (h r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i,0<h i) (hr : ∀ i,0<r i) (hK : ∀ i j,0<K i j) :
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (physicalB t h r K) p q) ↔
    positiveGate r K := by
  rw [←quartic_all_iff_probability,gate_iff_weighted_form r K hr hK]
  constructor
  · intro H u v
    let x : Fin 3 → ℝ := fun i=>u i*Real.sqrt (r i)/Real.sqrt (h i)
    let y : Fin 3 → ℝ := fun i=>v i*(Real.sqrt (h i)*Real.sqrt (r i))
    have he := physical_form_identity t h r K hh hr x y
    have hx : (fun i=>x i*Real.sqrt (h i)/Real.sqrt (r i))=u := by
      funext i
      dsimp [x]
      field_simp [(Real.sqrt_pos.2 (hh i)).ne',(Real.sqrt_pos.2 (hr i)).ne']
    have hy : (fun i=>y i/(Real.sqrt (h i)*Real.sqrt (r i)))=v := by
      funext i
      dsimp [y]
      field_simp [(Real.sqrt_pos.2 (hh i)).ne',(Real.sqrt_pos.2 (hr i)).ne']
    rw [hx,hy] at he
    rw [he]
    exact H x y
  · intro H x y
    rw [←physical_form_identity t h r K hh hr x y]
    exact H _ _

theorem physical_closed_test (t : ℝ) (h r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i,0<h i) (hrp : ∀ i,0<r i)
    (hr : ∑ i,r i=1) (hrow : ∀ i,∑ j,K i j=1)
    (hstat : ∀ j,∑ i,r i*K i j=r j) (hK : ∀ i j,0<K i j) :
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (physicalB t h r K) p q) ↔
    (0≤hess r K 0 0 ∧ 0≤hess r K 1 1 ∧
      0≤hess r K 0 0*hess r K 1 1-(hess r K 0 1)^2) ∧ finitePairs r K := by
  rw [physical_probability_iff t h r K hh hrp hK,
      closed_directed_gate_iff r K hr (fun i=>(hrp i).le) hrow hstat hK]

end
end D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
