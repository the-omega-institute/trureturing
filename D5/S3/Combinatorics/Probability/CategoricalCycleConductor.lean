/- GID: D5/S3/Combinatorics/Probability/CategoricalCycleConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalCycleConductor
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact bounded coprime coin rectangles and sharp conductor for literal two-cycle integer marginal targets. -/
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

namespace D5.S3.Combinatorics.Probability.CategoricalCycleConductor

/-- A least nonnegative residue of a Bezout representation of n. -/
private theorem unbounded_coin {a b n : ℤ} (ha : 0<a) (hb : 0<b) (hg : Int.gcd a b=1)
    (hn : (a-1)*(b-1)≤n) :
    ∃ x y : ℤ, 0≤x ∧ x<b ∧ 0≤y ∧ a*x+b*y=n := by
  let z := n*Int.gcdA a b
  let x := z%b
  let y := n*Int.gcdB a b+a*(z/b)
  have hbe := Int.gcd_eq_gcd_ab a b
  rw [hg] at hbe
  have hbe' : a*Int.gcdA a b+b*Int.gcdB a b=1 := by simpa using hbe.symm
  have hx0 : 0≤x := Int.emod_nonneg _ (by omega)
  have hx1 : x<b := Int.emod_lt_of_pos _ hb
  have hx : x+b*(z/b)=z := Int.emod_add_mul_ediv _ _
  have he : a*x+b*y=n := by
    calc
      a*x+b*y = a*(x+b*(z/b))+b*(n*Int.gcdB a b) := by unfold y; ring
      _ = n*(a*Int.gcdA a b+b*Int.gcdB a b) := by rw [hx]; unfold z; ring
      _ = n := by rw [hbe',mul_one]
  have hy : 0≤y := by
    by_contra! h
    have h1 : x≤b-1 := by omega
    have h2 : y≤-1 := by omega
    have h3 := Int.mul_le_mul_of_nonneg_left h1 ha.le
    have h4 := Int.mul_le_mul_of_nonneg_left h2 hb.le
    nlinarith
  exact ⟨x,y,hx0,hx1,hy,he⟩

/-- A bounded coin rectangle contains its entire middle interval, after
discarding the Frobenius-size margins of each end. -/
theorem bounded_coin_middle {a b P Q n : ℤ} (ha : 0<a) (hb : 0<b)
    (hg : Int.gcd a b=1) (hP : b-1≤P) (hQ : a-1≤Q)
    (hn : (a-1)*(b-1)≤n) (hn' : (a-1)*(b-1)≤a*P+b*Q-n) :
    ∃ x y : ℤ, 0≤x ∧ x≤P ∧ 0≤y ∧ y≤Q ∧ a*x+b*y=n := by
  obtain ⟨x0,y0,hx0,hx0b,hy0,h0⟩ := unbounded_coin ha hb hg hn
  obtain ⟨u,v,hu,hub,hv,h1⟩ := unbounded_coin ha hb hg hn'
  let x1 := P-u
  let y1 := Q-v
  have hx1 : 0≤x1 := by dsimp [x1]; omega
  have hx1P : x1≤P := by dsimp [x1]; omega
  have hy1Q : y1≤Q := by dsimp [y1]; omega
  have h1' : a*x1+b*y1=n := by dsimp [x1,y1]; nlinarith
  have hdiv : b ∣ x1-x0 := by
    have hbez := Int.gcd_eq_gcd_ab a b
    rw [hg] at hbez
    have hbez' : a*Int.gcdA a b+b*Int.gcdB a b=1 := by simpa using hbez.symm
    refine ⟨(y0-y1)*Int.gcdA a b+(x1-x0)*Int.gcdB a b,?_⟩
    calc
      x1-x0 = (x1-x0)*(a*Int.gcdA a b+b*Int.gcdB a b) := by rw [hbez',mul_one]
      _ = (a*x1-a*x0)*Int.gcdA a b+b*((x1-x0)*Int.gcdB a b) := by ring
      _ = b*((y0-y1)*Int.gcdA a b+(x1-x0)*Int.gcdB a b) := by
        rw [show a*x1-a*x0=b*(y0-y1) by nlinarith]
        ring
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 0≤k := by
    by_contra! h
    have H := Int.mul_le_mul_of_nonneg_left (show k≤-1 by omega) hb.le
    nlinarith
  have hy1 : y1=y0-a*k := by nlinarith
  by_cases hsmall : y0≤Q
  · exact ⟨x0,y0,hx0,by omega,hy0,hsmall,h0⟩
  · let j := (y0-Q+a-1)/a
    have hnum : 0≤y0-Q+a-1 := by omega
    have hj0 : 0≤j := Int.ediv_nonneg hnum ha.le
    have hjk : j≤k := by
      have H : y0-Q≤a*k := by omega
      have Hj : j<k+1 := Int.ediv_lt_of_lt_mul ha (by nlinarith :
        y0-Q+a-1 < (k+1)*a)
      omega
    have hj : (y0-Q+a-1)%a+a*j=y0-Q+a-1 := Int.emod_add_mul_ediv _ _
    have hr0 := Int.emod_nonneg (y0-Q+a-1) ha.ne'
    have hr1 := Int.emod_lt_of_pos (y0-Q+a-1) ha
    let x := x0+b*j
    let y := y0-a*j
    have hx : 0≤x := by dsimp [x]; positivity
    have hxP : x≤P := by
      dsimp [x]
      have H := Int.mul_le_mul_of_nonneg_left hjk hb.le
      nlinarith
    have hy : 0≤y := by dsimp [y]; omega
    have hyQ : y≤Q := by dsimp [y]; omega
    have he : a*x+b*y=n := by dsimp [x,y]; nlinarith
    exact ⟨x,y,hx,hxP,hy,hyQ,he⟩

private theorem frobenius_last_gap {a b x y : ℤ} (ha : 0<a) (hb : 0<b)
    (hg : Int.gcd a b=1) (hx : 0≤x) (hy : 0≤y) :
    a*x+b*y ≠ (a-1)*(b-1)-1 := by
  intro h
  have hc : a.natAbs.Coprime b.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one,← Int.gcd_eq_natAbs_gcd_natAbs]
    exact hg
  have hxx : 0<x+1 := by omega
  have hyy : 0<y+1 := by omega
  have hxn : (x+1).natAbs ≠ 0 := by omega
  have hyn : (y+1).natAbs ≠ 0 := by omega
  apply hc.mul_add_mul_ne_mul hxn hyn
  have H : ((x+1).natAbs:ℤ)*(a.natAbs:ℤ)+((y+1).natAbs:ℤ)*(b.natAbs:ℤ)=
      (a.natAbs:ℤ)*(b.natAbs:ℤ) := by
    rw [Int.natAbs_of_nonneg hxx.le,Int.natAbs_of_nonneg hyy.le,
      Int.natAbs_of_nonneg ha.le,Int.natAbs_of_nonneg hb.le]
    nlinarith
  exact_mod_cast H


open scoped BigOperators
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

abbrev LocalCell (l : ℕ) := Cell 0 l
def sizes (a b : ℕ) : Bool → ℕ := fun i => if i then b else a
abbrev Cells (a b : ℕ) := Σ i : Bool, LocalCell (sizes a b i)
abbrev Vertices (a b : ℕ) := Σ i : Bool, Fin 1 × Local (sizes a b i)

def ownerFirst (a b : ℕ) (p : Cells a b) : Vertices a b := ⟨p.1,first p.2⟩
def ownerSecond (a b : ℕ) (p : Cells a b) : Vertices a b := ⟨p.1,second p.2⟩
def ownerBinary (a b : ℕ) (p : Cells a b) : Bool := p.2.2.2

def target (a b : ℕ) (P Q n : ℤ) (x : Cells a b→ℤ) : Prop :=
  (∀ v, marginal (ownerFirst a b) x v=if v.1 then Q else P) ∧
  (∀ v, marginal (ownerSecond a b) x v=if v.1 then Q else P) ∧
  marginal (ownerBinary a b) x true=n

def localTable (l : ℕ) (m t : ℤ) (p : LocalCell l) : ℤ :=
  if p.2.2 then t else m-t

def table (a b : ℕ) (P Q x y : ℤ) (p : Cells a b) : ℤ :=
  localTable _ (if p.1 then Q else P) (if p.1 then y else x) p.2

private theorem sigma_marginal (a b : ℕ)
    (f : ∀ i : Bool, LocalCell (sizes a b i) → Fin 1 × Local (sizes a b i))
    (x : Cells a b → ℤ) (i : Bool) (v : Fin 1 × Local (sizes a b i)) :
    marginal (fun p : Cells a b => (⟨p.1,f p.1 p.2⟩ : Vertices a b)) x ⟨i,v⟩ =
    marginal (f i) (fun p => x ⟨i,p⟩) v := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro p _
    have H : (⟨j,f j p⟩ : Vertices a b) ≠ ⟨i,v⟩ := fun h => hj (congrArg Sigma.fst h)
    simp [H]
  · simp

private theorem nxt_surj (l : ℕ) : Function.Surjective (@nxt l) := by
  intro k
  by_cases h : k.val=0
  · refine ⟨Fin.last l,?_⟩
    apply Fin.ext
    simp [nxt,h]
  · refine ⟨⟨k.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp [nxt, show k.val-1+1=k.val by omega,Nat.mod_eq_of_lt k.isLt]

private theorem table_uniform (l : ℕ) (m t : ℤ) :
    (∀ v : Fin 1 × Local l, marginal first (localTable l m t) v=m) ∧
    (∀ v : Fin 1 × Local l, marginal second (localTable l m t) v=m) := by
  constructor
  · rintro ⟨i,k⟩; rw [first_marginal]; simp [localTable]
  · rintro ⟨i,k⟩
    obtain ⟨k',rfl⟩ := nxt_surj l k
    rw [second_marginal]; simp [localTable]

private theorem local_uniform_repr (l : ℕ) (m : ℤ) (x : LocalCell l→ℤ)
    (h : (∀ v : Fin 1 × Local l, marginal first x v=m) ∧
      (∀ v : Fin 1 × Local l, marginal second x v=m)) :
    x=localTable l m (x (0,0,true)) := by
  let d := fun p : LocalCell l => x p-localTable l m 0 p
  have hr : RowZero d := by
    intro i k
    have H := h.1 (i,k)
    rw [first_marginal] at H
    simp [d,localTable]
    omega
  have hc : ColZero d := by
    intro i k
    have H := h.2 (i,nxt k)
    rw [second_marginal] at H
    simp [d,localTable]
    omega
  have ht (i : Fin 1) (k : Local l) : x (i,k,true)=x (0,0,true) := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simpa [d,localTable] using cyclic_constant d hr hc (0 : Fin 1) k
  funext p
  rcases p with ⟨i,k,v⟩
  have H := h.1 (i,k)
  rw [first_marginal] at H
  have hh := ht i k
  cases v <;> simp [localTable] <;> omega

private theorem target_repr (a b : ℕ) (P Q n : ℤ) (x : Cells a b→ℤ)
    (h : target a b P Q n x) :
    x=table a b P Q (x ⟨false,(0,0,true)⟩) (x ⟨true,(0,0,true)⟩) := by
  have ht (i : Bool) : (fun p : LocalCell (sizes a b i) => x ⟨i,p⟩) =
      localTable (sizes a b i) (if i then Q else P) (x ⟨i,(0,0,true)⟩) := by
    apply local_uniform_repr
    constructor
    · intro v
      rw [← sigma_marginal a b (fun _ => first)]
      exact h.1 ⟨i,v⟩
    · intro v
      rw [← sigma_marginal a b (fun _ => second)]
      exact h.2.1 ⟨i,v⟩
  funext p
  rcases p with ⟨i,p⟩
  have H := congrFun (ht i) p
  cases i <;> simpa [table] using H

private theorem actual_binary_table (a b : ℕ) (P Q x y : ℤ) :
    marginal (ownerBinary a b) (table a b P Q x y) true=(a+1:ℤ)*x+(b+1:ℤ)*y := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_bool]
  change (∑ p : Fin 1 × Fin (b+1) × Bool,
      if p.2.2=true then (if p.2.2 then y else Q-y) else 0) +
    (∑ p : Fin 1 × Fin (a+1) × Bool,
      if p.2.2=true then (if p.2.2 then x else P-x) else 0) = _
  simp [Fintype.sum_prod_type,add_comm]

private theorem target_table (a b : ℕ) (P Q n x y : ℤ)
    (hn : (a+1:ℤ)*x+(b+1:ℤ)*y=n) :
    target a b P Q n (table a b P Q x y) := by
  refine ⟨?_,?_,(actual_binary_table a b P Q x y).trans hn⟩
  · rintro ⟨i,v⟩
    change marginal (fun p : Cells a b => (⟨p.1,first p.2⟩ : Vertices a b)) _ ⟨i,v⟩=_
    rw [sigma_marginal a b (fun _ => first)]
    simpa only [table] using (table_uniform (sizes a b i) (if i then Q else P) (if i then y else x)).1 v
  · rintro ⟨i,v⟩
    change marginal (fun p : Cells a b => (⟨p.1,second p.2⟩ : Vertices a b)) _ ⟨i,v⟩=_
    rw [sigma_marginal a b (fun _ => second)]
    simpa only [table] using (table_uniform (sizes a b i) (if i then Q else P) (if i then y else x)).2 v

/-- The shared binary default margin follows from the two actual vertex
margin families and the named marginal. -/
theorem actual_default_margin (a b : ℕ) (P Q n : ℤ)
    (x : Cells a b→ℤ) (h : target a b P Q n x) :
    marginal (ownerBinary a b) x false = (a+1:ℤ)*P+(b+1:ℤ)*Q-n := by
  classical
  have htot : (∑ v,marginal (ownerFirst a b) x v) = ∑ p,x p := by
    unfold marginal
    rw [Finset.sum_comm]
    simp
  simp_rw [h.1] at htot
  rw [Fintype.sum_sigma,Fintype.sum_bool] at htot
  have H : ((∑ _v : Fin 1 × Local (sizes a b true),Q)+
      ∑ _v : Fin 1 × Local (sizes a b false),P) =
      (a+1:ℤ)*P+(b+1:ℤ)*Q := by
    change ((∑ _v : Fin 1 × Fin (b+1),Q)+
      ∑ _v : Fin 1 × Fin (a+1),P) = _
    simp [Fintype.sum_prod_type,add_comm]
  change ((∑ _v : Fin 1 × Local (sizes a b true),Q)+
      ∑ _v : Fin 1 × Local (sizes a b false),P) = _ at htot
  rw [H] at htot
  have hb : marginal (ownerBinary a b) x false+marginal (ownerBinary a b) x true=∑ p,x p := by
    unfold marginal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases ownerBinary a b p <;> simp
  rw [h.2.2,← htot] at hb
  omega

/-- The actual two-cycle integer marginal fibre is exactly a bounded coin rectangle. -/
theorem actual_coin_iff (a b : ℕ) (P Q n : ℤ) :
    (∃ x, target a b P Q n x ∧ ∀ p,0≤x p) ↔
    ∃ x y : ℤ,0≤x ∧ x≤P ∧ 0≤y ∧ y≤Q ∧ (a+1:ℤ)*x+(b+1:ℤ)*y=n := by
  constructor
  · rintro ⟨x,h,hx⟩
    have HE := target_repr a b P Q n x h
    have H0 := hx ⟨false,(0,0,false)⟩
    have H1 := hx ⟨true,(0,0,false)⟩
    rw [HE] at H0 H1
    simp [table,localTable] at H0 H1
    have H := h.2.2
    rw [HE,actual_binary_table] at H
    exact ⟨_,_,hx ⟨false,(0,0,true)⟩,by omega,hx ⟨true,(0,0,true)⟩,by omega,H⟩
  · rintro ⟨x,y,hx0,hxP,hy0,hyQ,H⟩
    refine ⟨table a b P Q x y,target_table a b P Q n x y H,?_⟩
    rintro ⟨i,j,k,s⟩
    cases i <;> cases s <;> simp [table,localTable,hx0,hxP,hy0,hyQ]

theorem actual_conductor_upper (a b : ℕ) (ha : 1≤a) (hb : 1≤b)
    (hg : Int.gcd (a+1:ℤ) (b+1:ℤ)=1)
    (U V c m : ℤ) (hU : 1≤U) (hV : 1≤V) (hc : 1≤c)
    (hc' : c < (a+1:ℤ)*U+(b+1:ℤ)*V) (hm : (a:ℤ)*b≤m) :
    ∃ x, target a b (m*U) (m*V) (m*c) x ∧ ∀ p,0≤x p := by
  apply (actual_coin_iff _ _ _ _ _).mpr
  have ha' : (1:ℤ)≤a := by omega
  have hb' : (1:ℤ)≤b := by omega
  have hm0 : 0≤m := by nlinarith
  have hab1 := Int.mul_le_mul_of_nonneg_right ha' (show (0:ℤ)≤b by omega)
  have hab2 := Int.mul_le_mul_of_nonneg_left hb' (show (0:ℤ)≤a by omega)
  have hU1 := Int.mul_le_mul_of_nonneg_left hU hm0
  have hV1 := Int.mul_le_mul_of_nonneg_left hV hm0
  have hc1 := Int.mul_le_mul_of_nonneg_left hc hm0
  have h1 : (b:ℤ)≤m*U := by nlinarith
  have h2 : (a:ℤ)≤m*V := by nlinarith
  have h3 : (a:ℤ)*b≤m*c := by nlinarith
  have hc'' : 1≤(a+1:ℤ)*U+(b+1:ℤ)*V-c := by omega
  have H := Int.mul_le_mul_of_nonneg_left hc'' hm0
  have h4 : (a:ℤ)*b≤(a+1:ℤ)*(m*U)+(b+1:ℤ)*(m*V)-m*c := by nlinarith
  exact bounded_coin_middle (show 0<(a+1:ℤ) by omega) (show 0<(b+1:ℤ) by omega) hg
    (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

/-- The unit-capacity actual target at scale a*b-1 is a genuine last gap,
for the coprime half-lengths a+1,b+1. -/
theorem actual_conductor_last_gap (a b : ℕ)
    (hg : Int.gcd (a+1:ℤ) (b+1:ℤ)=1) :
    ¬ ∃ x, target a b ((a:ℤ)*b-1) ((a:ℤ)*b-1) ((a:ℤ)*b-1) x ∧ ∀ p,0≤x p := by
  intro h
  obtain ⟨x,y,hx,_,hy,_,he⟩ := (actual_coin_iff _ _ _ _ _).mp h
  have H := frobenius_last_gap (show 0<(a+1:ℤ) by omega) (show 0<(b+1:ℤ) by omega)
    hg hx hy
  apply H
  simpa using he

end D5.S3.Combinatorics.Probability.CategoricalCycleConductor
