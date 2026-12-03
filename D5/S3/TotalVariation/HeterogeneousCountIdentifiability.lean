/- GID: D5/S3/TotalVariation/HeterogeneousCountIdentifiability
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeterogeneousCountIdentifiability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hidden-count expectations identifiable from the reported count have three regimes. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

noncomputable section
open Finset Polynomial
namespace D5.S3.TotalVariation.HeterogeneousCountIdentifiability

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Point evaluation of the reported count PGF conditional on a labelled reuse mask. -/
def column (δ : I → ℝ) (m : Finset I) (z : ℝ) : ℝ :=
  ∏ i, ((1+z)/2 + if i ∈ m then δ i*(z-1) else 0)

/-- Observed count PGF for a mixture over masks. -/
def observed (δ : I → ℝ) (w : Finset I → ℝ) (z : ℝ) : ℝ :=
  ∑ m, w m * column δ m z

/-- Real expectation of a function of the hidden cardinality. -/
def expectation (f : ℕ → ℝ) (w : Finset I → ℝ) : ℝ :=
  ∑ m, w m * f m.card

/-- Nonnegative mask distributions of unit mass. -/
def IsLaw (w : Finset I → ℝ) : Prop := (∀ m, 0 ≤ w m) ∧ ∑ m,w m=1

/-- Equal raw count laws determine the same hidden-count expectation for every pair of
probability mixtures. A probability-generating polynomial is determined by its real values. -/
def Identifiable (δ : I → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ w v : Finset I → ℝ, IsLaw w → IsLaw v → observed δ w = observed δ v →
    expectation f w=expectation f v

private def point (m : Finset I) (s : Finset I) : ℝ := if m=s then 1 else 0

private theorem obs_point (δ : I → ℝ) (m : Finset I) (z : ℝ) :
    observed δ (point m) z=column δ m z := by simp [observed,point]

private theorem expect_point (f : ℕ → ℝ) (m : Finset I) :
    expectation f (point m)=f m.card := by simp [expectation,point]

private theorem mass_point (m : Finset I) : ∑ s,point m s=1 := by simp [point]

private theorem signed (δ : I → ℝ) (f : ℕ → ℝ) (h : Identifiable δ f)
    (e : Finset I → ℝ) (hz : ∑ m,e m=0) (ho : ∀ z, observed δ e z=0) :
    expectation f e=0 := by
  let p m := max (e m) 0
  let q m := max (-e m) 0
  have diff (m) : p m-q m=e m := by dsimp [p,q]; grind
  let mass := ∑ m,p m
  have hq : ∑ m,q m=mass := by
    simp_rw [←diff] at hz
    rwa [Finset.sum_sub_distrib,sub_eq_zero,eq_comm] at hz
  have hn (m) : 0≤p m := le_max_right _ _
  have hnn (m) : 0≤q m := le_max_right _ _
  by_cases hm : mass=0
  · have pz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => hn i)).mp hm
    have qz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => hnn i)).mp (hq.trans hm)
    unfold expectation
    exact sum_eq_zero fun m _ => by rw [←diff,pz m (mem_univ _),qz m (mem_univ _)]; simp
  · have hp : 0 < mass := lt_of_le_of_ne (sum_nonneg fun i _ => hn i) (Ne.symm hm)
    have law (x : Finset I → ℝ) (nx : ∀ m,0≤x m) (mx : ∑ m,x m=mass) :
        IsLaw (fun m => x m/mass) := by
      exact ⟨fun m => div_nonneg (nx _) hp.le,by rw [←Finset.sum_div,mx,div_self hm]⟩
    have obs (z) : ∑ m,p m*column δ m z=∑ m,q m*column δ m z := by
      have he := ho z
      unfold observed at he
      simp_rw [←diff,sub_mul] at he
      rwa [Finset.sum_sub_distrib,sub_eq_zero] at he
    have obsEq : observed δ (fun m => p m/mass)=observed δ (fun m => q m/mass) := by
      funext z; simp only [observed,div_mul_eq_mul_div,←Finset.sum_div,obs]
    have ev := h _ _ (law p hn rfl) (law q hnn hq) obsEq
    simp only [expectation,div_mul_eq_mul_div,←Finset.sum_div] at ev
    have raw := (div_left_inj' hm).mp ev
    unfold expectation
    simp_rw [←diff,sub_mul]
    rw [sum_sub_distrib,raw,sub_self]

private theorem mask_relation (δ : I → ℝ) (r : Finset I) {i j : I} (ij : i≠j)
    (hi : i∉r) (hj : j∉r) (z : ℝ) :
    δ j * column δ (insert i r) z - δ i * column δ (insert j r) z +
      (δ i-δ j)*column δ r z=0 := by
  let a := (1+z)/2
  let g (m : Finset I) (k : I) := (1+z)/2 + if k∈m then δ k*(z-1) else 0
  let s := (univ.erase i).erase j
  have split (m : Finset I) : column δ m z=g m i*g m j*(∏ k ∈ s,g m k) := by
    unfold column
    change (∏ k,g m k)=_
    rw [←univ.mul_prod_erase _ (mem_univ i),←(univ.erase i).mul_prod_erase _ (mem_erase.mpr ⟨ij.symm,mem_univ j⟩)]
    ring
  have tail (k : I) (hk : k∈s) : k≠i ∧ k≠j :=
    ⟨ne_of_mem_erase (mem_of_mem_erase hk),ne_of_mem_erase hk⟩
  have eqtail (k₀ : I) (hk₀ : k₀=i ∨ k₀=j) :
      (∏ k ∈ s,g (insert k₀ r) k) = ∏ k ∈ s,g r k := by
    apply prod_congr rfl
    intro k h
    obtain ⟨ki,kj⟩ := tail k h
    rcases hk₀ with rfl|rfl <;> simp [g,ki,kj]
  simp only [split,eqtail i (Or.inl rfl),eqtail j (Or.inr rfl)]
  simp [g,hi,hj,ij,Ne.symm ij]
  ring

private theorem adjacent_unequal (δ : I → ℝ) (f : ℕ → ℝ) (ident : Identifiable δ f)
    (r : Finset I) {i j : I} (different : δ i≠δ j) (hi : i∉r) (hj : j∉r) :
    f (r.card+1)=f r.card := by
  have neq : i≠j := fun e => different (congrArg δ e)
  let e s := δ j*point (insert i r) s - δ i*point (insert j r) s +(δ i-δ j)*point r s
  have mass : ∑ s,e s=0 := by
    simp only [e,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,mass_point]; ring
  have obs : ∀ z, observed δ e z=0 := by
    intro z
    simp only [observed,e,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum]
    rw [←sub_mul]
    change δ j*observed δ (point (insert i r)) z-δ i*observed δ (point (insert j r)) z+
      (δ i-δ j)*observed δ (point r) z=0
    simpa only [obs_point] using mask_relation δ r neq hi hj z
  have ev := signed δ f ident e mass obs
  simp only [expectation,e,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum] at ev
  rw [←sub_mul] at ev
  change δ j*expectation f (point (insert i r))-δ i*expectation f (point (insert j r))+
      (δ i-δ j)*expectation f (point r)=0 at ev
  simp only [expect_point,card_insert_of_notMem hi,card_insert_of_notMem hj] at ev
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (δ j-δ i)*(f (r.card+1)-f r.card)=0 by linarith [ev])).resolve_left
  exact sub_ne_zero.mpr (Ne.symm different)

private theorem parity_column (δ : I → ℝ) (m : Finset I) :
    column δ m (-1) = if m=univ then ∏ i,(-2*δ i) else 0 := by
  by_cases hm : m=univ
  · subst m
    simp only [column,mem_univ,ite_true]
    apply prod_congr rfl
    intro i _; ring
  · have missing : ∃ i, i∉m := by
      by_contra! h; exact hm (eq_univ_of_forall h)
    obtain ⟨i,hi⟩:=missing
    rw [ite_eq_right hm]
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hi]

/-- The observed alternating count sum reads exactly the full-mask mass, multiplied by
the signed product of per-gate responses. This holds for all real rates and signed weights. -/
theorem observed_parity (δ : I → ℝ) (w : Finset I → ℝ) :
    observed δ w (-1)=w univ * ∏ i,(-2*δ i) := by
  simp [observed,parity_column,mul_ite]

private theorem parity_suffices (δ : I → ℝ) (f : ℕ → ℝ) (nz : ∀ i,δ i≠0)
    (flat : ∀ k, k<Fintype.card I → f k=f 0) : Identifiable δ f := by
  intro w v hw hv obs
  have weights : w univ=v univ := by
    have z := congrFun obs (-1)
    rw [observed_parity,observed_parity] at z
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (by norm_num) (nz i)) z
  have step (m : Finset I) : f m.card=f 0 + if m=univ then f (Fintype.card I)-f 0 else 0 := by
    by_cases h : m=univ
    · subst m; simp
    · rw [ite_eq_right h,add_zero]
      apply flat
      simpa using card_lt_card (ssubset_univ_iff.mpr h)
  have exp (x : Finset I → ℝ) (hx : IsLaw x) :
      expectation f x=f 0 + x univ*(f (Fintype.card I)-f 0) := by
    unfold expectation
    simp_rw [step,mul_add,mul_ite,mul_zero]
    rw [sum_add_distrib,←sum_mul,hx.2,one_mul]
    simp
  rw [exp w hw,exp v hv,weights]

private theorem adjacent_zero (δ : I → ℝ) (f : ℕ → ℝ) (ident : Identifiable δ f)
    (r : Finset I) {i : I} (zero : δ i=0) (hi : i∉r) : f (r.card+1)=f r.card := by
  have law (s : Finset I) : IsLaw (point s) :=
    ⟨fun t => by simp [point]; split <;> norm_num,mass_point _⟩
  have same : observed δ (point (insert i r))=observed δ (point r) := by
    funext z; simp only [obs_point,column]
    apply prod_congr rfl
    intro k _
    by_cases h:k=i
    · subst k; simp [zero]
    · simp [h]
  simpa only [expect_point,card_insert_of_notMem hi] using ident _ _ (law _) (law _) same

private def hiddenPGF (w : Finset I → ℝ) : ℝ[X] := ∑ m, C (w m)*X^m.card

private theorem pullback (d : ℝ) (y : ℝ) (w : Finset I → ℝ)
    (hy : y ≠ 1+2*d) :
    let z := (2*d+y-1)/(2*d-y+1)
    observed (fun _ => d) w z = ((1+z)/2)^Fintype.card I * (hiddenPGF w).eval y := by
  let z := (2*d+y-1)/(2*d-y+1)
  have den : 2*d-y+1≠0 := by intro e; apply hy; linarith
  have key : (1+z)/2+d*(z-1)=(1+z)/2*y := by dsimp [z]; field_simp [den]; ring
  have col (m : Finset I) : column (fun _ => d) m z=((1+z)/2)^Fintype.card I*y^m.card := by
    have prod (i : I) : (1+z)/2+(if i∈m then d*(z-1) else 0) =
        (1+z)/2*(if i∈m then y else 1) := by by_cases h : i∈m <;> simp [h,key]
    unfold column
    simp_rw [prod,Finset.prod_mul_distrib]
    simp [div_pow]
  change observed _ _ z=_
  simp only [observed,col,hiddenPGF,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  apply sum_congr rfl; intro m _; ring

private theorem homo_law (d : ℝ) (hd : d≠0) (f : ℕ → ℝ) : Identifiable (fun _ : I => d) f := by
  intro w v _ _ obs
  have eqp : hiddenPGF w=hiddenPGF v := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.infinite_univ : (Set.univ : Set ℝ).Infinite).sdiff (Set.finite_singleton (1+2*d))).mono
    intro y hy
    have yn : y≠1+2*d := hy.2
    let z := (2*d+y-1)/(2*d-y+1)
    have zne : (1+z)/2≠0 := by
      have hn : 2*d-y+1≠0 := by intro e; apply yn; linarith
      dsimp [z]; intro e; field_simp [hn] at e; apply hd; linarith
    have e := congrFun obs z
    rw [pullback d y w yn,pullback d y v yn] at e
    exact mul_left_cancel₀ (pow_ne_zero _ zne) e
  have coeff (x : Finset I → ℝ) (k : ℕ) : (hiddenPGF x).coeff k =
      ∑ m,if m.card=k then x m else 0 := by
    simp [hiddenPGF,eq_comm]
  have expect (x : Finset I → ℝ) : expectation f x =
      ∑ k ∈ Finset.range (Fintype.card I+1), (hiddenPGF x).coeff k*f k := by
    simp_rw [coeff,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    simp [ite_mul,Finset.mem_range,Nat.lt_succ_of_le (card_le_univ m)]
  rw [expect,eqp,←expect]

/-- For every finite gate set and arbitrary real response shifts, a hidden-cardinality
statistic is recoverable from raw count laws exactly as in the following three cases. A
zero shift permits constants only, a common nonzero shift permits every statistic, and
unequal nonzero shifts permit exactly the constant plus full-reuse statistics. -/
theorem count_identifiability (δ : I → ℝ) (f : ℕ → ℝ) :
    Identifiable δ f ↔
      if ∃ i, δ i=0 then ∀ k, k≤Fintype.card I → f k=f 0
      else if ∀ i j,δ i=δ j then True else ∀ k, k<Fintype.card I → f k=f 0 := by
  classical
  by_cases zero : ∃ i,δ i=0
  · rw [ite_eq_left zero]
    obtain ⟨i,hi⟩ := zero
    constructor
    · intro id k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have enough : k≤(univ.erase i).card := by simp; omega
        obtain ⟨r,hr,rc⟩:=Finset.exists_subset_card_eq enough
        have missing : i∉r := fun e => notMem_erase _ _ (hr e)
        simpa [rc,ih (by omega : k≤Fintype.card I)] using adjacent_zero δ f id r hi missing
    · intro flat w v hw hv _
      have constant (x : Finset I → ℝ) (hx : IsLaw x) : expectation f x=f 0 := by
        unfold expectation
        simp_rw [flat _ (card_le_univ _)]
        rw [←sum_mul,hx.2,one_mul]
      rw [constant w hw,constant v hv]
  · rw [ite_eq_right zero]
    push Not at zero
    by_cases same : ∀ i j,δ i=δ j
    · rw [ite_eq_left same,iff_true]
      cases isEmpty_or_nonempty I with
      | inl empty =>
        have eq : δ=fun _=>1 := funext fun i=>isEmptyElim i
        rw [eq]; exact homo_law _ one_ne_zero _
      | inr ne =>
        obtain ⟨i⟩:=ne
        have eq : δ=fun _=>δ i := funext fun j=>same j i
        rw [eq]; exact homo_law _ (zero i) _
    · rw [ite_eq_right same]
      push Not at same
      obtain ⟨i,j,diff⟩:=same
      have ij : i≠j := fun e=>diff (congrArg δ e)
      constructor
      · intro id k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          have enough : k≤((univ.erase i).erase j).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ j⟩),card_erase_of_mem (mem_univ i),card_univ]
            omega
          obtain ⟨r,hr,rc⟩:=Finset.exists_subset_card_eq enough
          have mi : i∉r := fun e=>notMem_erase _ _ (mem_of_mem_erase (hr e))
          have mj : j∉r := fun e=>notMem_erase _ _ (hr e)
          simpa [rc,ih (by omega : k<Fintype.card I)] using adjacent_unequal δ f id r diff mi mj
      · exact parity_suffices δ f zero

end D5.S3.TotalVariation.HeterogeneousCountIdentifiability
