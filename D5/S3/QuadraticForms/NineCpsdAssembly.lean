/- GID: D5/S3/QuadraticForms/NineCpsdAssembly
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdAssembly
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The entire finite alternating weighted nine-outcome projection construction on actual Fin q times Fin 2 matrices, with exact weighted scalar sum, PSD partitions, orthogonality and individual projection ranks. -/
import D5.S3.QuadraticForms.NineCpsdWeightedPair
import D5.S3.QuadraticForms.NineCpsdRotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
open Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
namespace D5.S3.QuadraticForms.NineCpsdAssembly
open D5.S3.QuadraticForms.NineCpsdWeightedPair
open D5.S3.QuadraticForms.NineCpsdRotation

variable {V : Type*} [Fintype V] [DecidableEq V]
def atPair (a b : V) (i : Fin 2) : V := if i=0 then a else b
def embed (a b : V) : Matrix V (Fin 2) ℝ :=
  fun v i => if v=atPair a b i then 1 else 0
def lift (a b : V) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix V V ℝ :=
  embed a b * P * (embed a b)ᵀ
def axis (a : V) : Matrix V V ℝ :=
  Matrix.diagonal (fun i => if i=a then 1 else 0)

theorem embedGram (a b : V) (h : a≠b) : (embed a b)ᵀ * embed a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed,atPair,Matrix.mul_apply,h,Ne.symm h]

theorem embedDisjoint (a b c d : V) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    (embed a b)ᵀ * embed c d = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed,atPair,Matrix.mul_apply,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd]

theorem liftMul (a b : V) (h : a≠b) (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    lift a b P * lift a b Q = lift a b (P*Q) := by
  unfold lift
  rw [show embed a b * P * (embed a b)ᵀ * (embed a b * Q * (embed a b)ᵀ) =
      embed a b * (P * ((embed a b)ᵀ * embed a b) * Q) * (embed a b)ᵀ by
        simp only [Matrix.mul_assoc]]
  rw [embedGram a b h, mul_one]

theorem liftDisjoint (a b c d : V) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d)
    (P Q : Matrix (Fin 2) (Fin 2) ℝ) : lift a b P * lift c d Q = 0 := by
  unfold lift
  rw [show embed a b * P * (embed a b)ᵀ * (embed c d * Q * (embed c d)ᵀ) =
      embed a b * (P * ((embed a b)ᵀ * embed c d) * Q) * (embed c d)ᵀ by
        simp only [Matrix.mul_assoc]]
  rw [embedDisjoint a b c d hac had hbc hbd]
  simp

theorem liftSymm (a b : V) (P : Matrix (Fin 2) (Fin 2) ℝ) (hs : Pᵀ=P) :
    (lift a b P)ᵀ=lift a b P := by
  simp [lift,transpose_mul,hs,Matrix.mul_assoc]

theorem liftAdd (a b : V) (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    lift a b (P+Q)=lift a b P+lift a b Q := by
  unfold lift
  rw [Matrix.mul_add,Matrix.add_mul]

theorem liftSmul (a b : V) (r : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    lift a b (r • P)=r • lift a b P := by simp [lift]

theorem liftAxis (a b : V) (h : a≠b) (x y : ℝ) :
    lift a b (Matrix.diagonal ![x,y])=x • axis a+y • axis b := by
  ext i j
  simp [lift,embed,atPair,axis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply]
  by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : j=a <;> by_cases hd : j=b <;>
    by_cases hij : i=j <;> simp_all

theorem liftAxisDisjoint (a b c : V) (hac : a≠c) (hbc : b≠c)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : lift a b P * axis c=0 := by
  ext i j
  simp [lift,axis,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_two,embed,atPair]
  by_cases hj : j=c <;> simp_all [Ne.symm hac,Ne.symm hbc]

theorem axisLiftDisjoint (a b c : V) (hac : a≠c) (hbc : b≠c)
    (P : Matrix (Fin 2) (Fin 2) ℝ) : axis c * lift a b P=0 := by
  ext i j
  simp [lift,axis,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_two,embed,atPair]
  by_cases hi : i=c <;> simp_all [Ne.symm hac,Ne.symm hbc]

theorem axisSymm (a : V) : (axis a)ᵀ=axis a := by simp [axis]
theorem axisIdem (a : V) : axis a * axis a=axis a := by
  rw [axis,diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : i=a <;> simp [h]
theorem axisDisjoint (a b : V) (h : a≠b) : axis a * axis b=0 := by
  simp only [axis,diagonal_mul_diagonal]
  ext i j
  by_cases hi : i=a <;> by_cases hj : i=b <;> by_cases hij : i=j <;> simp_all

theorem sumSymm {ι : Type*} [Fintype ι] (P : ι→Matrix V V ℝ)
    (h : ∀ i, (P i)ᵀ=P i) : (∑ i, P i)ᵀ=∑ i, P i := by
  ext a b
  simp only [transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun (h i) a) b

theorem sumIdem {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι→Matrix V V ℝ)
    (h : ∀ i, P i*P i=P i) (hzero : ∀ i j, i≠j→P i*P j=0) :
    (∑ i, P i)*(∑ i,P i)=∑ i,P i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single i]
  · exact h i
  · intro j _ hj
    exact hzero i j (Ne.symm hj)
  · simp

theorem projectionPSD (P : Matrix V V ℝ) (hs : Pᵀ=P) (hi : P*P=P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  have he : Pᴴ=P := by
    calc Pᴴ=Pᵀ := by ext i j; simp
         _=P := hs
  rw [he,hi] at h
  exact h


def IsProj (P : Matrix V V ℝ) : Prop := Pᵀ=P ∧ P*P=P
theorem projLift (a b : V) (h : a≠b) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : IsProj P) : IsProj (lift a b P) :=
  ⟨liftSymm a b P hp.1, (liftMul a b h P P).trans (congrArg (lift a b) hp.2)⟩
theorem projSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι→Matrix V V ℝ) (h : ∀ i, IsProj (P i))
    (hz : ∀ i j, i≠j→P i*P j=0) : IsProj (∑ i,P i) :=
  ⟨sumSymm P (fun i => (h i).1),sumIdem P (fun i => (h i).2) hz⟩
theorem projAdd (P Q : Matrix V V ℝ) (hp : IsProj P) (hq : IsProj Q)
    (hz : P*Q=0) (hz' : Q*P=0) : IsProj (P+Q) := by
  constructor
  · rw [transpose_add,hp.1,hq.1]
  · rw [add_mul, mul_add,mul_add,hp.2,hq.2,hz,hz']; simp
theorem projCompl (P : Matrix V V ℝ) (h : IsProj P) : IsProj (1-P) := by
  constructor
  · rw [transpose_sub,transpose_one,h.1]
  · rw [sub_mul, mul_sub,mul_sub,one_mul,one_mul,mul_one,h.2]
    abel

variable {q : ℕ}
abbrev Vert (q : ℕ) := Fin q × Fin 2
def left (k : Fin (q-1)) : Fin q := ⟨k, by have := k.isLt; omega⟩
def right (k : Fin (q-1)) : Fin q := ⟨k+1, by have := k.isLt; omega⟩
def first (hq : 0<q) : Fin q := ⟨0,hq⟩
def last (hq : 0<q) : Fin q := ⟨q-1,by omega⟩
def lo (i : Fin q) : Vert q := (i,0)
def hi (i : Fin q) : Vert q := (i,1)
theorem lo_ne_hi (i j : Fin q) : lo i≠hi j := by
  intro h
  have := congrArg Prod.snd h
  norm_num [lo,hi] at this
theorem left_inj : Function.Injective (left (q:=q)) := by
  intro k l e; apply Fin.ext; exact congrArg (fun x : Fin q => x.val) e
theorem right_inj : Function.Injective (right (q:=q)) := by
  intro k l e; apply Fin.ext
  have h := congrArg Fin.val e; simp [right] at h; omega
theorem lo_inj : Function.Injective (lo (q:=q)) := fun _ _ h => congrArg Prod.fst h
theorem hi_inj : Function.Injective (hi (q:=q)) := fun _ _ h => congrArg Prod.fst h
theorem left_ne_last (hq : 0<q) (k : Fin (q-1)) : left k≠last hq := by
  intro e
  have h := congrArg Fin.val e
  simp [left,last] at h
  have := k.isLt
  omega
theorem right_ne_first (hq : 0<q) (k : Fin (q-1)) : right k≠first hq := by
  intro e
  have h := congrArg Fin.val e
  simp [right,first] at h

-- The literal schedule: normal pairs indexed 0,...,q-1, special pairs 0,...,q-2.
def budget (p : ℕ) (i : Fin q) : ℝ :=
  if i.val+1=q then 1 else specialBudget p q (i.val+1)
def high (p : ℕ) (k : Fin (q-1)) : Prop :=
  budget p (left k)+2*drift p q>1
noncomputable instance (p : ℕ) (k : Fin (q-1)) : Decidable (high p k) := Classical.propDecidable _
def weight (p : ℕ) (k : Fin (q-1)) : ℝ := if high p k then 5/4 else 1

theorem budgetLast (p : ℕ) (hq : 0<q) : budget p (last hq)=1 := by
  unfold budget; simp [last,show q-1+1=q by omega]
theorem budgetLeft (p : ℕ) (k : Fin (q-1)) :
    budget p (left k)=specialBudget p q (k.val+1) := by
  have h := k.isLt
  unfold budget
  simp [left, show k.val+1≠q by omega]
theorem budgetBounds (p : ℕ) (hq : 0<q) (i : Fin q) : 3/4≤budget p i ∧ budget p i≤1 := by
  unfold budget
  split
  · norm_num
  · have h := specialBudgetBounds p q (i.val+1) hq
    exact ⟨h.1,h.2.le⟩

theorem budgetFirst (p : ℕ) (hq : 1<q) (hpq : p<q) :
    budget p (first (q:=q) (by omega))=3/4+2*drift p q := by
  unfold budget specialBudget drift
  simp [first, show (1:ℕ)≠q by omega, Nat.mod_eq_of_lt hpq]
  have h : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
  field_simp
  ring

theorem budgetTransition (p : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p)
    (k : Fin (q-1)) :
    budget p (right k)=budget p (left k)+2*drift p q+1-weight p k := by
  let j : ℕ := k.val+1
  have hj : 0<j := by dsimp [j]; omega
  have hjq : j<q := by dsimp [j]; have := k.isLt; omega
  rw [budgetLeft]
  change budget p (right k)=specialBudget p q j+2*drift p q+1-weight p k
  have hh : (high p k) ↔ specialBudget p q j+2*drift p q>1 := by
    unfold high
    rw [budgetLeft]
  have hterm := terminalBudget p q j hp hpq hc hj hjq
  by_cases hlast : j+1=q
  · have he := hterm.mpr hlast
    have hn : ¬high p k := by rw [hh,he]; norm_num
    have hb : budget p (right k)=1 := by unfold budget; have h : k.val+1+1=q := hlast; simp [right,h]
    rw [hb,weight,ite_eq_right hn,he]
    norm_num
  · have hb : budget p (right k)=specialBudget p q (j+1) := by
      unfold budget
      simp [right,j] at hlast ⊢
      simp [hlast]
    have hre : specialBudget p q j+2*drift p q≠1 := fun h => hlast (hterm.mp h)
    by_cases hhigh : high p k
    · have hgt := hh.mp hhigh
      have hq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
      have hg : q<(j*p)%q+p := by
        unfold specialBudget drift at hgt
        field_simp at hgt
        have hcast : (q:ℝ)<(↑((j*p)%q):ℝ)+(p:ℝ) := by linarith
        exact_mod_cast hcast
      rw [hb,highBudgetUpdate p q j hpq hg,weight,ite_eq_left hhigh]
      ring
    · have hlt : specialBudget p q j+2*drift p q<1 := lt_of_le_of_ne (le_of_not_gt (fun h => hhigh (hh.mpr h))) hre
      have hq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
      have hl : (j*p)%q+p<q := by
        unfold specialBudget drift at hlt
        field_simp at hlt
        have hcast : (↑((j*p)%q):ℝ)+(p:ℝ)<(q:ℝ) := by linarith
        exact_mod_cast hcast
      rw [hb,lowBudgetUpdate p q j hpq hl,weight,ite_eq_right hhigh]
      ring


theorem axisSumOffDiag {ι : Type*} [Fintype ι] (f : ι→V) (c : ι→ℝ)
    (v u : V) (hne : v≠u) : (∑ i,c i • axis (f i)) v u=0 := by
  simp [Matrix.sum_apply,axis,hne]

theorem axisSumOn {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→V)
    (hf : Function.Injective f) (c : ι→ℝ) (i0 : ι) :
    (∑ i,c i • axis (f i)) (f i0) (f i0)=c i0 := by
  simp only [Matrix.sum_apply,Matrix.smul_apply,axis,diagonal_apply_eq, smul_eq_mul]
  rw [Finset.sum_eq_single i0]
  · simp
  · intro j _ hj
    have he : f i0≠f j := fun h => hj (hf h).symm
    simp [he]
  · simp

theorem axisSumOff {ι : Type*} [Fintype ι] (f : ι→V) (c : ι→ℝ)
    (v : V) (h : ∀ i, v≠f i) :
    (∑ i,c i • axis (f i)) v v=0 := by
  simp [Matrix.sum_apply,axis,h]

def diagTotal (p q : ℕ) (hq : 1<q) : Matrix (Vert q) (Vert q) ℝ :=
    (∑ i : Fin q, (budget p i-drift p q) • axis (lo i))+
    (∑ i : Fin q, (2-budget p i+drift p q) • axis (hi i))+
    (∑ k : Fin (q-1), budget p (left k) • axis (hi (left k)))+
    (∑ k : Fin (q-1), (1+weight p k-budget p (left k)) • axis (lo (right k)))+
    (5/4:ℝ) • axis (lo (first (by omega : 0<q)))+
    axis (hi (last (by omega : 0<q)))

theorem diagAssembly (p q : ℕ) (hq : 1<q) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    (∑ i : Fin q, (budget p i-drift p q) • axis (lo i))+
    (∑ i : Fin q, (2-budget p i+drift p q) • axis (hi i))+
    (∑ k : Fin (q-1), budget p (left k) • axis (hi (left k)))+
    (∑ k : Fin (q-1), (1+weight p k-budget p (left k)) • axis (lo (right k)))+
    (5/4:ℝ) • axis (lo (first (by omega : 0<q)))+
    axis (hi (last (by omega : 0<q))) = (2+drift p q) • (1:Matrix (Vert q) (Vert q) ℝ) := by
  change diagTotal p q hq = _
  ext v u
  by_cases hne : v=u
  · subst u
    rcases v with ⟨i,j⟩
    fin_cases j
    · change diagTotal p q hq (lo i) (lo i)=_
      unfold diagTotal
      simp only [Matrix.add_apply]
      rw [axisSumOn lo lo_inj]
      rw [axisSumOff hi _ _ (fun j => lo_ne_hi i j)]
      rw [axisSumOff (fun k => hi (left k)) _ _ (fun k => lo_ne_hi i (left k))]
      by_cases h0 : i=first (by omega : 0<q)
      · subst i
        rw [axisSumOff (fun k => lo (right k)) _ _]
        · simp [axis,lo_ne_hi]
          rw [budgetFirst p hq hpq]
          ring
        · intro k e
          exact right_ne_first (by omega) k (lo_inj e).symm
      · have hi0 : (0:ℕ)<(i:ℕ) := by
          apply Nat.pos_of_ne_zero
          intro hz
          apply h0
          apply Fin.ext
          simpa [first] using hz
        let k : Fin (q-1) := ⟨i.val-1,by have := i.isLt; omega⟩
        have hk : right k=i := by
          apply Fin.ext
          change i.val-1+1=i.val
          omega
        have hfi : Function.Injective (fun k : Fin (q-1) => lo (right k)) := lo_inj.comp right_inj
        rw [show lo i=lo (right k) by rw [hk],axisSumOn _ hfi]
        rw [hk]
        have h0lo : lo i≠lo (first (by omega : 0<q)) := fun h=>h0 (lo_inj h)
        simp [axis,lo_ne_hi,h0lo]
        have ht := budgetTransition p hp hpq hc k
        rw [hk] at ht
        linarith
    · change diagTotal p q hq (hi i) (hi i)=_
      unfold diagTotal
      simp only [Matrix.add_apply]
      rw [axisSumOff lo _ _ (fun j => (lo_ne_hi j i).symm)]
      rw [axisSumOn hi hi_inj]
      rw [axisSumOff (fun k => lo (right k)) _ _ (fun k => (lo_ne_hi (right k) i).symm)]
      by_cases hl : i=last (by omega : 0<q)
      · subst i
        rw [axisSumOff (fun k => hi (left k)) _ _]
        · simp [axis,Ne.symm (lo_ne_hi (first (by omega : 0<q)) (last (by omega : 0<q)))]
          rw [budgetLast]; ring
        · intro k e
          exact left_ne_last (by omega) k (hi_inj e).symm
      · let k : Fin (q-1) := ⟨i.val,by
          have hnot : i.val≠q-1 := by
            intro h; apply hl; apply Fin.ext; simpa [last] using h
          have := i.isLt
          omega⟩
        have hk : left k=i := by apply Fin.ext; rfl
        have hfi : Function.Injective (fun k : Fin (q-1) => hi (left k)) := hi_inj.comp left_inj
        rw [show hi i=hi (left k) by rw [hk],axisSumOn _ hfi]
        rw [hk]
        have hlastHi : hi i≠hi (last (by omega : 0<q)) := fun h=>hl (hi_inj h)
        simp [axis,Ne.symm (lo_ne_hi (first (by omega : 0<q)) i),hlastHi]
        ring
  · unfold diagTotal
    simp only [Matrix.add_apply]
    rw [axisSumOffDiag _ _ _ _ hne, axisSumOffDiag _ _ _ _ hne,
        axisSumOffDiag _ _ _ _ hne,axisSumOffDiag _ _ _ _ hne]
    simp [axis,hne]


theorem zeroProj : IsProj (0:Matrix V V ℝ) := by constructor <;> simp

theorem projSelectedSum {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι→Matrix V V ℝ)
    (h : ∀ i, IsProj (P i)) (hz : ∀ i j, i≠j→P i*P j=0)
    (s : ι→Prop) [DecidablePred s] : IsProj (∑ i, if s i then P i else 0) := by
  apply projSum
  · intro i
    by_cases hi : s i <;> simp [hi,h,zeroProj]
  · intro i j hij
    by_cases hi : s i <;> by_cases hj : s j <;> simp [hi,hj,hz i j hij]

theorem selectedOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι→Matrix V V ℝ)
    (hz : ∀ i j, i≠j→P i*P j=0) (s : ι→Prop) [DecidablePred s] :
    (∑ i, if s i then P i else 0)*(∑ i, if s i then 0 else P i)=0 := by
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : s i <;> by_cases hj : s j <;> simp [hi,hj]
  have hij : i≠j := by intro he; exact hj (he ▸ hi)
  exact hz i j hij

theorem sumMulAxisZero {ι : Type*} [Fintype ι] (P : ι→Matrix V V ℝ) (a : V)
    (h : ∀ i,P i*axis a=0) : (∑ i,P i)*axis a=0 := by
  rw [Finset.sum_mul]; simp [h]
theorem axisMulSumZero {ι : Type*} [Fintype ι] (P : ι→Matrix V V ℝ) (a : V)
    (h : ∀ i,axis a*P i=0) : axis a*(∑ i,P i)=0 := by
  rw [Matrix.mul_sum]; simp [h]
theorem projSumWithAxis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι→Matrix V V ℝ) (h : ∀ i, IsProj (P i))
    (hz : ∀ i j, i≠j→P i*P j=0) (a : V)
    (ha : ∀ i,P i*axis a=0) (ha' : ∀ i,axis a*P i=0) :
    IsProj ((∑ i,P i)+axis a) :=
  projAdd _ _ (projSum P h hz) ⟨axisSymm a,axisIdem a⟩
    (sumMulAxisZero P a ha) (axisMulSumZero P a ha')


theorem projTraceZero (P : Matrix V V ℝ) (h : IsProj P) (hz : P.trace=0) : P=0 := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin'=P.toLin'
    rw [← Matrix.toLin'_mul,h.2]
  have hlin : LinearMap.trace ℝ (V→ℝ) P.toLin'=0 := by rw [Matrix.trace_toLin'_eq,hz]
  have hz' := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi hlin
  apply Matrix.toLinAlgEquiv'.injective
  change P.toLin' = Matrix.toLinAlgEquiv' 0
  simpa using hz'

theorem diagNotProj (x : ℝ) (hx : 0<x) (hx' : x<1) :
    ¬ IsProj (Matrix.diagonal ![x,2-x]) := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h.2
  rw [Matrix.diagonal_mul_diagonal] at he
  simp at he
  nlinarith [mul_pos hx (sub_pos.mpr hx')]

theorem normalTraces (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hp : IsProj P) (hq : IsProj Q)
    (x : ℝ) (hx : 0<x) (hx' : x<1) (h : P+Q=Matrix.diagonal ![x,2-x]) :
    P.trace=1 ∧ Q.trace=1 := by
  obtain ⟨a,ha⟩ := integerTraceOfIdempotent P hp.2
  obtain ⟨b,hb⟩ := integerTraceOfIdempotent Q hq.2
  have ht := congrArg Matrix.trace h
  simp [Matrix.trace_add,Matrix.trace_diagonal,Fin.sum_univ_two,ha,hb] at ht
  have hab : a+b=2 := by exact_mod_cast ht
  have ha0 : a≠0 := by
    intro e
    have hz : P.trace=0 := by simp [ha,e]
    have hP := projTraceZero P hp hz
    have hQ : Q=Matrix.diagonal ![x,2-x] := by simpa [hP] using h
    exact diagNotProj x hx hx' (hQ ▸ hq)
  have hb0 : b≠0 := by
    intro e
    have hz : Q.trace=0 := by simp [hb,e]
    have hQ := projTraceZero Q hq hz
    have hP : P=Matrix.diagonal ![x,2-x] := by simpa [hQ] using h
    exact diagNotProj x hx hx' (hP ▸ hp)
  have ha1 : a=1 := by omega
  have hb1 : b=1 := by omega
  simp [ha,hb,ha1,hb1]

theorem highTraces (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hp : IsProj P) (hq : IsProj Q)
    (x : ℝ) (h : P+(5/4:ℝ) • Q=Matrix.diagonal ![x,9/4-x]) :
    P.trace=1 ∧ Q.trace=1 := by
  obtain ⟨a,ha⟩ := integerTraceOfIdempotent P hp.2
  obtain ⟨b,hb⟩ := integerTraceOfIdempotent Q hq.2
  have ht := congrArg Matrix.trace h
  simp [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_diagonal,Fin.sum_univ_two,ha,hb] at ht
  have habr : 4*(a:ℝ)+5*(b:ℝ)=9 := by linarith
  have hab : 4*a+5*b=9 := by exact_mod_cast habr
  have ha1 : a=1 := by omega
  have hb1 : b=1 := by omega
  simp [ha,hb,ha1,hb1]

theorem liftTrace (a b : V) (h : a≠b) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (lift a b P).trace=P.trace := by
  unfold lift
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,embedGram a b h,one_mul]

theorem axisTrace (a : V) : (axis a).trace=1 := by
  simp [axis,Matrix.trace_diagonal]

theorem fullAssembly (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ A B C D0 D1 D2 : Matrix (Vert q) (Vert q) ℝ,
      IsProj A ∧ IsProj B ∧ IsProj C ∧ IsProj D0 ∧ IsProj D1 ∧ IsProj D2 ∧
      D0+D1+D2=1 ∧ D1*D2=0 ∧
      A+B+C+D1+(5/4:ℝ) • D2=(2+drift p q) • 1 ∧
      A.trace=q ∧ B.trace=q ∧ C.trace=q ∧ D0.trace=q ∧ D1.trace=(q-p:ℕ) ∧ D2.trace=p := by
  have hq : 1<q := by omega
  have hq0 : 0<q := by omega
  have hδ := driftBounds p q hp hpq
  have hN : ∀ i : Fin q, ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsProj P ∧ IsProj Q ∧ P.trace=1 ∧ Q.trace=1 ∧ P+Q=Matrix.diagonal ![budget p i-drift p q,2-budget p i+drift p q] := by
    intro i
    have hb := budgetBounds p hq0 i
    obtain ⟨P,Q,hs,ht,_,_,hP,hQ,h⟩ := normalPair (budget p i-drift p q) (by linarith) (by linarith)
    have he := normalTraces P Q ⟨hs,hP⟩ ⟨ht,hQ⟩ _ (by linarith) (by linarith) h
    refine ⟨P,Q,⟨hs,hP⟩,⟨ht,hQ⟩,he.1,he.2,?_⟩
    rw [show 2-(budget p i-drift p q)=2-budget p i+drift p q by ring] at h
    exact h
  have hS : ∀ k : Fin (q-1), ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsProj P ∧ IsProj Q ∧ P.trace=1 ∧ Q.trace=1 ∧ P+weight p k • Q=
        Matrix.diagonal ![budget p (left k),1+weight p k-budget p (left k)] := by
    intro k
    have hb := budgetBounds p hq0 (left k)
    by_cases hh : high p k
    · obtain ⟨P,Q,hs,ht,_,_,hP,hQ,h⟩ := highPair (budget p (left k)) (by linarith) hb.2
      have he := highTraces P Q ⟨hs,hP⟩ ⟨ht,hQ⟩ _ h
      refine ⟨P,Q,⟨hs,hP⟩,⟨ht,hQ⟩,he.1,he.2,?_⟩
      rw [weight,ite_eq_left hh]
      rw [show (1:ℝ)+5/4=9/4 by norm_num]
      exact h
    · obtain ⟨P,Q,hs,ht,_,_,hP,hQ,h⟩ := normalPair (budget p (left k)) (by linarith) (by linarith)
      have hlt := (specialBudgetBounds p q (k.val+1) hq0).2
      rw [← budgetLeft p k] at hlt
      have he := normalTraces P Q ⟨hs,hP⟩ ⟨ht,hQ⟩ _ (by linarith) hlt h
      refine ⟨P,Q,⟨hs,hP⟩,⟨ht,hQ⟩,he.1,he.2,?_⟩
      rw [weight,ite_eq_right hh,one_smul]
      rw [show (1:ℝ)+1=2 by norm_num]
      exact h
  choose NP NQ hNP hNQ hNPtr hNQtr hNeq using hN
  choose SP SQ hSP hSQ hSPtr hSQtr hSeq using hS
  let NA := fun i : Fin q => lift (lo i) (hi i) (NP i)
  let NB := fun i : Fin q => lift (lo i) (hi i) (NQ i)
  let SC := fun k : Fin (q-1) => lift (hi (left k)) (lo (right k)) (SP k)
  let SD := fun k : Fin (q-1) => lift (hi (left k)) (lo (right k)) (SQ k)
  let a0 := lo (first hq0)
  let c0 := hi (last hq0)
  have normalDisj (P Q : Fin q→Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin q) (hne : i≠j) :
      lift (lo i) (hi i) (P i)*lift (lo j) (hi j) (Q j)=0 :=
    liftDisjoint _ _ _ _ (fun h=>hne (lo_inj h)) (lo_ne_hi i j)
      (fun h=>lo_ne_hi j i h.symm) (fun h=>hne (hi_inj h)) _ _
  have specialDisj (P Q : Fin (q-1)→Matrix (Fin 2) (Fin 2) ℝ)
      (i j : Fin (q-1)) (hne : i≠j) :
      lift (hi (left i)) (lo (right i)) (P i)*lift (hi (left j)) (lo (right j)) (Q j)=0 :=
    liftDisjoint _ _ _ _ (fun h=>hne (left_inj (hi_inj h)))
      (fun h=>lo_ne_hi (right j) (left i) h.symm) (lo_ne_hi (right i) (left j))
      (fun h=>hne (right_inj (lo_inj h))) _ _
  have projNA : ∀ i, IsProj (NA i) := fun i=>projLift _ _ (lo_ne_hi i i) _ (hNP i)
  have projNB : ∀ i, IsProj (NB i) := fun i=>projLift _ _ (lo_ne_hi i i) _ (hNQ i)
  have projSC : ∀ k, IsProj (SC k) := fun k=>projLift _ _ (lo_ne_hi (right k) (left k)).symm _ (hSP k)
  have projSD : ∀ k, IsProj (SD k) := fun k=>projLift _ _ (lo_ne_hi (right k) (left k)).symm _ (hSQ k)
  have hzNA : ∀ i j,i≠j→NA i*NA j=0 := normalDisj NP NP
  have hzNB : ∀ i j,i≠j→NB i*NB j=0 := normalDisj NQ NQ
  have hzSC : ∀ i j,i≠j→SC i*SC j=0 := specialDisj SP SP
  have hzSD : ∀ i j,i≠j→SD i*SD j=0 := specialDisj SQ SQ
  have specialA0 (k : Fin (q-1)) :
      hi (left k)≠a0 ∧ lo (right k)≠a0 := by
    dsimp [a0]
    exact ⟨(lo_ne_hi _ _).symm, fun h=>right_ne_first hq0 k (lo_inj h)⟩
  have specialC0 (k : Fin (q-1)) :
      hi (left k)≠c0 ∧ lo (right k)≠c0 := by
    dsimp [c0]
    exact ⟨fun h=>left_ne_last hq0 k (hi_inj h),lo_ne_hi _ _⟩
  let A := ∑ i,NA i
  let B := ∑ i,NB i
  let C := (∑ k,SC k)+axis c0
  let low := fun k : Fin (q-1)=>if high p k then 0 else SD k
  let tall := fun k : Fin (q-1)=>if high p k then SD k else 0
  let D1 := ∑ k,low k
  let D2 := (∑ k,tall k)+axis a0
  have hA : IsProj A := projSum NA projNA hzNA
  have hB : IsProj B := projSum NB projNB hzNB
  have hC : IsProj C := by
    apply projSumWithAxis SC projSC hzSC c0
    · intro k; exact liftAxisDisjoint _ _ _ (specialC0 k).1 (specialC0 k).2 _
    · intro k; exact axisLiftDisjoint _ _ _ (specialC0 k).1 (specialC0 k).2 _
  have hD1 : IsProj D1 := by
    apply projSum
    · intro k; by_cases hh : high p k <;> simp [low,hh,zeroProj,projSD]
    · intro i j hij; by_cases hi' : high p i <;> by_cases hj' : high p j <;> simp [low,hi',hj',hzSD i j hij]
  have hD2 : IsProj D2 := by
    apply projSumWithAxis tall
    · intro k; by_cases hh : high p k <;> simp [tall,hh,zeroProj,projSD]
    · intro i j hij; by_cases hi' : high p i <;> by_cases hj' : high p j <;> simp [tall,hi',hj',hzSD i j hij]
    · intro k
      by_cases hh : high p k
      · simpa [tall,hh] using (liftAxisDisjoint _ _ _ (specialA0 k).1 (specialA0 k).2 (SQ k))
      · simp [tall,hh]
    · intro k
      by_cases hh : high p k
      · simpa [tall,hh] using (axisLiftDisjoint _ _ _ (specialA0 k).1 (specialA0 k).2 (SQ k))
      · simp [tall,hh]
  have horth : D2*D1=0 := by
    dsimp [D1,D2]
    rw [add_mul]
    have h := selectedOrthogonal SD hzSD (high p)
    change (∑ k,tall k)*(∑ k,low k)=0 at h
    rw [h,zero_add]
    apply axisMulSumZero low a0
    intro k
    by_cases hh : high p k
    · simp [low,hh]
    · simpa [low,hh] using (axisLiftDisjoint _ _ _ (specialA0 k).1 (specialA0 k).2 (SQ k))
  have horth' : D1*D2=0 := by
    have ht := congrArg Matrix.transpose horth
    simpa [transpose_mul,hD1.1,hD2.1] using ht
  let D0 : Matrix (Vert q) (Vert q) ℝ := 1-(D1+D2)
  have hD0 : IsProj D0 := projCompl (D1+D2) (projAdd D1 D2 hD1 hD2 horth' horth)

  have hnormal (i : Fin q) :
      NA i+NB i=(budget p i-drift p q) • axis (lo i)+(2-budget p i+drift p q) • axis (hi i) := by
    dsimp [NA,NB]
    rw [← liftAdd,hNeq,liftAxis _ _ (lo_ne_hi i i)]
  have hspecial (k : Fin (q-1)) :
      SC k+weight p k • SD k=budget p (left k) • axis (hi (left k))+
        (1+weight p k-budget p (left k)) • axis (lo (right k)) := by
    dsimp [SC,SD]
    rw [← liftSmul,← liftAdd,hSeq,liftAxis _ _ (lo_ne_hi (right k) (left k)).symm]
  have hsplit (k : Fin (q-1)) : low k+(5/4:ℝ) • tall k=weight p k • SD k := by
    by_cases hh : high p k <;> simp [low,tall,weight,hh]
  have hsplitSum : (∑ k,low k)+(5/4:ℝ) • (∑ k,tall k)=∑ k,weight p k • SD k := by
    rw [Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; exact hsplit k
  have hsGlobal : A+B+C+D1+(5/4:ℝ) • D2=(2+drift p q) • 1 := by
    calc
      A+B+C+D1+(5/4:ℝ) • D2 =
        (∑ i,NA i)+(∑ i,NB i)+(∑ k,SC k)+((∑ k,low k)+(5/4:ℝ) • (∑ k,tall k))+
        (5/4:ℝ) • axis a0+axis c0 := by
          dsimp [A,B,C,D1,D2]
          rw [smul_add]
          abel
      _ = (∑ i,(NA i+NB i))+(∑ k,(SC k+weight p k • SD k))+(5/4:ℝ) • axis a0+axis c0 := by
        rw [hsplitSum,Finset.sum_add_distrib,Finset.sum_add_distrib]
        abel
      _ = _ := by
        simp only [hnormal,hspecial,Finset.sum_add_distrib]
        simpa only [add_assoc,a0,c0] using diagAssembly p q hq hp hpq hc

  have hAtr : A.trace=q := by
    dsimp [A]
    rw [Matrix.trace_sum]
    have ht (i : Fin q) : (NA i).trace=1 := by
      dsimp [NA]; rw [liftTrace _ _ (lo_ne_hi i i),hNPtr]
    simp [ht]
  have hBtr : B.trace=q := by
    dsimp [B]
    rw [Matrix.trace_sum]
    have ht (i : Fin q) : (NB i).trace=1 := by
      dsimp [NB]; rw [liftTrace _ _ (lo_ne_hi i i),hNQtr]
    simp [ht]
  have hsdtr (k : Fin (q-1)) : (SD k).trace=1 := by
    dsimp [SD]; rw [liftTrace _ _ (lo_ne_hi (right k) (left k)).symm,hSQtr]
  have hCtr : C.trace=q := by
    dsimp [C]
    rw [Matrix.trace_add,Matrix.trace_sum,axisTrace]
    have ht (k : Fin (q-1)) : (SC k).trace=1 := by
      dsimp [SC]; rw [liftTrace _ _ (lo_ne_hi (right k) (left k)).symm,hSPtr]
    simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.smul_one_eq_cast]
    have hq' : q-1+1=q := by omega
    exact_mod_cast hq'
  have hDsum : D1+D2=(∑ k,SD k)+axis a0 := by
    dsimp [D1,D2]
    rw [← add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hh : high p k <;> simp [low,tall,hh]
  have hDsumTr : D1.trace+D2.trace=q := by
    rw [← Matrix.trace_add,hDsum,Matrix.trace_add,Matrix.trace_sum,axisTrace]
    simp only [hsdtr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.smul_one_eq_cast]
    have hq' : q-1+1=q := by omega
    exact_mod_cast hq'
  have htr := congrArg Matrix.trace hsGlobal
  simp only [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,hAtr,hBtr,hCtr,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at htr
  have hpdr : drift p q*(q:ℝ)=(p:ℝ)/8 := by
    unfold drift
    have hq' : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
    field_simp
  have hD2tr : D2.trace=p := by
    nlinarith [hDsumTr,htr,hpdr]
  have hD1tr : D1.trace=(q-p:ℕ) := by
    rw [Nat.cast_sub hpq.le]
    linarith
  have hD0tr : D0.trace=q := by
    dsimp [D0]
    rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_one,hDsumTr]
    simp [Fintype.card_prod]
    ring
  exact ⟨A,B,C,D0,D1,D2,hA,hB,hC,hD0,hD1,hD2,by dsimp [D0]; abel,horth',hsGlobal,
    hAtr,hBtr,hCtr,hD0tr,hD1tr,hD2tr⟩



/-- Literal question labels of the nine outcomes: three binary and one ternary. -/
def whichQuestion : Fin 9→Fin 4 := ![0,0,1,1,2,2,3,3,3]

theorem vertCard (q : ℕ) : Fintype.card (Vert q)=2*q := by
  simp [Vert,Nat.mul_comm]

theorem fullNineOutcomes (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ F : Fin 9 → Matrix (Vert q) (Vert q) ℝ,
      (∀ i, IsProj (F i) ∧ (F i).PosSemidef) ∧
      F 0+F 1=1 ∧ F 2+F 3=1 ∧ F 4+F 5=1 ∧ F 6+F 7+F 8=1 ∧
      (∀ i j, i≠j→whichQuestion i=whichQuestion j→F i*F j=0) ∧
      F 0+F 2+F 4+F 7+(5/4:ℝ) • F 8=(2+drift p q) • 1 ∧
      (∀ i, (F i).trace=↑((![q,q,q,q,q,q,q,q-p,p]:Fin 9→ℕ) i)) := by
  obtain ⟨A,B,C,D0,D1,D2,hA,hB,hC,hD0,hD1,hD2,hpart,horth,hsum,
    hAtr,hBtr,hCtr,hD0tr,hD1tr,hD2tr⟩ := fullAssembly p q hp hpq hc
  let F : Fin 9→Matrix (Vert q) (Vert q) ℝ :=
    ![A,1-A,B,1-B,C,1-C,D0,D1,D2]
  have hF (i : Fin 9) : IsProj (F i) := by
    fin_cases i <;> simp [F,hA,hB,hC,hD0,hD1,hD2,projCompl]
  have horthRev : D2*D1=0 := by
    have ht := congrArg Matrix.transpose horth
    simpa [transpose_mul,hD1.1,hD2.1] using ht
  have hd0 : D0=1-(D1+D2) := by
    calc D0=(D0+D1+D2)-(D1+D2) := by abel
         _=_ := by rw [hpart]
  have hD01 : D0*D1=0 := by rw [hd0,sub_mul,add_mul,one_mul,hD1.2,horthRev,add_zero,sub_self]
  have hD02 : D0*D2=0 := by rw [hd0,sub_mul,add_mul,one_mul,hD2.2,horth,zero_add,sub_self]
  have hD10 : D1*D0=0 := by rw [hd0,mul_sub,mul_add,mul_one,hD1.2,horth,add_zero,sub_self]
  have hD20 : D2*D0=0 := by rw [hd0,mul_sub,mul_add,mul_one,hD2.2,horthRev,zero_add,sub_self]
  have orthCompl (P : Matrix (Vert q) (Vert q) ℝ) (h : IsProj P) :
      P*(1-P)=0 ∧ (1-P)*P=0 := by
    constructor
    · rw [mul_sub,mul_one,h.2,sub_self]
    · rw [sub_mul,one_mul,h.2,sub_self]
  have hoA := orthCompl A hA
  have hoB := orthCompl B hB
  have hoC := orthCompl C hC
  refine ⟨F,fun i=>⟨hF i,projectionPSD (F i) (hF i).1 (hF i).2⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simp [F]
  · simp [F]
  · simp [F]
  · simpa [F] using hpart
  · intro i j hij hq
    fin_cases i <;> fin_cases j <;> simp [whichQuestion] at hq <;> simp at hij <;>
      simp [F,hoA.1,hoA.2,hoB.1,hoB.2,hoC.1,hoC.2,horth,horthRev,hD01,hD02,hD10,hD20]
  · simpa [F] using hsum
  · intro i
    have htrace1 : (1:Matrix (Vert q) (Vert q) ℝ).trace=2*(q:ℝ) := by
      rw [Matrix.trace_one,vertCard]
      push_cast
      ring
    fin_cases i <;> simp [F,Matrix.trace_sub,htrace1,hAtr,hBtr,hCtr,hD0tr,hD1tr,hD2tr] <;> ring


theorem projectionTraceRank (P : Matrix V V ℝ) (h : IsProj P) :
    P.trace=(P.rank:ℝ) := by
  classical
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin'=P.toLin'
    rw [← Matrix.toLin'_mul,h.2]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').2 hi
  rw [Matrix.rank_eq_finrank_range_toLin P (Pi.basisFun ℝ V) (Pi.basisFun ℝ V),
    Matrix.toLin_eq_toLin',← Matrix.trace_toLin'_eq]
  exact hp.trace

theorem fullNineOutcomeRanks (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ F : Fin 9 → Matrix (Vert q) (Vert q) ℝ,
      (∀ i, IsProj (F i) ∧ (F i).PosSemidef) ∧
      F 0+F 1=1 ∧ F 2+F 3=1 ∧ F 4+F 5=1 ∧ F 6+F 7+F 8=1 ∧
      (∀ i j, i≠j→whichQuestion i=whichQuestion j→F i*F j=0) ∧
      F 0+F 2+F 4+F 7+(5/4:ℝ) • F 8=(2+drift p q) • 1 ∧
      (∀ i, (F i).rank=(![q,q,q,q,q,q,q,q-p,p]:Fin 9→ℕ) i) := by
  obtain ⟨F,hP,h0,h1,h2,h3,ho,hw,ht⟩ := fullNineOutcomes p q hp hpq hc
  refine ⟨F,hP,h0,h1,h2,h3,ho,hw,?_⟩
  intro i
  have h := ht i
  rw [projectionTraceRank (F i) (hP i).1] at h
  exact_mod_cast h

end D5.S3.QuadraticForms.NineCpsdAssembly
