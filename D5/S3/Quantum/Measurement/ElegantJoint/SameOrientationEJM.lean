/- GID: D5/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ElegantJoint/SameOrientationEJM
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic, mathlib/module/Mathlib.Analysis.Complex.Basic]
   utility: none
   digest: Actual affine period-four Pauli support, exact crossing cancellation, physical small-order masks and reduced purities, and uniform phase perturbation bound. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/- Library-first: protected Measurement/ElegantJoint/OddTunableEJM provides
   the preceding punctured-subspace mechanism (a separate cosine-law theorem);
   protected Entanglement/ElegantJointMeasurementNoiseBounds is the triangle
   network noise family. The present independent same-orientation theorem
   consumes actual affine sign-flip words and normalized complex phase-frame
   expectations. Its physical circuit conjugation and the baseline pair
   frequency comparison remain in the companion written theorem/replay. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators
namespace D5.S3.Quantum.Measurement.ElegantJoint.SameOrientationEJM

abbrev Color := Fin 3 → ZMod 2

/-- Literal cyclic columns 001, 010, 100, 111 of the affine sign-flip code. -/
def columns (i : Fin 4) : Color :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,1]] i

/-- The four prefixVector sums of the actual periodic columns. -/
def prefixVector (i : Fin 4) : Color :=
  ![![0,0,0],![1,0,0],![1,1,0],![1,1,1]] i

def color (j : ℕ) : Color := columns ⟨j%4,by omega⟩
def prefixColor (j : ℕ) : Color := prefixVector ⟨j%4,by omega⟩

private theorem prefix_step_fin (j : Fin 4) :
    prefixVector j + columns j = prefixVector (j+1) := by
  fin_cases j <;> decide

theorem prefix_step (j : ℕ) : prefixColor j + color j = prefixColor (j+1) := by
  have h : (⟨j%4,by omega⟩ : Fin 4)+1 = ⟨(j+1)%4,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_add]
  simpa [prefixColor,color,h] using prefix_step_fin ⟨j%4,by omega⟩

/-- Exact prefixVector sum, not a finite-order extrapolation. -/
theorem actual_prefix_sum (j : ℕ) : ∑ k ∈ Finset.range j, color k = prefixColor j := by
  induction j with
  | zero => simp [prefixColor,prefixVector]; decide
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,prefix_step]

private theorem add_self_zero (x : Color) : x+x=0 := by
  funext i
  change x i+x i=0
  have h : (2:ZMod 2)=0 := by decide
  rw [← two_mul,h,zero_mul]

/-- Actual periodic tail character, reduced using binary prefixVector cancellation. -/
theorem actual_tail_sum (m j : ℕ) (hjm : j+1≤m) :
    ∑ k ∈ Finset.Ico (j+1) m, color k =
      prefixColor m + prefixColor (j+1) := by
  have h := Finset.sum_range_add_sum_Ico (f:=color) hjm
  rw [actual_prefix_sum,actual_prefix_sum] at h
  rw [← h,add_comm (prefixColor (j+1)),add_assoc,add_self_zero,add_zero]

private theorem adjacent_fin (j : Fin 4) : columns j + columns (j+1) ≠ 0 := by
  fin_cases j <;> decide

private theorem internal_fin (m j : Fin 4) :
    columns (j-1) + prefixVector m + prefixVector (j+1) ≠ 0 := by
  fin_cases m <;> fin_cases j <;> decide

/-- Actual adjacent X frequency cannot vanish in the period-four code. -/
theorem adjacent_X_color (j : ℕ) (hj : 1≤j) : color (j-1)+color j ≠ 0 := by
  have h : (⟨(j-1)%4,by omega⟩ : Fin 4)+1 = ⟨j%4,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_add]; omega
  simpa [color,h] using adjacent_fin ⟨(j-1)%4,by omega⟩

/-- Actual internal Y character frequency: a periodic tail plus one low
coordinate. The finite four-by-four phase table proves it is nonzero
uniformly for every admissible n and j. -/
theorem internal_Y_color (m j : ℕ) (hj : 1≤j) (hjm : j+1≤m) :
    color (j-1) + (∑ k ∈ Finset.Ico (j+1) m, color k) ≠ 0 := by
  rw [actual_tail_sum m j hjm,← add_assoc]
  have h1 : (⟨j%4,by omega⟩ : Fin 4)-1 = ⟨(j-1)%4,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_sub]; omega
  have h2 : (⟨j%4,by omega⟩ : Fin 4)+1 = ⟨(j+1)%4,by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_add]
  simpa [color,prefixColor,h1,h2] using internal_fin ⟨m%4,by omega⟩ ⟨j%4,by omega⟩

/-- The actual linear direction code in the n=m+1 binary word space. -/
def periodCode (m : ℕ) (a : Color) : Fin (m+1) → ZMod 2 := fun i =>
  if i.val < m then ∑ k, a k * color i.val k else 0

/-- Last-Y shift, the affine offset of the actual sign-flip support. -/
def offset (m : ℕ) : Fin (m+1) → ZMod 2 := fun i =>
  if i.val=m-1 ∨ i.val=m then 1 else 0

/-- Actual affine sign-flip support; all eight labels have final bit one. -/
def affineSupport (m : ℕ) : Finset (Fin (m+1) → ZMod 2) :=
  Finset.univ.image fun a : Color => offset m + periodCode m a

theorem periodCode_injective (m : ℕ) (hm : 8≤m) : Function.Injective (periodCode m) := by
  intro a b hab
  funext k
  fin_cases k
  · have h := congrFun hab ⟨0,by omega⟩
    simpa [periodCode,color,columns,show 0<m by omega,Fin.sum_univ_three] using h
  · have h := congrFun hab ⟨1,by omega⟩
    simpa [periodCode,color,columns,show 1<m by omega,Fin.sum_univ_three] using h
  · have h := congrFun hab ⟨2,by omega⟩
    simpa [periodCode,color,columns,show 2<m by omega,Fin.sum_univ_three] using h

theorem affineSupport_card (m : ℕ) (hm : 8≤m) : (affineSupport m).card=8 := by
  unfold affineSupport
  rw [Finset.card_image_of_injective _ (fun a b h => periodCode_injective m hm (add_left_cancel h)),
    Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  norm_num

/-- All actual affine support words have final bit one. -/
theorem affineSupport_last (m : ℕ) (x : Fin (m+1) → ZMod 2)
    (hx : x∈affineSupport m) : x ⟨m,by omega⟩=1 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  simp [offset,periodCode]


/-- Actual binary dot product for the three support-generator coefficients. -/
def dot (a c : Color) : ZMod 2 := ∑ k, a k*c k

theorem dot_add_right (a b c : Color) : dot a (b+c)=dot a b+dot a c := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_add_left (a b c : Color) : dot (a+b) c=dot a c+dot b c := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem dot_sum (a : Color) (s : Finset ℕ) (f : ℕ→Color) :
    dot a (∑ x ∈ s, f x)=∑ x ∈ s,dot a (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert x s hx ih => simp [Finset.sum_insert,hx,dot_add_right,ih]

/-- Signed exact integer character. -/
def bitSign (b : ZMod 2) : ℤ := if b=0 then 1 else -1

private theorem sign_flip (b : ZMod 2) : bitSign (b+1)= -bitSign b := by
  fin_cases b <;> decide

/-- Every nonzero coefficient-space character cancels, also after an affine shift. -/
theorem affine_character_zero (c : Color) (hc : c≠0) (p : ZMod 2) :
    ∑ a : Color, bitSign (p+dot a c)=0 := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, c k≠0 := by
    by_contra! h
    exact hc (funext h)
  have hk1 : c k=1 := by
    generalize h : c k = x at hk ⊢
    fin_cases x <;> first | contradiction | rfl
  let b : Color := fun i => if i=k then 1 else 0
  have hb : dot b c=1 := by
    simp [dot,b,ite_mul,hk1]
  have h := Fintype.sum_equiv (Equiv.addRight b)
    (fun a : Color => bitSign (p+dot (a+b) c))
    (fun a : Color => bitSign (p+dot a c)) (fun a => rfl)
  simp only [dot_add_left,hb,← add_assoc,sign_flip,Finset.sum_neg_distrib] at h
  omega

/-- Read a literal physical bit of the affine support word. -/
def atBit (m : ℕ) (x : Fin (m+1)→ZMod 2) (j : ℕ) : ZMod 2 :=
  if h : j<m+1 then x ⟨j,h⟩ else 0

/-- Actual internal X mask character on the literal affine support. -/
theorem actual_X_character_sum (m j : ℕ) (hm : 8≤m) (hj : 1≤j) (hjm : j+1≤m) :
    ∑ x ∈ affineSupport m, bitSign (atBit m x (j-1)+atBit m x j)=0 := by
  classical
  unfold affineSupport
  rw [Finset.sum_image (fun a _ b _ h => periodCode_injective m hm (add_left_cancel h))]
  have h1 : j-1<m := by omega
  have h2 : j<m := by omega
  let p := offset m ⟨j-1,by omega⟩+offset m ⟨j,by omega⟩
  have hc := affine_character_zero (color (j-1)+color j) (adjacent_X_color j hj) p
  convert hc using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [atBit,show j-1<m+1 by omega,show j<m+1 by omega,dite_true,Pi.add_apply,
    periodCode,h1,h2,ite_true,dot,p,mul_add,Finset.sum_add_distrib]
  abel

/-- Actual low tail parity with the final-bit term, for an interior physical Y. -/
def yParity (m j : ℕ) (x : Fin (m+1)→ZMod 2) : ZMod 2 :=
  atBit m x (j-1)+(∑ k ∈ Finset.Ico (j+1) m,atBit m x k)+atBit m x m

/-- Actual interior Y mask character vanishes on the affine support by the
period-four tail identity, for all orders at least nine. -/
theorem actual_Y_character_sum (m j : ℕ) (hm : 8≤m) (hj : 1≤j) (hjm : j+1≤m) :
    ∑ x ∈ affineSupport m, bitSign (yParity m j x)=0 := by
  classical
  unfold affineSupport
  rw [Finset.sum_image (fun a _ b _ h => periodCode_injective m hm (add_left_cancel h))]
  let p := yParity m j (offset m)
  have hc := affine_character_zero
    (color (j-1)+(∑ k ∈ Finset.Ico (j+1) m,color k)) (internal_Y_color m j hj hjm) p
  convert hc using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have ht : (∑ k ∈ Finset.Ico (j+1) m, atBit m (periodCode m a) k) =
      dot a (∑ k ∈ Finset.Ico (j+1) m,color k) := by
    rw [dot_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hlt := (Finset.mem_Ico.mp hk).2
    simp [atBit,periodCode,dot,hlt,show k<m+1 by omega]
  have hadd (u v : Fin (m+1)→ZMod 2) (k : ℕ) :
      atBit m (u+v) k=atBit m u k+atBit m v k := by
    unfold atBit
    split_ifs <;> simp
  simp only [yParity,p,dot_add_right,hadd,Finset.sum_add_distrib]
  rw [ht]
  have hfirst : atBit m (periodCode m a) (j-1)=dot a (color (j-1)) := by
    simp [atBit,periodCode,dot,show j-1<m by omega,show j-1<m+1 by omega]
  have hlast : atBit m (periodCode m a) m=0 := by simp [atBit,periodCode]
  rw [hfirst,hlast,add_zero]
  abel


private theorem block_two_ones :
    ∀ a : Color, a≠0 → ∃ i j : Fin 4, i≠j ∧ dot a (columns i)=1 ∧ dot a (columns j)=1 := by
  decide

/-- Literal count of ones below the final bit. -/
def lowWeight (m : ℕ) (x : Fin (m+1)→ZMod 2) : ℕ :=
  ((Finset.range m).filter fun i => atBit m x i=1).card

/-- Every nonzero periodic direction has at least four low ones, witnessed
by the first two complete period-four blocks. -/
theorem nonzero_periodCode_weight (m : ℕ) (hm : 8≤m) (a : Color) (ha : a≠0) :
    4≤lowWeight m (periodCode m a) := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := block_two_ones a ha
  have hv : i.val≠j.val := fun h => hij (Fin.ext h)
  let S : Finset ℕ := {i.val,j.val,i.val+4,j.val+4}
  have hcard : S.card=4 := by
    simp [S,hv,show i.val≠j.val+4 by omega,show j.val≠i.val+4 by omega]
  have hb (k : Fin 4) (t : ℕ) (ht : t<2) (h : dot a (columns k)=1) :
      atBit m (periodCode m a) (k.val+4*t)=1 := by
    have hk : k.val+4*t<m := by omega
    have he : color (k.val+4*t)=columns k := by
      unfold color
      congr 1
      apply Fin.ext
      change (k.val+4*t)%4=k.val
      omega
    simpa [atBit,periodCode,hk,show k.val+4*t<m+1 by omega,he,dot] using h
  have hsub : S⊆(Finset.range m).filter (fun i => atBit m (periodCode m a) i=1) := by
    intro k hk
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk
    rw [Finset.mem_filter,Finset.mem_range]
    rcases hk with rfl|rfl|rfl|rfl
    · exact ⟨by omega,by simpa using hb i 0 (by omega) hi⟩
    · exact ⟨by omega,by simpa using hb j 0 (by omega) hj⟩
    · exact ⟨by omega,by simpa using hb i 1 (by omega) hi⟩
    · exact ⟨by omega,by simpa using hb j 1 (by omega) hj⟩
  unfold lowWeight
  calc
    4=S.card := hcard.symm
    _≤_ := Finset.card_le_card hsub

/-- Every nonzero affine parameter gives at least three low ones: the
last-Y offset toggles only one low coordinate. -/
theorem nonzero_affine_weight (m : ℕ) (hm : 8≤m) (a : Color) (ha : a≠0) :
    3≤lowWeight m (offset m+periodCode m a) := by
  classical
  let W := (Finset.range m).filter (fun i => atBit m (periodCode m a) i=1)
  have hW : 4≤W.card := nonzero_periodCode_weight m hm a ha
  have hsub : W.erase (m-1)⊆(Finset.range m).filter (fun i =>
      atBit m (offset m+periodCode m a) i=1) := by
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    have hk' := Finset.mem_filter.mp (Finset.mem_erase.mp hk).2
    have hkm : k<m := Finset.mem_range.mp hk'.1
    rw [Finset.mem_filter]
    refine ⟨hk'.1,?_⟩
    have h := hk'.2
    simp only [atBit,show k<m+1 by omega,dite_true] at h ⊢
    simpa [Pi.add_apply,offset,hne,show k≠m by omega] using h
  have herase := Finset.card_le_card hsub
  change (W.erase (m-1)).card≤lowWeight m (offset m+periodCode m a) at herase
  by_cases hx : m-1 ∈ W
  · rw [Finset.card_erase_of_mem hx] at herase
    omega
  · rw [Finset.erase_eq_of_notMem hx] at herase
    omega

theorem periodCode_zero (m : ℕ) : periodCode m 0=0 := by
  funext i
  simp [periodCode]

theorem periodCode_add (m : ℕ) (a b : Color) :
    periodCode m (a+b)=periodCode m a+periodCode m b := by
  funext i
  simp only [periodCode,Pi.add_apply]
  split_ifs
  · simp [add_mul,Finset.sum_add_distrib]
  · simp

/-- All affine support words other than the last-Y offset have low Hamming
weight at least three. This excludes every other literal short Pauli shift. -/
theorem affineSupport_other_weight (m : ℕ) (hm : 8≤m) (x : Fin (m+1)→ZMod 2)
    (hx : x ∈ affineSupport m) (hne : x≠offset m) : 3≤lowWeight m x := by
  classical
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  have ha : a≠0 := by
    intro h
    subst a
    exact hne (by simp [periodCode_zero])
  exact nonzero_affine_weight m hm a ha


private theorem word_add_self {m : ℕ} (x : Fin (m+1)→ZMod 2) : x+x=0 := by
  funext i
  change x i+x i=0
  have h : (2:ZMod 2)=0 := by decide
  rw [← two_mul,h,zero_mul]

/-- The actual oriented crossing-edge collection for an affine shift. -/
def crossing (m : ℕ) (s : Fin (m+1)→ZMod 2) : Finset (Fin (m+1)→ZMod 2) :=
  (affineSupport m).filter fun x => x+s ∉ affineSupport m

theorem crossing_inside (m : ℕ) (s : Fin (m+1)→ZMod 2)
    (hs : s∈Set.range (periodCode m)) : crossing m s=∅ := by
  classical
  obtain ⟨a,rfl⟩ := hs
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := Finset.mem_filter.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h.1
  apply h.2
  apply Finset.mem_image.mpr
  refine ⟨b+a,Finset.mem_univ _,?_⟩
  rw [periodCode_add,add_assoc]

theorem crossing_outside (m : ℕ) (s : Fin (m+1)→ZMod 2)
    (hs : s∉Set.range (periodCode m)) : crossing m s=affineSupport m := by
  classical
  ext x
  simp only [crossing,Finset.mem_filter]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx,?_⟩
    intro hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    apply hs
    refine ⟨a+b,?_⟩
    rw [periodCode_add]
    have hz : x+(x+s)=s := by rw [← add_assoc,word_add_self,zero_add]
    calc
      periodCode m a+periodCode m b =
        (offset m+offset m)+(periodCode m a+periodCode m b) := by
          rw [word_add_self,zero_add]
      _ = (offset m+periodCode m a)+(offset m+periodCode m b) := by abel
      _ = x+(x+s) := congrArg₂ (·+·) ha hb
      _ = s := hz

/-- The exact internal X signed crossing sum, over the actual low adjacent
shift, is zero, both when that shift is in the linear directions and when not. -/
theorem actual_X_crossing_sum (m j : ℕ) (hm : 8≤m) (hj : 1≤j) (hjm : j+1≤m) :
    ∑ x ∈ crossing m (fun i => if i.val=j ∨ i.val+1=j then 1 else 0),
      bitSign (atBit m x (j-1)+atBit m x j)=0 := by
  classical
  let s : Fin (m+1)→ZMod 2 := fun i => if i.val=j ∨ i.val+1=j then 1 else 0
  change ∑ x ∈ crossing m s,bitSign (atBit m x (j-1)+atBit m x j)=0
  by_cases h : s∈Set.range (periodCode m)
  · rw [crossing_inside m s h,Finset.sum_empty]
  · rw [crossing_outside m s h]
    exact actual_X_character_sum m j hm hj hjm

/-- The exact internal Y signed crossing sum for the actual adjacent-plus-last
shift; the physical low-tail character is the one already proved nonzero. -/
theorem actual_Y_crossing_sum (m j : ℕ) (hm : 8≤m) (hj : 1≤j) (hjm : j+1≤m) :
    ∑ x ∈ crossing m (fun i => if i.val=j ∨ i.val+1=j ∨ i.val=m then 1 else 0),
      bitSign (yParity m j x)=0 := by
  classical
  let s : Fin (m+1)→ZMod 2 := fun i => if i.val=j ∨ i.val+1=j ∨ i.val=m then 1 else 0
  change ∑ x ∈ crossing m s,bitSign (yParity m j x)=0
  have h : s∉Set.range (periodCode m) := by
    rintro ⟨a,ha⟩
    have hlast := congrFun ha ⟨m,by omega⟩
    have hf : (0:ZMod 2)=1 := by simpa [s,periodCode] using hlast
    exact zero_ne_one hf
  rw [crossing_outside m s h]
  exact actual_Y_character_sum m j hm hj hjm

/-- Literal finite supports of the five small-order nondegenerate examples. -/
def smallSupport (n : ℕ) : List ℕ :=
  match n with
  | 4 => [12,15]
  | 5 => [24,30]
  | 6 => [7,21,34,48]
  | 7 => [9,61,84,96]
  | 8 => [19,54,192,229]
  | _ => []

/-- The exact weight on the actual n-bit labels. -/
def bitWeight (n u : ℕ) : ℤ := ((List.range n).filter fun j => u.testBit j).length

/-- Original EJM phase exponent prior to the sign flips. -/
def basePhase (n u : ℕ) : ℤ := if u=0 then 0 else bitWeight n u - 1

/-- The actual physical Pauli conjugation masks. Axis p=0,1,2 denotes X,Y,Z. -/
def physicalMask (n j p : ℕ) : ℕ × ℕ × ℕ :=
  let m := n-1
  let last := 2^m
  let right := 2^(m-1)
  let adjacent := 2^j + if j=0 then 0 else 2^(j-1)
  let tail := last-2^j
  if j=m then
    if p=0 then (right,last,0)
    else if p=1 then (right+last,last,3) else (last,0,0)
  else
    if p=0 then (adjacent,0,0)
    else if p=1 then (adjacent+last,tail,1) else (last,tail,0)

/-- Real part of the exact crossing coefficient, as an integer sum over the
literal small-order support vertices. -/
def crossReal (n j p : ℕ) : ℤ :=
  let (s,z,b) := physicalMask n j p
  ((smallSupport n).map fun u =>
    let v := u ^^^ s
    if (smallSupport n).contains v then 0 else
      let k := ((b:ℤ)+2*bitWeight n (u &&& z)+basePhase n u-basePhase n v)%4
      if k=0 then 1 else if k=2 then -1 else 0).sum

/-- Exact small-order crossing test, checking all three axes per qubit. -/
def smallCheck (n : ℕ) : Bool :=
  (List.range n).all fun j =>
    (List.range 3).all fun p =>
      crossReal n j p == (if j=n-1 ∧ p=1 then -1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- All five exceptional small-order supports satisfy the physical crossing
real parts that reverse only the last Y component. -/
theorem all_small_crossings : smallCheck 4=true ∧ smallCheck 5=true ∧
    smallCheck 6=true ∧ smallCheck 7=true ∧ smallCheck 8=true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide

/-- Gaussian integer arithmetic for the actual five-qubit ket. -/
abbrev Gaussian := ℤ × ℤ
def gAdd (x y : Gaussian) : Gaussian := (x.1+y.1,x.2+y.2)
def gNeg (x : Gaussian) : Gaussian := (-x.1,-x.2)
def gMul (x y : Gaussian) : Gaussian := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def gConj (x : Gaussian) : Gaussian := (x.1,-x.2)
def gNormSq (x : Gaussian) : ℤ := x.1^2+x.2^2
def iPow (k : ℤ) : Gaussian :=
  if k%4=0 then (1,0) else if k%4=1 then (0,1) else if k%4=2 then (-1,0) else (0,-1)

/-- Exact sign-flipped fifth-order computational phase amplitude. -/
def phase5 (u : ℕ) : Gaussian :=
  iPow (basePhase 5 u + if (smallSupport 5).contains u then 2 else 0)

/-- Actual five-qubit ket amplitude numerator after H on the last bit and
the inverse suffix-XOR CNOT coordinate transform. Denominator is 8. -/
def ket5 (y : ℕ) : Gaussian :=
  let low := (y ^^^ (y >>> 1))%16
  if y.testBit 4 then gAdd (phase5 low) (gNeg (phase5 (low+16)))
  else gAdd (phase5 low) (phase5 (low+16))

/-- Place two subsystem indices on the pairs (0,1) or (0,2); the remaining
three bits are the actual traced subsystem. -/
def embed5 (pair02 : Bool) (a r : ℕ) : ℕ :=
  if pair02 then a%2 + 2*(r%2) + 4*(a/2) + 8*(r/2)
  else a+4*r

/-- Numerator of an actual two-qubit reduced density entry; denominator 64. -/
def reduced5 (pair02 : Bool) (a b : ℕ) : Gaussian :=
  ((List.range 8).map fun r => gMul (ket5 (embed5 pair02 a r))
    (gConj (ket5 (embed5 pair02 b r)))).foldl gAdd (0,0)

/-- Actual reduced-operator Hilbert–Schmidt square numerator; denominator 4096. -/
def pairPurityNumerator5 (pair02 : Bool) : ℤ :=
  ((List.range 4).map fun a => ((List.range 4).map fun b =>
    gNormSq (reduced5 pair02 a b)).sum).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- Actual five-qubit pair purities 207/512 and 135/512 are unequal. -/
theorem five_qubit_pair_purities :
    pairPurityNumerator5 false=1656 ∧ pairPurityNumerator5 true=1080 := by
  constructor <;> decide

/-- The abstract scalar comparison consumed by the physical all-order
Pauli-pair perturbation bound. The proof is exact for every δ<1/4. -/
theorem pair_purity_strict_gap (δ JA JB : ℝ) (hδ0 : 0≤δ) (hδ : δ<1/4)
    (hA : (1-δ)^2≤JA) (hB : JB≤9*δ^2) : JB<JA := by
  have h : 0 < (1-4*δ)*(1+2*δ) := mul_pos (by linarith) (by linarith)
  nlinarith only [h,hA,hB]


/-- Full binary word weight in the actual phase state. -/
def wordWeight (m : ℕ) (x : Fin (m+1)→ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i≠0).card

/-- The unperturbed unit-modulus product phase. -/
def prePhase (m : ℕ) (x : Fin (m+1)→ZMod 2) : ℂ :=
  -Complex.I * Complex.I ^ wordWeight m x

/-- Actual repaired EJM phase and subsequent affine-support sign flips. -/
def postPhase (m : ℕ) (x : Fin (m+1)→ZMod 2) : ℂ :=
  if x=0 then 1 else if x∈affineSupport m then -prePhase m x else prePhase m x

theorem prePhase_norm (m : ℕ) (x : Fin (m+1)→ZMod 2) : ‖prePhase m x‖=1 := by
  simp [prePhase,norm_pow]

theorem postPhase_norm (m : ℕ) (x : Fin (m+1)→ZMod 2) : ‖postPhase m x‖=1 := by
  unfold postPhase
  split_ifs <;> simp [prePhase_norm]

/-- Literal monomial Pauli phase on the binary word. -/
def pauliPhase (m : ℕ) (z : Fin (m+1)→ZMod 2) (p : ℕ) (u : Fin (m+1)→ZMod 2) : ℂ :=
  Complex.I^p * (if (∑ i,z i*u i)=0 then 1 else -1)

theorem pauliPhase_norm (m : ℕ) (z : Fin (m+1)→ZMod 2) (p : ℕ)
    (u : Fin (m+1)→ZMod 2) : ‖pauliPhase m z p u‖=1 := by
  unfold pauliPhase
  split_ifs <;> simp [norm_pow]

/-- Actual phase-frame monomial Pauli expectation, including the normalization. -/
def pauliExpectation (m : ℕ) (s z : Fin (m+1)→ZMod 2) (p : ℕ)
    (a : (Fin (m+1)→ZMod 2)→ℂ) : ℂ :=
  (2:ℂ)⁻¹^(m+1) * ∑ u, pauliPhase m z p u * a u * star (a (u+s))

/-- The actual phase repair and the eight sign flips alter any normalized
Pauli expectation by at most 36/2^n, n=m+1. Only the at most eighteen
oriented edges with an altered endpoint can contribute. -/
theorem actual_pauli_perturbation_bound (m : ℕ) (hm : 8≤m)
    (s z : Fin (m+1)→ZMod 2) (p : ℕ) :
    ‖pauliExpectation m s z p (postPhase m)-pauliExpectation m s z p (prePhase m)‖
      ≤ 36/(2:ℝ)^(m+1) := by
  classical
  let B := insert (0 : Fin (m+1)→ZMod 2) (affineSupport m)
  let E := B ∪ B.image (fun x => x+s)
  have hB : B.card ≤ 9 := by
    calc
      _≤(affineSupport m).card+1 := Finset.card_insert_le _ _
      _=9 := by rw [affineSupport_card m hm]
  have hE : E.card≤18 := by
    calc
      _≤B.card+(B.image (fun x => x+s)).card := Finset.card_union_le _ _
      _≤B.card+B.card := Nat.add_le_add_left Finset.card_image_le _
      _≤18 := by omega
  have hsame (u : Fin (m+1)→ZMod 2) (hu : u∉B) : postPhase m u=prePhase m u := by
    have h1 : u≠0 := by intro h; exact hu (by simp [B,h])
    have h2 : u∉affineSupport m := by intro hx; exact hu (by simp [B,hx])
    simp [postPhase,h1,h2]
  let f := fun u : Fin (m+1)→ZMod 2 =>
    pauliPhase m z p u * postPhase m u * star (postPhase m (u+s)) -
    pauliPhase m z p u * prePhase m u * star (prePhase m (u+s))
  have hzero (u : Fin (m+1)→ZMod 2) (hu : u∉E) : f u=0 := by
    have h1 : u∉B := fun hx => hu (Finset.mem_union_left _ hx)
    have h2 : u+s∉B := by
      intro hx
      apply hu
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨u+s,hx,by rw [add_assoc,word_add_self,add_zero]⟩
    simp [f,hsame u h1,hsame (u+s) h2]
  have hf (u : Fin (m+1)→ZMod 2) : ‖f u‖≤2 := by
    calc
      _ ≤ ‖pauliPhase m z p u * postPhase m u * star (postPhase m (u+s))‖ +
          ‖pauliPhase m z p u * prePhase m u * star (prePhase m (u+s))‖ :=
        norm_sub_le _ _
      _ = 2 := by norm_num [pauliPhase_norm,postPhase_norm,prePhase_norm]
  have hsum : (∑ u, f u) = ∑ u ∈ E, f u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro u _ hu
    exact hzero u hu
  have hS : ‖∑ u, f u‖≤36 := by
    rw [hsum]
    calc
      _≤∑ u ∈ E, ‖f u‖ := norm_sum_le _ _
      _≤∑ _u ∈ E, (2:ℝ) := Finset.sum_le_sum (fun u _ => hf u)
      _≤36 := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hc : (E.card:ℝ)≤18 := by exact_mod_cast hE
        linarith
  have hmain : pauliExpectation m s z p (postPhase m)-pauliExpectation m s z p (prePhase m)
      = (2:ℂ)⁻¹^(m+1)*(∑ u,f u) := by
    unfold pauliExpectation f
    rw [Finset.sum_sub_distrib,mul_sub]
  rw [hmain,norm_mul,norm_pow,norm_inv]
  norm_num
  rw [div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm (36:ℝ)]
  exact mul_le_mul_of_nonneg_left hS (by positivity)

end D5.S3.Quantum.Measurement.ElegantJoint.SameOrientationEJM
