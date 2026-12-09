/- GID: D5/S3/Geometry/AngularReadouts/TernarySupportTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TernarySupportTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deterministic transfer over ternary column carries computes the independent bit weights of all grid assignments of any finite ternary incidence system, grouped by their exact zero coordinates. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.TernarySupportTransfer
set_option autoImplicit false

abbrev Digit := Fin 2
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
abbrev Column (J : Type) := J → Digit
abbrev Carry (I : Type) := I → Fin 3
abbrev Mask (J : Type) := Finset J
abbrev State (I J : Type) := Carry I × Mask J
variable (rows : I → Fin 3 → J)

def total (c : Carry I) (x : Column J) (r : I) : ℕ :=
  (c r).val+(x (rows r 0)).val+(x (rows r 1)).val+(x (rows r 2)).val

def next (u : State I J) (x : Column J) : State I J :=
  (fun r => ⟨total rows u.1 x r/2,by
    have := (u.1 r).isLt
    have := (x (rows r 0)).isLt
    have := (x (rows r 1)).isLt
    have := (x (rows r 2)).isLt
    unfold total; omega⟩,u.2.filter fun j => x j=0)

def parity (d : Digit) (c : Carry I) (x : Column J) : Bool :=
  decide (∀ r, total rows c x r%2=d.val)

def readWord : {b : ℕ} → (Fin b → Digit) → ℕ
  | 0,_ => 0
  | _+1,s => (s 0).val+2*readWord (fun i => s i.succ)

theorem unique_word (b k : ℕ) (hk : k<2^b) : ∃! s : Fin b → Digit, readWord s=k := by
  induction b generalizing k with
  | zero =>
    have e : k=0 := by simpa using hk
    exact ⟨Fin.elim0,e.symm,fun _ _ => Subsingleton.elim _ _⟩
  | succ b ih =>
    have bound : k/2<2^b := by rw [pow_succ] at hk; omega
    obtain ⟨s,hs,uniq⟩ := ih _ bound
    let lo : Digit := ⟨k%2,Nat.mod_lt _ (by decide)⟩
    refine ⟨Fin.cons lo s,?_,?_⟩
    · change lo.val+2*readWord (fun i => s i)=k
      rw [hs]; exact Nat.mod_add_div _ _
    · intro x hx
      change (x 0).val+2*readWord (fun i => x i.succ)=k at hx
      have small := (x 0).isLt
      have head : x 0=lo := Fin.ext (by change (x 0).val=k%2; omega)
      have tail := uniq (fun i => x i.succ) (by omega)
      funext j
      exact Fin.cases head (fun i => congrFun tail i) j

theorem word_inj {b : ℕ} (x y : Fin b → Digit) (eq : readWord x=readWord y) : x=y := by
  induction b with
  | zero => exact Subsingleton.elim _ _
  | succ b ih =>
    change (x 0).val+2*readWord (fun i => x i.succ)=(y 0).val+2*readWord (fun i => y i.succ) at eq
    have hx := (x 0).isLt
    have hy := (y 0).isLt
    have head : x 0=y 0 := Fin.ext (by omega)
    have tail := ih (fun i => x i.succ) (fun i => y i.succ) (by omega)
    funext j
    exact Fin.cases head (fun i => congrFun tail i) j

def rowsMatch {b : ℕ} (d : Fin b → Digit) (s : Fin b → Column J) (c : Carry I) :=
  ∀ r, (c r).val + readWord (fun i => s i (rows r 0))+
    readWord (fun i => s i (rows r 1))+readWord (fun i => s i (rows r 2))=readWord d

def remaining {b : ℕ} (S : Mask J) (s : Fin b → Column J) :=
  S.filter fun j => readWord (fun i => s i j)=0

private theorem digit_split (c x y z A B C D : ℕ) (d : Digit) :
    c+(x+2*A)+(y+2*B)+(z+2*C)=d.val+2*D ↔
    (c+x+y+z)%2=d.val ∧ (c+x+y+z)/2+A+B+C=D := by
  have := d.isLt
  omega

omit [Fintype J] [DecidableEq J] in
private theorem rows_succ {b : ℕ} (d : Fin (b+1) → Digit) (s : Fin (b+1) → Column J) (u : State I J) :
    rowsMatch rows d s u.1 ↔ parity rows (d 0) u.1 (s 0)=true ∧
      rowsMatch rows (fun i => d i.succ) (fun i => s i.succ) (next rows u (s 0)).1 := by
  unfold rowsMatch parity
  rw [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun r => ((digit_split ..).1 (h r)).1,fun r => ((digit_split ..).1 (h r)).2⟩
  · rintro ⟨p,q⟩ r
    exact (digit_split ..).2 ⟨p r,q r⟩


omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem mask_succ {b : ℕ} (s : Fin (b+1) → Column J) (u : State I J) :
    remaining (next rows u (s 0)).2 (fun i => s i.succ)=remaining u.2 s := by
  ext j
  simp only [remaining,next,Finset.mem_filter,readWord,Nat.add_eq_zero_iff,
    Nat.mul_eq_zero,OfNat.ofNat_ne_zero,false_or,Fin.val_eq_zero_iff]
  tauto

variable {R : Type*} [CommSemiring R]
/-- At a fixed bit column the weights and pin tests may depend on every
coordinate. A terminal weight may select any requested set of zero masks. -/
def wires : {b : ℕ} → (Fin b → Digit) → (Fin b → Column J → R) → (Mask J → R) → State I J → R
  | 0,_,_,endWeight,u => if ∀ r, u.1 r=0 then endWeight u.2 else 0
  | _+1,d,W,endWeight,u => ∑ x : Column J, if parity rows (d 0) u.1 x then
      W 0 x*wires (fun i => d i.succ) (fun i => W i.succ) endWeight (next rows u x) else 0

open scoped Classical in
theorem expansion {b : ℕ} (d : Fin b → Digit) (W : Fin b → Column J → R)
    (endWeight : Mask J → R) (u : State I J) :
    wires rows d W endWeight u = ∑ s : Fin b → Column J, if rowsMatch rows d s u.1 then
      (∏ i, W i (s i))*endWeight (remaining u.2 s) else 0 := by
  classical
  induction b generalizing u with
  | zero =>
    have rm (s : Fin 0 → Column J) : rowsMatch rows d s u.1 ↔ ∀ r, u.1 r=0 := by
      simp only [rowsMatch,readWord,Nat.add_zero,Fin.val_eq_zero_iff]
    have rem (s : Fin 0 → Column J) : remaining u.2 s=u.2 := by simp [remaining,readWord]
    change (if ∀ r, u.1 r=0 then endWeight u.2 else 0)=_
    simp_rw [rm,rem]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
  | succ b ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (b+1) => Column J)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    change (if parity rows (d 0) u.1 x then _ else _) = _
    by_cases ok : parity rows (d 0) u.1 x=true
    · rw [ite_eq_left ok,ih,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have h := rows_succ rows d (Fin.cons x s) u
      have e := mask_succ rows (Fin.cons x s) u
      simp only [Fin.cons_zero,Fin.cons_succ,ok,true_and] at h e
      change W 0 x*(if rowsMatch rows _ s _ then _ else 0) = if rowsMatch rows d (Fin.cons x s) u.1 then _ else 0
      rw [h]
      simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
        mul_ite,mul_zero,mul_assoc,e]
      rfl
    · rw [ite_eq_right ok]
      symm
      apply Finset.sum_eq_zero
      intro s _
      have h := rows_succ rows d (Fin.cons x s) u
      have no : ¬rowsMatch rows d (Fin.cons x s) u.1 := fun yes => ok (by simpa only [Fin.cons_zero] using (h.mp yes).1)
      exact ite_eq_right no

/-- Distinct inputs for both possible values of the bit of each coordinate. -/
def bitWeight {b : ℕ} (W : Fin b → J → Digit → R) (i : Fin b) (x : Column J) : R :=
  ∏ j, W i j (x j)


end D5.S3.Geometry.AngularReadouts.TernarySupportTransfer
