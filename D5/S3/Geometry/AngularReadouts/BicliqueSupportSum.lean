/- GID: D5/S3/Geometry/AngularReadouts/BicliqueSupportSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueSupportSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Track a bit for each distinct left label, tabulate suffix weights once per state, and sum compatible independent right residues over a commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.StarQuotientWeights

namespace D5.S3.Geometry.AngularReadouts.BicliqueSupportSum
set_option autoImplicit false
abbrev Z := Fin 9
variable {k m n : ℕ} {R : Type} [CommSemiring R]

def mark (s : BitVec k) (t : Fin k) := s ||| BitVec.twoPow k t.val

private theorem marked (s : BitVec k) (t u : Fin k) :
    (mark s t).getLsbD u.val = true ↔ s.getLsbD u.val = true ∨ t=u := by
  simp [mark,Fin.ext_iff]
  exact or_congr_right eq_comm

abbrev Layer (k : ℕ) (R : Type) := Vector R (2^k)
def build (f : BitVec k → R) : Layer k R := Vector.ofFn (fun j => f (BitVec.ofFin j))
def read (v : Layer k R) (s : BitVec k) := v[s.toNat]

omit [CommSemiring R] in
private theorem get_build (f : BitVec k → R) (s : BitVec k) : read (build f) s = f s := by
  cases s; simp [read,build,BitVec.toNat]

/-- The successor layer is a vector of already evaluated entries. -/
def layers : {m : ℕ} → (Fin m → Z → Fin k) → (Fin m → Z → R) → Layer k R → Layer k R
  | 0,_,_,last => last
  | m+1,tag,w,last =>
    let tail := layers (m:=m) (fun i => tag i.succ) (fun i => w i.succ) last
    build (fun s => ∑ x : Z, w 0 x * read tail (mark s (tag 0 x)))

def support : {m : ℕ} → (Fin m → Z → Fin k) → (Fin m → Z) → BitVec k → BitVec k
  | 0,_,_,s => s
  | m+1,tag,a,s => support (m:=m) (fun i => tag i.succ) (fun i => a i.succ) (mark s (tag 0 (a 0)))

theorem support_iff (tag : Fin m → Z → Fin k) (a : Fin m → Z) (s : BitVec k) (u : Fin k) :
    (support tag a s).getLsbD u.val = true ↔ s.getLsbD u.val = true ∨ ∃ i, tag i (a i)=u := by
  induction m generalizing s with
  | zero => simp [support]
  | succ m ih => simp only [support,ih,marked,Fin.exists_fin_succ,or_assoc]

private theorem enumerate (tag : Fin m → Z → Fin k) (w : Fin m → Z → R) (last : Layer k R) (s : BitVec k) :
    read (layers tag w last) s = ∑ a : Fin m → Z, (∏ i, w i (a i)) * read last (support tag a s) := by
  induction m generalizing s with
  | zero => simp [layers,support]
  | succ m ih =>
    simp only [layers,get_build,ih,Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Z)).sum_comp (fun a => (∏ i, w i (a i)) * read last (support tag a s))]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    simp [Fin.prod_univ_succ,Fin.consEquiv,support,mul_assoc]

def allowed (ok : Fin k → Fin n → Z → Bool) (s : BitVec k) (j : Fin n) (y : Z) :=
  decide (∀ t, s.getLsbD t.val = true → ok t j y = true)

def terminal (ok : Fin k → Fin n → Z → Bool) (v : Fin n → Z → R) (s : BitVec k) :=
  ∏ j, ∑ y : Z, if allowed ok s j y then v j y else 0

def compute (tag : Fin m → Z → Fin k) (ok : Fin k → Fin n → Z → Bool)
    (w : Fin m → Z → R) (v : Fin n → Z → R) :=
  read (layers tag w (build (terminal ok v))) 0

theorem weighted (tag : Fin m → Z → Fin k) (ok : Fin k → Fin n → Z → Bool)
    (w : Fin m → Z → R) (v : Fin n → Z → R) :
    compute tag ok w v = ∑ a : Fin m → Z, ∑ b : Fin n → Z,
      if ∀ i j, ok (tag i (a i)) j (b j) = true then (∏ i, w i (a i)) * ∏ j, v j (b j) else 0 := by
  simp only [compute,enumerate,get_build,terminal,Fintype.prod_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have rule : (∀ j, allowed ok (support tag a 0) j (b j)=true) ↔ ∀ i j, ok (tag i (a i)) j (b j)=true := by
    have zero (t : Fin k) : (0 : BitVec k).getLsbD t.val = false := by simp
    simp only [allowed,decide_eq_true_eq,support_iff,zero,Bool.false_eq_true,false_or]
    exact ⟨fun h i j => h j _ ⟨i,rfl⟩,fun h j _ ⟨i,hi⟩ => hi ▸ h i j⟩
  simp only [rule]

/-- Specializing a leaf to a finite palette can be expanded before summing the other factors. -/
theorem expand {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] (encode : A → Z)
    (w : I → A → R) (f : (I → Z) → R) :
    (∑ p : I → Z, (∏ i, ∑ b : A, if p i=encode b then w i b else 0) * f p) =
    ∑ a : I → A, (∏ i, w i (a i)) * f (encode ∘ a) := by
  classical
  simp only [Fintype.prod_sum,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have cond (p : I → Z) : (∀ i, p i=encode (a i)) ↔ p=encode ∘ a := funext_iff.symm
  simp only [cond,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end D5.S3.Geometry.AngularReadouts.BicliqueSupportSum
