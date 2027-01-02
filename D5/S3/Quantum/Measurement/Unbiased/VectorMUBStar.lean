/- GID: D5/S3/Quantum/Measurement/Unbiased/VectorMUBStar
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Unbiased/VectorMUBStar
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Pi, mathlib/module/Mathlib.Analysis.Complex.Basic]
   utility: none
   digest: Finite actual two-type basis star moments, covariance and parity-sector positivity in the direct vector-coordinate MUB degree-six obstruction. -/
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators
namespace D5.S3.Quantum.Measurement.Unbiased.VectorMUBStar

variable {B C R S : Type*} [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype S] [Nonempty S]

/-- Actual local real-coordinate array for the two fixed basis types. A sample
    selects all columns simultaneously, so repeated columns remain correlated. -/
abbrev Coordinate (C R S : Type*) := Bool → S → C → R → ℝ

def avg {T : Type*} [Fintype T] (f : T → ℝ) : ℝ :=
  (∑ t, f t) / (Fintype.card T : ℝ)

theorem avg_one {T : Type*} [Fintype T] [Nonempty T] :
    avg (fun _ : T => (1:ℝ)) = 1 := by
  simp [avg, Fintype.card_ne_zero]

theorem avg_nonneg {T : Type*} [Fintype T] (f : T → ℝ) (h : ∀ t, 0 ≤ f t) :
    0 ≤ avg f := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_add {T : Type*} [Fintype T] (f g : T → ℝ) :
    avg (fun t => f t + g t) = avg f + avg g := by simp [avg,Finset.sum_add_distrib,add_div]

theorem avg_const_mul {T : Type*} [Fintype T] (a : ℝ) (f : T → ℝ) :
    avg (fun t => a * f t) = a * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_prod_pi (f : B → S → ℝ) :
    avg (fun s : B → S => ∏ b, f b (s b)) = ∏ b, avg (f b) := by
  classical
  simp only [avg, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

abbrev Word (B C R : Type*) := B → List (C × R)

def localEval (A : Coordinate C R S) (t : Bool) (s : S) (w : List (C×R)) : ℝ :=
  (w.map fun cr => A t s cr.1 cr.2).prod

def localMoment (A : Coordinate C R S) (t : Bool) (w : List (C×R)) : ℝ :=
  avg fun s => localEval A t s w

def eval (A : Coordinate C R S) (types : B → Bool) (samples : B → S) (w : Word B C R) : ℝ :=
  ∏ b, localEval A (types b) (samples b) (w b)

def typeMoment (A : Coordinate C R S) (types : B → Bool) (w : Word B C R) : ℝ :=
  avg fun samples => eval A types samples w

theorem typeMoment_factor (A : Coordinate C R S) (types : B→Bool) (w : Word B C R) :
    typeMoment A types w = ∏ b, localMoment A (types b) (w b) := by
  simpa [typeMoment,eval,localMoment] using
    (avg_prod_pi (B:=B) (S:=S) (fun b s => localEval A (types b) s (w b)))

theorem localMoment_nil (A : Coordinate C R S) (t : Bool) :
    localMoment A t [] = 1 := by simpa [localMoment,localEval] using (avg_one (T:=S))

/-- Actual root star: every neighbor has opposite type. -/
def starTypes (anchor : B) (t : Bool) (b : B) : Bool := if b=anchor then t else !t

def starMoment (A : Coordinate C R S) (anchor : B) (w : Word B C R) : ℝ :=
  avg fun t : Bool => typeMoment A (starTypes anchor t) w

def independentMoment (A : Coordinate C R S) (w : Word B C R) : ℝ :=
  avg fun types : B→Bool => typeMoment A types w

theorem independent_factor (A : Coordinate C R S) (w : Word B C R) :
    independentMoment A w = ∏ b, avg (fun t : Bool => localMoment A t (w b)) := by
  unfold independentMoment
  simp only [typeMoment_factor]
  exact avg_prod_pi (B:=B) (S:=Bool) (fun b t => localMoment A t (w b))

def invariantLocal (A : Coordinate C R S) (w : List (C×R)) : Prop :=
  localMoment A false w = localMoment A true w

theorem invariantLocal_constant (A : Coordinate C R S) (w : List (C×R))
    (h : invariantLocal A w) (t : Bool) :
    localMoment A t w = localMoment A false w := by
  cases t <;> simp [invariantLocal] at h ⊢ <;> exact h.symm

theorem typeMoment_invariant (A : Coordinate C R S) (w : Word B C R)
    (h : ∀ b, invariantLocal A (w b)) (types₁ types₂ : B→Bool) :
    typeMoment A types₁ w = typeMoment A types₂ w := by
  rw [typeMoment_factor,typeMoment_factor]
  apply Finset.prod_congr rfl
  intro b _
  exact (invariantLocal_constant A _ (h b) (types₁ b)).trans
    (invariantLocal_constant A _ (h b) (types₂ b)).symm

theorem star_all_local_invariant (A : Coordinate C R S) (w : Word B C R)
    (h : ∀ b, invariantLocal A (w b)) (a : B) :
    starMoment A a w = independentMoment A w := by
  have hc : ∀ types : B→Bool, typeMoment A types w = typeMoment A (fun _ => false) w :=
    fun types => typeMoment_invariant A w h types _
  unfold starMoment independentMoment
  simp only [hc]
  simp [avg, Fintype.card_ne_zero]

/-- Star expectation agrees for any two anchors on a word supported on those
    bases; reversing the root type swaps the two equally-weighted orientations. -/
theorem star_pair_symmetry (A : Coordinate C R S) (w : Word B C R) (a b : B)
    (hab : a ≠ b) (h : ∀ k, k ≠ a → k ≠ b → w k = []) :
    starMoment A a w = starMoment A b w := by
  have he (t : Bool) : typeMoment A (starTypes a t) w =
      typeMoment A (starTypes b (!t)) w := by
    rw [typeMoment_factor,typeMoment_factor]
    apply Finset.prod_congr rfl
    intro k _
    by_cases ha : k=a
    · subst k
      simp [starTypes,hab]
    by_cases hb : k=b
    · subst k
      simp [starTypes,Ne.symm hab]
    · rw [h k ha hb,localMoment_nil,localMoment_nil]
  simp only [starMoment,avg,Fintype.sum_bool,he]
  simp [add_comm]

/-- If only one basis carries a nonconstant local moment, its type is fair
    under every star; all other actual local averages factor out. -/
theorem star_one_nonconstant (A : Coordinate C R S) (w : Word B C R) (a b : B)
    (h : ∀ k, k ≠ b → invariantLocal A (w k)) :
    starMoment A a w = independentMoment A w := by
  classical
  let fac := ∏ k ∈ Finset.univ.erase b, localMoment A false (w k)
  have hf (ts : B→Bool) : typeMoment A ts w = localMoment A (ts b) (w b) * fac := by
    rw [typeMoment_factor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    exact invariantLocal_constant A _ (h k (Finset.mem_erase.mp hk).1) _
  rw [independent_factor]
  have hi : ∏ k, avg (fun t : Bool => localMoment A t (w k)) =
      avg (fun t : Bool => localMoment A t (w b)) * fac := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp only [avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
    rw [invariantLocal_constant A _ (h k (Finset.mem_erase.mp hk).1) true]
    ring
  rw [hi]
  simp only [starMoment,avg,Fintype.sum_bool,hf,Fintype.card_bool,Nat.cast_ofNat]
  by_cases hab : b=a
  · simp [starTypes,hab]
    ring
  · simp [starTypes,hab]
    ring


/-- Average over independent finite choices, expressed in actual product coordinates. -/
theorem avg_prod_type {T U : Type*} [Fintype T] [Fintype U] (f : T×U → ℝ) :
    avg f = avg (fun t : T => avg (fun u : U => f (t,u))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
  ring

theorem avg_constant {T : Type*} [Fintype T] [Nonempty T] (a : ℝ) :
    avg (fun _ : T => a) = a := by
  calc
    _ = a * avg (fun _ : T => (1:ℝ)) := by
      rw [← avg_const_mul]; simp
    _ = a := by rw [avg_one,mul_one]

theorem avg_eval_pi {T U : Type*} [Fintype T] [DecidableEq T] [Fintype U] [Nonempty U]
    (t:T) (f:U→ℝ) : avg (fun p:T→U => f (p t)) = avg f := by
  classical
  let g : T→U→ℝ := fun i u => if i=t then f u else 1
  have hprod (p:T→U) : (∏ i, g i (p i)) = f (p t) := by
    rw [Finset.prod_eq_single t]
    · simp [g]
    · intro i _ hi
      simp [g,hi]
    · simp
  have hlocal : (∏ i, avg (g i)) = avg f := by
    rw [Finset.prod_eq_single t]
    · simp [g]
    · intro i _ hi
      simp [g,hi,avg_one]
    · simp
  rw [← hlocal, ← avg_prod_pi (B:=T) (S:=U) g]
  simp only [hprod]

/-- A finite coordinate sampler retaining the full basis: one cyclic permutation
    of columns, independent scalar-phase labels, and independent column signs. -/
abbrev BasisSample (C P : Type*) := C × ((C→P) × (C→Bool))

def sign (b:Bool) : ℝ := if b then (-1:ℝ) else 1

theorem sign_sq (b:Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem sign_not (b:Bool) : sign (!b) = - sign b := by cases b <;> norm_num [sign]

section Sampler
variable {P:Type*} [Fintype P] [Nonempty P] [AddCommGroup C] [Nonempty C]

/-- Rows of two actual realified orthonormal frames, with scalar phase label.
    The same cyclic shift is used throughout each sample. -/
def sampled (F : Bool→C→P→R→ℝ) : Coordinate C R (BasisSample C P) :=
  fun t s c r => sign (s.2.2 c) * F t (c+s.1) (s.2.1 c) r

/-- Exact covariance: every labelled column samples the finite complete frame
    uniformly. This is the literal covariance used by the real/complex/
    quaternionic proof, with phase-frame identity as (the proven written)
    scalar-algebra realification bridge. -/
theorem sampled_covariance (F : Bool→C→P→R→ℝ) (t:Bool) (c:C) (r z:R) :
    localMoment (sampled F) t [(c,r),(c,z)] =
       avg (fun j:C => avg (fun p:P => F t j p r * F t j p z)) := by
  unfold localMoment
  have he (s:BasisSample C P) :
      localEval (sampled F) t s [(c,r),(c,z)] =
        F t (c+s.1) (s.2.1 c) r * F t (c+s.1) (s.2.1 c) z := by
    simp only [localEval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,sampled]
    calc
      _ = (sign (s.2.2 c) * sign (s.2.2 c)) * (F t (c+s.1) (s.2.1 c) r * F t (c+s.1) (s.2.1 c) z) := by ring
      _ = _ := by rw [sign_sq,one_mul]
  simp only [he]
  rw [avg_prod_type]
  have hs (j:C) : avg (fun u:(C→P)×(C→Bool) =>
      F t (c+j) (u.1 c) r * F t (c+j) (u.1 c) z) =
      avg (fun p:P => F t (c+j) p r * F t (c+j) p z) := by
    rw [avg_prod_type]
    simp only [avg_constant]
    exact avg_eval_pi (T:=C) (U:=P) c (fun p => F t (c+j) p r * F t (c+j) p z)
  simp only [hs]
  unfold avg
  apply congrArg (fun u:ℝ => u / ↑(Fintype.card C))
  exact Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun j => rfl)

/-- Same conditional covariance in both base types is exactly the length-two
    matching identity, not a premise of global MUB families. -/
theorem sampled_local_covariance_invariant (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (c:C) (r z:R) :
    invariantLocal (sampled F) [(c,r),(c,z)] := by
  unfold invariantLocal
  rw [sampled_covariance,sampled_covariance]
  exact h r z


def flip (c:C) (s:BasisSample C P) : BasisSample C P :=
  (s.1,(s.2.1,fun j => if j=c then !(s.2.2 j) else s.2.2 j))

theorem flip_involutive (c:C) : Function.Involutive (flip (P:=P) c) := by
  intro s
  rcases s with ⟨i,p,sg⟩
  simp only [flip]
  congr
  funext j
  by_cases hj:j=c <;> simp [hj]

def flipEquiv (c:C) : Equiv.Perm (BasisSample C P) :=
  (flip_involutive (P:=P) c).toPerm _

def colCount (c:C) : List (C×R) → ℕ
  | [] => 0
  | x::xs => (if x.1=c then 1 else 0) + colCount c xs

theorem sampled_flip (F : Bool→C→P→R→ℝ) (t:Bool) (s:BasisSample C P)
    (c j:C) (r:R) :
    sampled F t (flip c s) j r =
      (if j=c then -1 else 1) * sampled F t s j r := by
  by_cases hj:j=c <;> simp [sampled,flip,hj,sign_not]

theorem localEval_flip (F : Bool→C→P→R→ℝ) (t:Bool) (s:BasisSample C P)
    (c:C) (w:List (C×R)) :
    localEval (sampled F) t (flip c s) w =
      (-1:ℝ) ^ colCount c w * localEval (sampled F) t s w := by
  induction w with
  | nil => simp [localEval,colCount]
  | cons x xs ih =>
    simp only [localEval,List.map_cons,List.prod_cons] at ih ⊢
    rw [sampled_flip]
    -- rebuild the tail local evaluation before applying induction
    rw [ih]
    by_cases hx:x.1=c <;> simp [colCount,hx,pow_add] <;> ring

/-- Explicit sign-flip bijection proves that every odd-column monomial
    vanishes; no independent-coordinate approximation is used. -/
theorem localMoment_odd_vanishes (F : Bool→C→P→R→ℝ) (t:Bool) (c:C)
    (w:List (C×R)) (h:Odd (colCount c w)) :
    localMoment (sampled F) t w = 0 := by
  have hsign : (-1:ℝ) ^ colCount c w = -1 := by
    rcases h with ⟨k,hk⟩
    rw [hk,pow_add,pow_mul]
    norm_num
  have hs : (∑ s:BasisSample C P, localEval (sampled F) t s w) =
      ∑ s:BasisSample C P, localEval (sampled F) t (flip c s) w := by
    exact Fintype.sum_equiv (flipEquiv (P:=P) c).symm _ _ fun s => by
      exact congrArg (fun z => localEval (sampled F) t z w) ((flip_involutive c) s).symm
  simp only [localEval_flip,hsign,neg_one_mul,Finset.sum_neg_distrib] at hs
  unfold localMoment avg
  have hz : (∑ s:BasisSample C P, localEval (sampled F) t s w)=0 := by linarith
  rw [hz,zero_div]


theorem colCount_append (c:C) (u v:List (C×R)) :
    colCount c (u++v) = colCount c u + colCount c v := by
  induction u with
  | nil => simp [colCount]
  | cons x xs ih => simp [colCount,ih,Nat.add_assoc]

theorem colCount_sum (w:List (C×R)) : (∑ c:C, colCount c w) = w.length := by
  classical
  induction w with
  | nil => simp [colCount]
  | cons x xs ih =>
    simp only [colCount,List.length_cons,Finset.sum_add_distrib,ih]
    rw [Finset.sum_eq_single x.1]
    · simp
      omega
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

def balancedLocal (w:List (C×R)) : Prop := ∀ c:C, Even (colCount c w)

theorem balancedLocal_even_length (w:List (C×R)) (h:balancedLocal w) : Even w.length := by
  rw [← colCount_sum]
  exact Finset.even_sum (fun b => colCount b w) (fun b _ => h b)

theorem balancedLocal_nonempty_two (w:List (C×R)) (hb:balancedLocal w) (hn:w≠[]) :
    2≤w.length := by
  have h := balancedLocal_even_length w hb
  have hp : 0<w.length := List.length_pos_iff.mpr hn
  rcases h with ⟨k,hk⟩
  omega

theorem balancedLocal_short_invariant (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:List (C×R)) (hb:balancedLocal w) (hl:w.length≤2) :
    invariantLocal (sampled F) w := by
  cases w with
  | nil => simp [invariantLocal,localMoment_nil]
  | cons x xs =>
    cases xs with
    | nil =>
      have hh := hb x.1
      simp [colCount] at hh
    | cons y ys =>
      have hnil : ys=[] := by
        have hlen : ys.length=0 := by simp only [List.length_cons] at hl; omega
        exact List.length_eq_zero_iff.mp hlen
      subst ys
      have hxy : x.1=y.1 := by
        by_contra hne
        have hh := hb x.1
        simp [colCount,Ne.symm hne] at hh
      rcases x with ⟨cx,rx⟩
      rcases y with ⟨cy,ry⟩
      simp only at hxy
      subst cy
      exact sampled_local_covariance_invariant F h cx rx ry

def degree (w:Word B C R) : ℕ := ∑ b, (w b).length

def active (w:Word B C R) : Finset B := Finset.univ.filter fun b => w b ≠ []

def balanced (w:Word B C R) : Prop := ∀ b, balancedLocal (w b)

theorem degree_append (u v:Word B C R) :
    degree (fun b => u b ++ v b) = degree u + degree v := by
  simp [degree,List.length_append,Finset.sum_add_distrib]

theorem degree_even (w:Word B C R) (h:balanced w) : Even (degree w) := by
  exact Finset.even_sum (fun b => (w b).length) (fun b _ => balancedLocal_even_length _ (h b))

theorem active_card_two_le_degree (w:Word B C R) (h:balanced w) :
    2*(active w).card ≤ degree w := by
  classical
  calc
    _ = ∑ b ∈ active w, (2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ b ∈ active w, (w b).length := by
      apply Finset.sum_le_sum
      intro b hb
      exact balancedLocal_nonempty_two _ (h b) (Finset.mem_filter.mp hb).2
    _ ≤ degree w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- If the global degree has the minimal possible value for the active bases,
    every actual local factor has degree at most two. -/
theorem active_minimal_short (w:Word B C R) (hb:balanced w)
    (hd:degree w≤2*(active w).card) (b:B) : (w b).length≤2 := by
  classical
  by_cases hmem:b∈active w
  · have hrest : 2*((active w).erase b).card ≤ ∑ k ∈ (active w).erase b, (w k).length := by
      calc
        _ = ∑ k ∈ (active w).erase b, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun k hk => balancedLocal_nonempty_two _ (hb k)
          (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    have hadd : (w b).length + (∑ k ∈ (active w).erase b, (w k).length) ≤ degree w := by
      rw [Finset.add_sum_erase (active w) (fun k => (w k).length) hmem]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have hc : ((active w).erase b).card+1=(active w).card := Finset.card_erase_add_one hmem
    omega
  · have hnil : w b=[] := by simpa [active] using hmem
    simp [hnil]

theorem all_local_short_star_match (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:Word B C R) (hb:balanced w) (hd:degree w≤2*(active w).card) (a:B) :
    starMoment (sampled F) a w = independentMoment (sampled F) w := by
  exact star_all_local_invariant _ _ (fun b =>
    balancedLocal_short_invariant F h _ (hb b) (active_minimal_short w hb hd b)) a


theorem typeMoment_unbalanced (F : Bool→C→P→R→ℝ) (w:Word B C R) (h:¬balanced w)
    (types:B→Bool) : typeMoment (sampled F) types w = 0 := by
  classical
  unfold balanced balancedLocal at h
  push Not at h
  obtain ⟨b,c,hc⟩ := h
  rw [typeMoment_factor]
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (localMoment_odd_vanishes F (types b) c (w b) (Nat.not_even_iff_odd.mp hc))

theorem star_unbalanced (F : Bool→C→P→R→ℝ) (w:Word B C R) (h:¬balanced w)
    (a:B) : starMoment (sampled F) a w = 0 := by
  simp [starMoment, typeMoment_unbalanced F w h,avg]

theorem independent_unbalanced (F : Bool→C→P→R→ℝ) (w:Word B C R) (h:¬balanced w) :
    independentMoment (sampled F) w = 0 := by
  simp [independentMoment, typeMoment_unbalanced F w h,avg]

def chooseActive (w:Word B C R) (h:(active w).card=2) : B :=
  Classical.choose (Finset.card_pos.mp (by omega : 0<(active w).card))

theorem chooseActive_mem (w:Word B C R) (h:(active w).card=2) :
    chooseActive w h ∈ active w := Classical.choose_spec _

/-- Literal finite degree-six moment functional: two active bases use the
    MU-pair star; all other supports use the independent mixture. Odd words
    already vanish by the native sign-flip proof. -/
def canonical (F : Bool→C→P→R→ℝ) (w:Word B C R) : ℝ :=
  if h:(active w).card=2 then starMoment (sampled F) (chooseActive w h) w
  else independentMoment (sampled F) w

theorem canonical_unbalanced (F : Bool→C→P→R→ℝ) (w:Word B C R) (h:¬balanced w) :
    canonical F w=0 := by
  unfold canonical
  split
  · exact star_unbalanced F w h _
  · exact independent_unbalanced F w h

theorem canonical_degree_four (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:Word B C R) (hd:degree w≤4) :
    canonical F w = independentMoment (sampled F) w := by
  classical
  by_cases hb:balanced w
  · unfold canonical
    split
    next hc =>
      exact all_local_short_star_match F h w hb (by omega) _
    next _ => rfl
  · rw [canonical_unbalanced F w hb,independent_unbalanced F w hb]

theorem active_pair_rest_nil (w:Word B C R) (a b:B) (ha:a∈active w) (hb:b∈active w)
    (hab:a≠b) (hc:(active w).card=2) : ∀ k, k≠a → k≠b → w k=[] := by
  classical
  obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp hc
  have hax : a=x ∨ a=y := by simpa [hset] using ha
  have hbx : b=x ∨ b=y := by simpa [hset] using hb
  intro k hka hkb
  have hnot:k∉active w := by
    rcases hax with hax|hax <;> rcases hbx with hbx|hbx
    · exact (hab (hax.trans hbx.symm)).elim
    · simp [hset,← hax,← hbx,hka,hkb]
    · simp [hset,← hax,← hbx,hka,hkb]
    · exact (hab (hax.trans hbx.symm)).elim
  simpa [active] using hnot

/-- Fully quantified anchor moment matching through degree six. In particular
    the witness is a finite, correlated actual basis sampler, not a formal
    consistency assumption on higher order moments. -/
theorem canonical_degree_six_anchor (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:Word B C R) (hd:degree w≤6) (a:B) (ha:a∈active w) :
    canonical F w = starMoment (sampled F) a w := by
  classical
  by_cases hb:balanced w
  · unfold canonical
    split
    next hc =>
      let b := chooseActive w hc
      have hm:b∈active w := chooseActive_mem w hc
      by_cases hab:a=b
      · simp [b] at hab
        rw [hab]
      · exact (star_pair_symmetry _ _ a b hab (active_pair_rest_nil w a b ha hm hab hc)).symm
    next hc =>
      have hp:0<(active w).card := Finset.card_pos.mpr ⟨a,ha⟩
      by_cases h1:(active w).card=1
      · symm
        apply star_one_nonconstant _ w a a
        intro k hk
        have hn:k∉active w := fun hm => hk (Finset.card_le_one.mp (by omega) k hm a ha)
        have hnil : w k=[] := by simpa [active] using hn
        simp [invariantLocal,hnil,localMoment_nil]
      · exact (all_local_short_star_match F h w hb (by omega) a).symm
  · rw [canonical_unbalanced F w hb,star_unbalanced F w hb]


def wordMul (u v:Word B C R) : Word B C R := fun b => u b ++ v b

theorem eval_wordMul (A:Coordinate C R S) (types:B→Bool) (samples:B→S)
    (u v:Word B C R) :
    eval A types samples (wordMul u v) = eval A types samples u * eval A types samples v := by
  simp [eval,wordMul,localEval,List.map_append,List.prod_append,Finset.prod_mul_distrib]

theorem avg_sum {T I:Type*} [Fintype T] [Fintype I] (f:I→T→ℝ) :
    avg (fun t:T => ∑ i, f i t) = ∑ i, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

/-- The actual finite Gram form of a type-conditioned word mixture is the
    average of an honest square. -/
theorem typeMoment_gram {I:Type*} [Fintype I]
    (A:Coordinate C R S) (types:B→Bool) (w:I→Word B C R) (coef:I→ℝ) :
    (∑ i, ∑ j, coef i * coef j * typeMoment A types (wordMul (w i) (w j))) =
      avg (fun samples:B→S => (∑ i, coef i * eval A types samples (w i))^2) := by
  simp only [typeMoment, ← avg_const_mul, ← avg_sum,eval_wordMul,pow_two,Finset.sum_mul_sum]
  congr 1
  funext s
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem star_gram_nonneg {I:Type*} [Fintype I]
    (A:Coordinate C R S) (a:B) (w:I→Word B C R) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * starMoment A a (wordMul (w i) (w j)) := by
  simp only [starMoment, ← avg_const_mul, ← avg_sum]
  apply avg_nonneg
  intro t
  rw [typeMoment_gram]
  exact avg_nonneg _ (fun _ => sq_nonneg _)

theorem independent_gram_nonneg {I:Type*} [Fintype I]
    (A:Coordinate C R S) (w:I→Word B C R) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * independentMoment A (wordMul (w i) (w j)) := by
  simp only [independentMoment, ← avg_const_mul, ← avg_sum]
  apply avg_nonneg
  intro t
  rw [typeMoment_gram]
  exact avg_nonneg _ (fun _ => sq_nonneg _)

/-- The zero parity sector of the actual degree-three word Gram is positive:
    even degree at most three is at most two, so the independent fourth
    moments are the exact canonical moments. -/
theorem zero_sector_gram_nonneg {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:I→Word B C R) (hd:∀ i, degree (w i)≤3) (hb:∀ i, balanced (w i)) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * canonical F (wordMul (w i) (w j)) := by
  have htwo (i:I) : degree (w i)≤2 := by
    have he := degree_even _ (hb i)
    obtain ⟨k,hk⟩ := he
    have hi := hd i
    omega
  have hm (i j:I) : canonical F (wordMul (w i) (w j)) =
      independentMoment (sampled F) (wordMul (w i) (w j)) := by
    apply canonical_degree_four F h
    change degree (fun b => w i b ++ w j b) ≤ 4
    rw [degree_append]
    have hi := htwo i
    have hj := htwo j
    omega
  simp only [hm]
  exact independent_gram_nonneg _ _ _

/-- Any nonzero parity sector has an actual anchored Gram realization, using
    the charged column as anchor. No compatibility assumptions on moments
    beyond the explicitly proved finite star matching are needed. -/
theorem anchored_sector_gram_nonneg {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:I→Word B C R) (hd:∀ i, degree (w i)≤3) (a:B) (c:C)
    (hodd:∀ i, Odd (colCount c (w i a))) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * canonical F (wordMul (w i) (w j)) := by
  have hm (i j:I) : canonical F (wordMul (w i) (w j)) =
      starMoment (sampled F) a (wordMul (w i) (w j)) := by
    apply canonical_degree_six_anchor F h
    · change degree (fun b => w i b ++ w j b) ≤ 6
      rw [degree_append]
      have hi := hd i
      have hj := hd j
      omega
    · have hn : w i a ≠ [] := by
        intro hz
        have hi := hodd i
        simp [hz,colCount] at hi
      simp [active,wordMul,hn]
  simp only [hm]
  exact star_gram_nonneg _ _ _ _


abbrev Pattern (B C : Type*) := B→C→Bool

def pattern (w:Word B C R) : Pattern B C :=
  fun b c => decide (Odd (colCount c (w b)))

theorem pattern_zero_iff (w:Word B C R) : pattern w = (fun _ _ => false) ↔ balanced w := by
  constructor
  · intro hp b c
    have he := congrFun (congrFun hp b) c
    have hn : ¬Odd (colCount c (w b)) := by simpa [pattern] using he
    exact (Nat.not_odd_iff_even).mp hn
  · intro hb
    funext b c
    have he := hb b c
    simp [pattern,(Nat.not_odd_iff_even).mpr he]

theorem different_pattern_unbalanced (u v:Word B C R) (h:pattern u≠pattern v) :
    ¬balanced (wordMul u v) := by
  intro hb
  apply h
  funext b c
  have he := hb b c
  change Even (colCount c (u b ++ v b)) at he
  rw [colCount_append,Nat.even_iff] at he
  unfold pattern
  by_cases hu:Odd (colCount c (u b))
  · have hv : Odd (colCount c (v b)) := by
      rw [Nat.odd_iff] at hu ⊢
      omega
    simp [hu,hv]
  · have hv : ¬Odd (colCount c (v b)) := by
      rw [Nat.odd_iff] at hu ⊢
      omega
    simp [hu,hv]

theorem canonical_cross_sector_zero (F : Bool→C→P→R→ℝ)
    (u v:Word B C R) (h:pattern u≠pattern v) : canonical F (wordMul u v)=0 :=
  canonical_unbalanced F _ (different_pattern_unbalanced u v h)

def maskedCoef {I:Type*} (w:I→Word B C R) (p:Pattern B C) (coef:I→ℝ) (i:I) : ℝ :=
  if pattern (w i)=p then coef i else 0

theorem masked_sector_nonneg {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:I→Word B C R) (hd:∀ i, degree (w i)≤3) (coef:I→ℝ) (p:Pattern B C) :
    0≤∑ i, ∑ j, maskedCoef w p coef i * maskedCoef w p coef j *
          canonical F (wordMul (w i) (w j)) := by
  classical
  by_cases hex:∃ i, pattern (w i)=p
  · obtain ⟨i0,hi0⟩ := hex
    let w' : I→Word B C R := fun i => if pattern (w i)=p then w i else w i0
    have hpat (i:I) : pattern (w' i)=p := by
      unfold w'
      split <;> assumption
    have hdeg (i:I) : degree (w' i)≤3 := by
      unfold w'
      split <;> apply hd
    have hpos : 0≤∑ i, ∑ j, maskedCoef w p coef i * maskedCoef w p coef j *
          canonical F (wordMul (w' i) (w' j)) := by
      by_cases hp:p=(fun _ _ => false)
      · exact zero_sector_gram_nonneg F h w' hdeg
          (fun i => (pattern_zero_iff _).mp ((hpat i).trans hp)) _
      · have hex2:∃ b c, p b c=true := by
          by_contra hn
          apply hp
          funext b c
          cases hbc:p b c
          · rfl
          · exact (hn ⟨b,c,hbc⟩).elim
        obtain ⟨b,c,hbc⟩ := hex2
        refine anchored_sector_gram_nonneg F h w' hdeg b c ?_ _
        intro i
        have he := congrFun (congrFun (hpat i) b) c
        simpa [pattern,hbc] using he
    convert hpos using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi:pattern (w i)=p <;> by_cases hj:pattern (w j)=p <;>
      simp [maskedCoef,w',hi,hj]
  · have hn:∀ i, pattern (w i)≠p := fun i hi => hex ⟨i,hi⟩
    simp [maskedCoef,hn]

/-- Full degree-three Gram PSD for the actual finite canonical moment
    functional, by summing the exact column-parity blocks. -/
theorem canonical_gram_nonneg {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (w:I→Word B C R) (hd:∀ i, degree (w i)≤3) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * canonical F (wordMul (w i) (w j)) := by
  classical
  have hs (i j:I) : coef i * coef j * canonical F (wordMul (w i) (w j)) =
      ∑ p:Pattern B C, maskedCoef w p coef i * maskedCoef w p coef j *
        canonical F (wordMul (w i) (w j)) := by
    by_cases hp:pattern (w i)=pattern (w j)
    · rw [Finset.sum_eq_single (pattern (w i))]
      · simp [maskedCoef,hp]
      · intro p _ hne
        simp [maskedCoef,Ne.symm hne]
      · simp
    · simp [canonical_cross_sector_zero F _ _ hp]
  simp_rw [hs]
  have hswap :
      (∑ i:I, ∑ j:I, ∑ p:Pattern B C, maskedCoef w p coef i * maskedCoef w p coef j *
        canonical F (wordMul (w i) (w j))) =
      ∑ p:Pattern B C, ∑ i:I, ∑ j:I, maskedCoef w p coef i * maskedCoef w p coef j *
        canonical F (wordMul (w i) (w j)) := by
    calc
      _ = ∑ i:I, ∑ p:Pattern B C, ∑ j:I, maskedCoef w p coef i * maskedCoef w p coef j *
        canonical F (wordMul (w i) (w j)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  exact Finset.sum_nonneg fun p _ => masked_sector_nonneg F h w hd coef p


/-- Completeness of the actual phase-expanded finite real frame directly
    implies its two-type conditional real covariance. -/
theorem phase_frame_covariance (F : Bool→C→P→R→ℝ)
    (q:R→R→ℝ)
    (h : ∀ t r z, (∑ j:C, ∑ p:P, F t j p r * F t j p z)=q r z)
    (r z:R) :
    avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
      avg (fun j:C => avg fun p:P => F true j p r * F true j p z) := by
  unfold avg
  simp only [← Finset.sum_div,h]

/-- Exact word-linear evaluation against a root star; applies to every actual
    polynomial whose terms are either degree <=4 or rooted degree <=6.
    Literal quadratic/quartic constraints and LMI localizers have precisely
    this form when expanded in real coordinates. -/
theorem canonical_rooted_linear {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (a:B) (w:I→Word B C R) (coef:I→ℝ)
    (hm:∀ i, degree (w i)≤6 ∧ (a∈active (w i) ∨
        ∀ b, invariantLocal (sampled F) (w i b))) :
    (∑ i, coef i * canonical F (w i)) =
      avg (fun t:Bool => avg (fun s:B→BasisSample C P =>
        ∑ i, coef i * eval (sampled F) (starTypes a t) s (w i))) := by
  have hx (i:I) : canonical F (w i)=starMoment (sampled F) a (w i) := by
    rcases (hm i).2 with ha|hi
    · exact canonical_degree_six_anchor F h _ (hm i).1 a ha
    · unfold canonical
      split
      · rw [star_all_local_invariant _ _ hi,star_all_local_invariant _ _ hi]
      · exact (star_all_local_invariant _ _ hi _).symm
  simp only [hx,starMoment,typeMoment,← avg_const_mul,← avg_sum]

/-- Root-star transfer for any actual polynomial expansion with intrinsic
    degree-four or rooted degree-six monomials. Unrooted degree-four terms
    need not have type-invariant local moments (e.g. a single-basis quartic). -/
theorem canonical_rooted_degree_linear {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (a:B) (w:I→Word B C R) (coef:I→ℝ)
    (hm:∀ i, degree (w i)≤4 ∨ (degree (w i)≤6 ∧ a∈active (w i))) :
    (∑ i, coef i * canonical F (w i)) =
      avg (fun t:Bool => avg (fun s:B→BasisSample C P =>
        ∑ i, coef i * eval (sampled F) (starTypes a t) s (w i))) := by
  classical
  have hx (i:I) : canonical F (w i)=starMoment (sampled F) a (w i) := by
    rcases hm i with hd|⟨hd,ha⟩
    · rw [canonical_degree_four F h _ hd]
      by_cases hb:balanced (w i)
      · by_cases hs:(active (w i)).card≤1
        · by_cases hn:(active (w i)).Nonempty
          · obtain ⟨b,hbmem⟩ := hn
            symm
            apply star_one_nonconstant _ _ a b
            intro k hk
            have he:k∉active (w i) := fun hkm => hk (Finset.card_le_one.mp hs k hkm b hbmem)
            have hn2 : w i k=[] := by simpa [active] using he
            simp [invariantLocal,hn2,localMoment_nil]
          · have he:∀ k, w i k=[] := by
              intro k
              by_contra hk
              exact hn ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
            symm
            apply star_all_local_invariant
            intro k
            simp [invariantLocal,he k,localMoment_nil]
        · exact (all_local_short_star_match F h _ hb (by omega) a).symm
      · rw [independent_unbalanced F _ hb,star_unbalanced F _ hb]
    · exact canonical_degree_six_anchor F h _ hd a ha
  simp only [hx,starMoment,typeMoment,← avg_const_mul,← avg_sum]

theorem canonical_rooted_degree_nonneg {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (a:B) (w:I→Word B C R) (coef:I→ℝ)
    (hm:∀ i, degree (w i)≤4 ∨ (degree (w i)≤6 ∧ a∈active (w i)))
    (hpos:∀ (t:Bool) (s:B→BasisSample C P),
        0≤∑ i, coef i * eval (sampled F) (starTypes a t) s (w i)) :
    0≤∑ i, coef i * canonical F (w i) := by
  rw [canonical_rooted_degree_linear F h a w coef hm]
  exact avg_nonneg _ fun t => avg_nonneg _ (hpos t)

theorem canonical_rooted_degree_zero {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ)
    (h : ∀ r z, avg (fun j:C => avg fun p:P => F false j p r * F false j p z) =
                    avg (fun j:C => avg fun p:P => F true j p r * F true j p z))
    (a:B) (w:I→Word B C R) (coef:I→ℝ)
    (hm:∀ i, degree (w i)≤4 ∨ (degree (w i)≤6 ∧ a∈active (w i)))
    (hz:∀ (t:Bool) (s:B→BasisSample C P),
        (∑ i, coef i * eval (sampled F) (starTypes a t) s (w i))=0) :
    (∑ i, coef i * canonical F (w i))=0 := by
  rw [canonical_rooted_degree_linear F h a w coef hm]
  simp [hz,avg]


theorem canonical_empty (F : Bool→C→P→R→ℝ) :
    canonical F (fun _ : B => ([]:List (C×R))) = 1 := by
  have hc : (active (fun _ : B => ([]:List (C×R)))).card ≠ 2 := by simp [active]
  simp only [canonical,dif_neg hc,independent_factor,localMoment_nil,avg_one,Finset.prod_const_one]

/-- Main finite-frame positivity endpoint: the actual two phase-expanded
    orthonormal frame identities suffice, with no pseudoexpectation premise. -/
theorem canonical_gram_of_phase_frame {I:Type*} [Fintype I]
    (F : Bool→C→P→R→ℝ) (q:R→R→ℝ)
    (hf:∀ t r z, (∑ j:C, ∑ p:P, F t j p r * F t j p z)=q r z)
    (w:I→Word B C R) (hd:∀ i, degree (w i)≤3) (coef:I→ℝ) :
    0≤∑ i, ∑ j, coef i * coef j * canonical F (wordMul (w i) (w j)) :=
  canonical_gram_nonneg F (phase_frame_covariance F q hf) w hd coef

end Sampler

end D5.S3.Quantum.Measurement.Unbiased.VectorMUBStar
