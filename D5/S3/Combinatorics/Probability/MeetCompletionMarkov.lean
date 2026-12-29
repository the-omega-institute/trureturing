/- GID: D5/S3/Combinatorics/Probability/MeetCompletionMarkov
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/MeetCompletionMarkov
   mirror-E: none(waiver:sparse-categorical-observation-integer-fibres)
   anchors: []
   utility: none
   digest: Meet completion preserves arbitrary finite bipartite nonnegative integer marginal fibres under two actual controlled-meet channels; cyclic supports force unbounded move degree. -/
import D5.S3.Combinatorics.Probability.ControlledMeetObservation
import Mathlib.Tactic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false
open scoped BigOperators

namespace D5.S3.Combinatorics.Probability.MeetCompletionMarkov

open D5.S3.Combinatorics.Probability.ControlledMeetObservation

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def Allowed (E : U → V → Prop) (p : Option U × Option V) : Prop :=
  match p with
  | (some u,some v) => E u v
  | _ => True

def flatMeet {T : Type*} [DecidableEq T] (a b : Option T) : Option T :=
  if a = b then a else none

theorem allowed_meet (E : U → V → Prop) (p q : Option U × Option V)
    (hp : Allowed E p) (hq : Allowed E q) :
    Allowed E (flatMeet p.1 q.1, flatMeet p.2 q.2) := by
  by_cases h₁ : p.1=q.1 <;> by_cases h₂ : p.2=q.2
  · simpa [flatMeet,h₁,h₂] using hq
  · simp [flatMeet,h₁,h₂,Allowed]
  · simp [flatMeet,h₁,h₂,Allowed]
  · simp [flatMeet,h₁,h₂,Allowed]

noncomputable def atom {T : Type*} [DecidableEq T] (a : Option T) : Finset T :=
  match a with
  | none => ∅
  | some t => {t}

theorem atom_injective {T : Type*} [DecidableEq T] :
    Function.Injective (atom : Option T → Finset T) := by
  intro a b h
  cases a <;> cases b <;> simp_all [atom]

theorem atom_meet {T : Type*} [DecidableEq T] (a b : Option T) :
    atom (flatMeet a b) = atom a ∩ atom b := by
  by_cases h : a=b
  · simp [flatMeet,h]
  · cases a <;> cases b <;> simp_all [flatMeet,atom]

def row (w : Option U × Option V → ℕ) (u : Option U) : ℕ :=
  ∑ v : Option V, w (u,v)

def col (w : Option U × Option V → ℕ) (v : Option V) : ℕ :=
  ∑ u : Option U, w (u,v)

noncomputable def rowLabel (p : Option U × Option V) : Finset (Option U) := {p.1}
noncomputable def colLabel (p : Option U × Option V) : Finset (Option V) := {p.2}

noncomputable def asReal (w : Option U × Option V → ℕ) (p : Option U × Option V) : ℝ :=
  w p

theorem push_row (w : Option U × Option V → ℕ) (u : Option U) :
    push rowLabel (asReal w) {u} = (row w u : ℝ) := by
  classical
  unfold push rowLabel asReal row
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_comm]

theorem push_col (w : Option U × Option V → ℕ) (v : Option V) :
    push colLabel (asReal w) {v} = (col w v : ℝ) := by
  classical
  unfold push colLabel asReal col
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_comm]

theorem row_observation_iff (w z : Option U × Option V → ℕ) (k : ℕ) (hk : 0<k) :
    observation rowLabel (asReal w) k = observation rowLabel (asReal z) k ↔
    ∀ u, row w u = row z u := by
  classical
  rw [actual_observation_eq_iff_push _ (asReal w) (asReal z) (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) k hk]
  constructor
  · intro h u
    have hh := congrFun h {u}
    rw [push_row,push_row] at hh
    exact_mod_cast hh
  · intro h
    funext B
    by_cases hb : ∃ u, ({u} : Finset (Option U)) = B
    · obtain ⟨u,rfl⟩ := hb
      simp [push_row,h]
    · have hn (p : Option U × Option V) : rowLabel p ≠ B := fun e => hb ⟨p.1,e⟩
      simp [push,hn]

theorem col_observation_iff (w z : Option U × Option V → ℕ) (k : ℕ) (hk : 0<k) :
    observation colLabel (asReal w) k = observation colLabel (asReal z) k ↔
    ∀ v, col w v = col z v := by
  classical
  rw [actual_observation_eq_iff_push _ (asReal w) (asReal z) (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) k hk]
  constructor
  · intro h v
    have hh := congrFun h {v}
    rw [push_col,push_col] at hh
    exact_mod_cast hh
  · intro h
    funext B
    by_cases hb : ∃ v, ({v} : Finset (Option V)) = B
    · obtain ⟨v,rfl⟩ := hb
      simp [push_col,h]
    · have hn (p : Option U × Option V) : colLabel p ≠ B := fun e => hb ⟨p.2,e⟩
      simp [push,hn]

def extend (x : U × V → ℕ) : Option U × Option V → ℕ
  | (some u,some v) => x (u,v)
  | _ => 0

def restrict (w : Option U × Option V → ℕ) : U × V → ℕ :=
  fun p => w (some p.1,some p.2)

theorem restrict_extend (x : U × V → ℕ) : restrict (extend x) = x := by
  funext p; cases p; rfl

theorem bottom_zero (w : Option U × Option V → ℕ) (hr : row w none = 0)
    (hc : col w none = 0) :
    ∀ p, p.1=none ∨ p.2=none → w p=0 := by
  rintro ⟨u,v⟩ (h|h)
  · change u = none at h
    subst u
    exact Nat.eq_zero_of_le_zero (by
      rw [← hr]
      exact Finset.single_le_sum (f := fun t : Option V => w (none,t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
  · change v = none at h
    subst v
    exact Nat.eq_zero_of_le_zero (by
      rw [← hc]
      exact Finset.single_le_sum (f := fun t : Option U => w (t,none))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))

theorem extend_restrict_of_bottom (w : Option U × Option V → ℕ)
    (hr : row w none = 0) (hc : col w none = 0) :
    extend (restrict w) = w := by
  funext p
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> simp [extend,restrict,bottom_zero w hr hc]

theorem original_rows (x : U × V → ℕ) (u : U) :
    row (extend x) (some u) = ∑ v : V, x (u,v) := by
  classical
  simp [row,extend,Fintype.sum_option]

theorem original_cols (x : U × V → ℕ) (v : V) :
    col (extend x) (some v) = ∑ u : U, x (u,v) := by
  classical
  simp [col,extend,Fintype.sum_option]

theorem actual_original_fibre (x : U × V → ℕ) (w : Option U × Option V → ℕ)
    (k : ℕ) (hk : 0<k) :
    (observation rowLabel (asReal w) k = observation rowLabel (asReal (extend x)) k ∧
     observation colLabel (asReal w) k = observation colLabel (asReal (extend x)) k) ↔
    ∃ z : U × V → ℕ, w = extend z ∧
      (∀ u, (∑ v : V, z (u,v)) = ∑ v : V, x (u,v)) ∧
      (∀ v, (∑ u : U, z (u,v)) = ∑ u : U, x (u,v)) := by
  rw [row_observation_iff _ _ _ hk,col_observation_iff _ _ _ hk]
  constructor
  · rintro ⟨hr,hc⟩
    have h1 : row w none = 0 := by simpa [row,extend] using hr none
    have h2 : col w none = 0 := by simpa [col,extend] using hc none
    have he := extend_restrict_of_bottom w h1 h2
    refine ⟨restrict w,he.symm,?_,?_⟩
    · intro u
      have hh := hr (some u)
      rw [← he,original_rows,original_rows] at hh
      exact hh
    · intro v
      have hh := hc (some v)
      rw [← he,original_cols,original_cols] at hh
      exact hh
  · rintro ⟨z,rfl,hr,hc⟩
    constructor
    · intro u
      cases u with
      | none => simp [row,extend]
      | some u => simpa only [original_rows] using hr u
    · intro v
      cases v with
      | none => simp [col,extend]
      | some v => simpa only [original_cols] using hc v

def Supported (E : U → V → Prop) (w : Option U × Option V → ℕ) : Prop :=
  ∀ p, ¬ Allowed E p → w p = 0

def OriginalSupported (E : U → V → Prop) (x : U × V → ℕ) : Prop :=
  ∀ u v, ¬ E u v → x (u,v) = 0

theorem supported_extend_iff (E : U → V → Prop) (x : U × V → ℕ) :
    Supported E (extend x) ↔ OriginalSupported E x := by
  constructor
  · intro h u v hn
    exact h (some u,some v) hn
  · intro h p hn
    rcases p with ⟨u,v⟩
    cases u <;> cases v <;> simp_all [Allowed,extend]
    exact h _ _ hn

theorem actual_graph_fibre (E : U → V → Prop) (x : U × V → ℕ)
    (w : Option U × Option V → ℕ) (k : ℕ) (hk : 0<k) :
    (Supported E w ∧
     observation rowLabel (asReal w) k = observation rowLabel (asReal (extend x)) k ∧
     observation colLabel (asReal w) k = observation colLabel (asReal (extend x)) k) ↔
    ∃ z : U × V → ℕ, OriginalSupported E z ∧ w = extend z ∧
      (∀ u, (∑ v : V, z (u,v)) = ∑ v : V, x (u,v)) ∧
      (∀ v, (∑ u : U, z (u,v)) = ∑ u : U, x (u,v)) := by
  rw [actual_original_fibre _ _ _ hk]
  constructor
  · rintro ⟨hs,z,rfl,hr,hc⟩
    exact ⟨z,(supported_extend_iff _ _).mp hs,rfl,hr,hc⟩
  · rintro ⟨z,hs,rfl,hr,hc⟩
    exact ⟨(supported_extend_iff _ _).mpr hs,z,rfl,hr,hc⟩


section SingleCycle
open Function
variable {T : Type*} [Fintype T] [DecidableEq T]

def CycleSupport (σ : Equiv.Perm T) (u v : T) : Prop := v=u ∨ v=σ u

def diagTable (u v : T) : ℕ := if v=u then 1 else 0
def shiftTable (σ : Equiv.Perm T) (u v : T) : ℕ := if v=σ u then 1 else 0

private theorem sum_two {W : Type*} [Fintype W] [DecidableEq W]
    (f : W → ℕ) (a b : W) (hne : a≠b)
    (hs : ∀ t, t≠a → t≠b → f t=0) :
    ∑ t : W, f t = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset W))]
  · simp [hne]
  · intro t _ ht
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    exact hs t ht.1 ht.2

theorem cycle_fibre_exact (σ : Equiv.Perm T) (hn : ∀ u, σ u ≠ u)
    (ht : ∀ u v, ∃ k : ℕ, (σ^[k]) u=v) (x : T × T → ℕ)
    (hs : OriginalSupported (CycleSupport σ) x)
    (hr : ∀ u, (∑ v : T, x (u,v)) = 1)
    (hc : ∀ v, (∑ u : T, x (u,v)) = 1) :
    x = (fun p => diagTable p.1 p.2) ∨ x = (fun p => shiftTable σ p.1 p.2) := by
  classical
  have hrow (u : T) : x (u,u) + x (u,σ u) = 1 := by
    rw [← sum_two (fun v => x (u,v)) u (σ u) (Ne.symm (hn u))]
    · exact hr u
    · intro v h1 h2
      exact hs u v (by simp [CycleSupport,h1,h2])
  have hcol (u : T) : x (σ u,σ u) + x (u,σ u) = 1 := by
    rw [← sum_two (fun v => x (v,σ u)) (σ u) u (hn u)]
    · exact hc (σ u)
    · intro v h1 h2
      apply hs v (σ u)
      simp [CycleSupport,Ne.symm h1,σ.injective.ne (Ne.symm h2)]
  have he (u : T) : x (σ u,σ u) = x (u,u) := by
    have hr' := hrow u
    have hc' := hcol u
    omega
  by_cases hT : Nonempty T
  · let a : T := Classical.choice hT
    have hconstant (u : T) : x (u,u) = x (a,a) := by
      obtain ⟨k,hk⟩ := ht a u
      have hi (j : ℕ) : x ((σ^[j]) a,(σ^[j]) a) = x (a,a) := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply',he,ih]
      rw [← hk]
      exact hi k
    have ha := hrow a
    have hcases : x (a,a)=0 ∨ x (a,a)=1 := by omega
    rcases hcases with h0|h1
    · right
      funext p
      rcases p with ⟨u,v⟩
      by_cases hv : v=σ u
      · subst v
        have h := hrow u
        rw [hconstant,h0] at h
        simpa [shiftTable] using h
      · have hz : x (u,v)=0 := by
          by_cases hu : v=u
          · subst v
            rw [hconstant,h0]
          · exact hs u v (by simp [CycleSupport,hu,hv])
        simp [shiftTable,hv,hz]
    · left
      funext p
      rcases p with ⟨u,v⟩
      by_cases hv : v=u
      · subst v
        simpa [diagTable,hconstant] using h1
      · have hz : x (u,v)=0 := by
          by_cases hu : v=σ u
          · subst v
            have h := hrow u
            rw [hconstant,h1] at h
            omega
          · exact hs u v (by simp [CycleSupport,hv,hu])
        simp [diagTable,hv,hz]
  · left
    funext p
    exact (hT ⟨p.1⟩).elim

theorem cycle_tables_distinct (σ : Equiv.Perm T) (hn : ∀ u, σ u≠u) (a : T) :
    (fun p : T × T => diagTable p.1 p.2) ≠ (fun p : T × T => shiftTable σ p.1 p.2) := by
  intro h
  have hh := congrFun h (a,a)
  simp [diagTable,shiftTable,Ne.symm (hn a)] at hh

theorem actual_cycle_fibre (σ : Equiv.Perm T) (hn : ∀ u, σ u≠u)
    (ht : ∀ u v, ∃ j : ℕ, (σ^[j]) u=v)
    (w : Option T × Option T → ℕ) (k : ℕ) (hk : 0<k) :
    (Supported (CycleSupport σ) w ∧
     observation rowLabel (asReal w) k = observation rowLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k ∧
     observation colLabel (asReal w) k = observation colLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k) ↔
    w = extend (fun p => diagTable p.1 p.2) ∨
      w = extend (fun p => shiftTable σ p.1 p.2) := by
  rw [actual_graph_fibre _ _ _ _ hk]
  have hdrow (u : T) : (∑ v : T, diagTable u v) = 1 := by simp [diagTable]
  have hdcol (v : T) : (∑ u : T, diagTable u v) = 1 := by simp [diagTable,eq_comm]
  constructor
  · rintro ⟨z,hs,rfl,hr,hc⟩
    rcases cycle_fibre_exact σ hn ht z hs (fun u => (hr u).trans (hdrow u))
        (fun v => (hc v).trans (hdcol v)) with h|h
    · exact Or.inl (congrArg extend h)
    · exact Or.inr (congrArg extend h)
  · rintro (rfl|rfl)
    · refine ⟨_,?_,rfl,fun _ => rfl,fun _ => rfl⟩
      intro u v h
      have hv : v≠u := fun e => h (Or.inl e)
      simp [diagTable,hv]
    · refine ⟨_,?_,rfl,?_,?_⟩
      · intro u v h
        have hv : v≠σ u := fun e => h (Or.inr e)
        simp [shiftTable,hv]
      · intro u
        simp [shiftTable,hdrow]
      · intro v
        have hh : ∀ u : T, v=σ u ↔ u=σ.symm v := by
          intro u
          constructor
          · intro h
            apply σ.injective
            simpa using h.symm
          · rintro rfl
            simp
        simp [shiftTable,hh,hdcol]


/-- Positive mass of the integer change from one nonnegative table to another. -/
def changeDegree {A : Type*} [Fintype A] (x y : A → ℕ) : ℕ :=
  ∑ a : A, (x a - y a)

theorem cycle_move_degrees (σ : Equiv.Perm T) (hn : ∀ u, σ u≠u) :
    changeDegree (extend (fun p => diagTable p.1 p.2))
      (extend (fun p => shiftTable σ p.1 p.2)) = Fintype.card T ∧
    changeDegree (extend (fun p => shiftTable σ p.1 p.2))
      (extend (fun p => diagTable p.1 p.2)) = Fintype.card T := by
  classical
  have hdis (p : Option T × Option T) :
      (extend (fun p => diagTable p.1 p.2) p -
        extend (fun p => shiftTable σ p.1 p.2) p) = extend (fun p => diagTable p.1 p.2) p ∧
      (extend (fun p => shiftTable σ p.1 p.2) p -
        extend (fun p => diagTable p.1 p.2) p) = extend (fun p => shiftTable σ p.1 p.2) p := by
    rcases p with ⟨u,v⟩
    cases u <;> cases v <;> simp only [extend,zero_sub,sub_zero,true_and]
    rename_i u v
    by_cases h : v=u
    · subst v
      simp [diagTable,shiftTable,Ne.symm (hn u)]
    · simp [diagTable,shiftTable,h]
  have hD : (∑ p : Option T × Option T, extend (fun p => diagTable p.1 p.2) p) =
      Fintype.card T := by
    rw [Fintype.sum_prod_type,Fintype.sum_option]
    simp [extend,Fintype.sum_option,diagTable]
  have hS : (∑ p : Option T × Option T, extend (fun p => shiftTable σ p.1 p.2) p) =
      Fintype.card T := by
    rw [Fintype.sum_prod_type,Fintype.sum_option]
    simp [extend,Fintype.sum_option,shiftTable]
  constructor
  · unfold changeDegree
    simp_rw [(hdis _).1]
    exact hD
  · unfold changeDegree
    simp_rw [(hdis _).2]
    exact hS

/-- Any distinct step staying in the actual two-point observation fibre has
both positive and negative degree exactly the cycle size. -/
theorem actual_cycle_indispensable (σ : Equiv.Perm T) (hn : ∀ u, σ u≠u)
    (ht : ∀ u v, ∃ j : ℕ, (σ^[j]) u=v)
    (w z : Option T × Option T → ℕ) (k : ℕ) (hk : 0<k)
    (hw : Supported (CycleSupport σ) w ∧
     observation rowLabel (asReal w) k = observation rowLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k ∧
     observation colLabel (asReal w) k = observation colLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k)
    (hz : Supported (CycleSupport σ) z ∧
     observation rowLabel (asReal z) k = observation rowLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k ∧
     observation colLabel (asReal z) k = observation colLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k)
    (hne : w≠z) :
    changeDegree w z = Fintype.card T ∧ changeDegree z w = Fintype.card T := by
  rcases (actual_cycle_fibre σ hn ht w k hk).mp hw with rfl|rfl <;>
    rcases (actual_cycle_fibre σ hn ht z k hk).mp hz with rfl|rfl
  · exact (hne rfl).elim
  · exact cycle_move_degrees σ hn
  · exact (cycle_move_degrees σ hn).symm
  · exact (hne rfl).elim

#print axioms actual_cycle_indispensable

#print axioms actual_cycle_fibre

end SingleCycle

def rotate (n : ℕ) : Equiv.Perm (ZMod (n+2)) where
  toFun u := u+1
  invFun u := u-1
  left_inv := by intro u; simp
  right_inv := by intro u; simp

theorem rotate_ne (n : ℕ) (u : ZMod (n+2)) : rotate n u ≠ u := by
  intro h
  have h' : (1 : ZMod (n+2))=0 := add_left_cancel (show u+1=u+0 by simpa [rotate] using h)
  have hh := congrArg ZMod.val h'
  change ((1 : ℕ) : ZMod (n+2)).val = ((0 : ℕ) : ZMod (n+2)).val at hh
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : 1<n+2),Nat.zero_mod] at hh
  omega

theorem rotate_transitive (n : ℕ) (u v : ZMod (n+2)) :
    ∃ j : ℕ, ((rotate n)^[j]) u = v := by
  have h (j : ℕ) : ((rotate n)^[j]) u = u + (j : ZMod (n+2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [rotate,Nat.cast_succ,add_assoc]
  refine ⟨(v-u).val,?_⟩
  rw [h,ZMod.natCast_zmod_val]
  abel

/-- Two separate actual categorical observation channels have nonnegative
integer two-point fibres with unavoidable move degree n+2, for every n. -/
theorem rotate_actual_cycle_indispensable (n : ℕ)
    (w z : Option (ZMod (n+2)) × Option (ZMod (n+2)) → ℕ) (k : ℕ) (hk : 0<k)
    (hw : Supported (CycleSupport (rotate n)) w ∧
     observation rowLabel (asReal w) k = observation rowLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k ∧
     observation colLabel (asReal w) k = observation colLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k)
    (hz : Supported (CycleSupport (rotate n)) z ∧
     observation rowLabel (asReal z) k = observation rowLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k ∧
     observation colLabel (asReal z) k = observation colLabel
       (asReal (extend (fun p => diagTable p.1 p.2))) k)
    (hne : w≠z) :
    changeDegree w z = n+2 ∧ changeDegree z w = n+2 := by
  simpa only [ZMod.card] using
    actual_cycle_indispensable (rotate n) (rotate_ne n) (rotate_transitive n) w z k hk hw hz hne

#print axioms rotate_actual_cycle_indispensable
#print axioms rotate_transitive



#print axioms actual_graph_fibre
#print axioms atom_meet

end D5.S3.Combinatorics.Probability.MeetCompletionMarkov
