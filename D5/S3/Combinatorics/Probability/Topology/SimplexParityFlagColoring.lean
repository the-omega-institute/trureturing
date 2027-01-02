/- GID: D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual simplex-boundary flag conflict coloring via parity-corrected cyclic permutation orbits. -/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open Finset Equiv
namespace D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

def initial (k : ℕ) : Finset (Fin (n+2)) := univ.filter fun i=>i.val<k

def shiftSet (s : Finset (Fin (n+2))) (a : Fin (n+2)) : Finset (Fin (n+2)) :=
  s.image (fun i=>i+a)

def leftBoundary (s : Finset (Fin (n+2))) : Finset (Fin (n+2)) :=
  s.filter fun i=>i-1∉s

theorem mem_shiftSet (s : Finset (Fin (n+2))) (a i : Fin (n+2)) :
    i∈shiftSet s a ↔ i-a∈s := by
  simp only [shiftSet,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    rw [←he,add_sub_cancel_right]
    exact hj
  · intro h
    exact ⟨i-a,h,sub_add_cancel _ _⟩

theorem boundary_shiftSet (s : Finset (Fin (n+2))) (a : Fin (n+2)) :
    leftBoundary (shiftSet s a)=shiftSet (leftBoundary s) a := by
  ext i
  simp only [leftBoundary,Finset.mem_filter,mem_shiftSet]
  have he : i-1-a=i-a-1 := by abel
  rw [he]

theorem boundary_initial (k : ℕ) (hk : 0<k) (hk' : k<n+2) :
    leftBoundary (initial (n:=n) k)={0} := by
  ext i
  simp only [leftBoundary,initial,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton]
  by_cases hi : i=0
  · subst i
    have he : ((0 : Fin (n+2))-1).val=n+1 := by
      simp
    rw [he]
    simp
    omega
  · rw [Fin.val_sub_one_of_ne_zero hi]
    have hv : i.val≠0 := fun h=>hi (Fin.ext h)
    omega

theorem shifted_interval_injective (k : ℕ) (hk : 0<k) (hk' : k<n+2) :
    Function.Injective (shiftSet (initial (n:=n) k)) := by
  intro a b h
  have hb:=congrArg leftBoundary h
  rw [boundary_shiftSet,boundary_shiftSet,boundary_initial k hk hk'] at hb
  simpa [shiftSet] using hb

section CorrectedShapes
variable {m : ℕ}

private theorem small_val (k : ℕ) (hk : k<m+6) : (Fin.ofNat (m+6) k).val=k := by
  exact Nat.mod_eq_of_lt hk

private theorem two_ne_zero : (2 : Fin (m+6))≠0 := by
  intro h
  have hv:=congrArg Fin.val h
  change 2 % (m+6)=0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem four_ne_zero : (4 : Fin (m+6))≠0 := by
  intro h
  have hv:=congrArg Fin.val h
  change 4 % (m+6)=0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem small_pred (k : ℕ) (hk : 0<k) (hk' : k<m+6) :
    ((Fin.ofNat (m+6) k)-1).val=k-1 := by
  have hne : (Fin.ofNat (m+6) k)≠0 := by
    intro he
    have hv:=congrArg Fin.val he
    rw [small_val k hk',Fin.val_zero] at hv
    omega
  rw [Fin.val_sub_one_of_ne_zero hne,small_val k hk']

private theorem small_ne (a b : ℕ) (ha : a<m+6) (hb : b<m+6) (hne : a≠b) :
    Fin.ofNat (m+6) a≠Fin.ofNat (m+6) b := by
  intro h
  apply hne
  have hv:=congrArg Fin.val h
  rwa [small_val a ha,small_val b hb] at hv

def skippedPair : Finset (Fin (m+6)) := {0,2}
def skippedFour : Finset (Fin (m+6)) := {0,1,2,4}

theorem skippedPair_boundary :
    leftBoundary (n:=m+4) (skippedPair (m:=m))=skippedPair := by
  ext i
  simp only [leftBoundary,skippedPair,Finset.mem_filter,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    rcases h with rfl|rfl
    · intro h0
      rcases h0 with h0|h0
      · have hv:=congrArg Fin.val h0
        simp at hv
      · have hv:=congrArg Fin.val h0
        change ((0 : Fin (m+6))-1).val=2 % (m+6) at hv
        have he : ((0 : Fin (m+6))-1).val=m+5 := by simp
        rw [he,Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · intro h2
      have hp : ((2 : Fin (m+6))-1).val=1 := small_pred 2 (by omega) (by omega)
      rcases h2 with h2|h2
      · have hv:=congrArg Fin.val h2
        change _=0 at hv
        omega
      · have hv:=congrArg Fin.val h2
        change _=2 % (m+6) at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega

theorem skippedFour_boundary :
    leftBoundary (n:=m+4) (skippedFour (m:=m))={0,4} := by
  ext i
  simp only [leftBoundary,skippedFour,Finset.mem_filter,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exfalso
      apply hn
      exact Or.inl (by simp)
    · exfalso
      apply hn
      exact Or.inr (Or.inl (by
        apply Fin.ext
        exact (small_pred 2 (by omega) (by omega)).trans (small_val 1 (by omega)).symm))
    · exact Or.inr rfl
  · intro h
    rcases h with rfl|rfl
    · refine ⟨Or.inl rfl,?_⟩
      intro h0
      have he : ((0 : Fin (m+6))-1).val=m+5 := by simp
      rcases h0 with h0|h0|h0|h0
      all_goals
        have hv:=congrArg Fin.val h0
        rw [he] at hv
        simp only [show (0 : Fin (m+6)).val=0 from rfl,
          show (1 : Fin (m+6)).val=1 from small_val 1 (by omega),
          show (2 : Fin (m+6)).val=2 from small_val 2 (by omega),
          show (4 : Fin (m+6)).val=4 from small_val 4 (by omega)] at hv
        omega
    · refine ⟨Or.inr (Or.inr (Or.inr rfl)),?_⟩
      intro h4
      have he : ((4 : Fin (m+6))-1).val=3 := small_pred 4 (by omega) (by omega)
      rcases h4 with h4|h4|h4|h4
      all_goals
        have hv:=congrArg Fin.val h4
        rw [he] at hv
        simp only [show (0 : Fin (m+6)).val=0 from rfl,
          show (1 : Fin (m+6)).val=1 from small_val 1 (by omega),
          show (2 : Fin (m+6)).val=2 from small_val 2 (by omega),
          show (4 : Fin (m+6)).val=4 from small_val 4 (by omega)] at hv
        omega

theorem shifted_skippedPair_not_interval (a b : Fin (m+6)) (k : ℕ)
    (hk : 0<k) (hk' : k<m+6) :
    shiftSet (n:=m+4) skippedPair a≠shiftSet (initial k) b := by
  intro h
  have h' := congrArg leftBoundary h
  rw [boundary_shiftSet,boundary_shiftSet,skippedPair_boundary,
      boundary_initial k hk hk'] at h'
  have hc := congrArg Finset.card h'
  simp [shiftSet,skippedPair] at hc
  have hne : a≠2+a := fun h=>two_ne_zero (add_right_cancel (show 2+a=0+a by simpa using h.symm))
  rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton] at hc
  omega

theorem shifted_skippedFour_not_interval (a b : Fin (m+6)) (k : ℕ)
    (hk : 0<k) (hk' : k<m+6) :
    shiftSet (n:=m+4) skippedFour a≠shiftSet (initial k) b := by
  intro h
  have h' := congrArg leftBoundary h
  rw [boundary_shiftSet,boundary_shiftSet,skippedFour_boundary,
      boundary_initial k hk hk'] at h'
  have hc := congrArg Finset.card h'
  simp [shiftSet] at hc
  have hne : a≠4+a := fun h=>four_ne_zero (add_right_cancel (show 4+a=0+a by simpa using h.symm))
  rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton] at hc
  omega

theorem shifted_skippedPair_injective :
    Function.Injective (shiftSet (n:=m+4) skippedPair) := by
  intro a b h
  have ha : a∈shiftSet (n:=m+4) skippedPair b := by
    rw [←h,mem_shiftSet]
    simp [skippedPair]
  have hb : b∈shiftSet (n:=m+4) skippedPair a := by
    rw [h,mem_shiftSet]
    simp [skippedPair]
  rw [mem_shiftSet] at ha hb
  simp only [skippedPair,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha
  · exact sub_eq_zero.mp ha
  · rcases hb with hb|hb
    · exact (sub_eq_zero.mp hb).symm
    · have hz : (2 : Fin (m+6))+2=0 := by
        calc
        _ = (a-b)+(b-a) := by rw [ha,hb]
        _ = 0 := by abel
      have hv:=congrArg Fin.val hz
      have hval : ((2 : Fin (m+6))+2).val=4 := by
        change (2 % (m+6)+2 % (m+6)) % (m+6)=4
        have h2 : 2 % (m+6)=2 := Nat.mod_eq_of_lt (by omega)
        rw [h2,Nat.mod_eq_of_lt (by omega)]
      rw [hval] at hv
      change 4=0 at hv
      omega

end CorrectedShapes

section PermutationPrefixes
open Equiv.Perm

def permPrefix (p : Perm (Fin (n+2))) (k : ℕ) : Finset (Fin (n+2)) :=
  (initial k).image p

def rotate (p : Perm (Fin (n+2))) (a : Fin (n+2)) : Perm (Fin (n+2)) :=
  p * Equiv.addRight a

theorem rotate_apply (p : Perm (Fin (n+2))) (a i : Fin (n+2)) :
    rotate p a i=p (i+a) := rfl

theorem permPrefix_rotate (p : Perm (Fin (n+2))) (a : Fin (n+2)) (k : ℕ) :
    permPrefix (rotate p a) k=(shiftSet (initial k) a).image p := by
  unfold permPrefix shiftSet
  rw [Finset.image_image]
  rfl

theorem rotation_prefix_separation (p : Perm (Fin (n+2))) (a b : Fin (n+2))
    (hab : a≠b) (k : ℕ) (hk : 0<k) (hk' : k<n+2) :
    permPrefix (rotate p a) k≠permPrefix (rotate p b) k := by
  intro h
  rw [permPrefix_rotate,permPrefix_rotate] at h
  exact hab (shifted_interval_injective k hk hk' (Finset.image_injective p.injective h))

def canonical (p : Perm (Fin (n+2))) : Perm (Fin (n+2)) :=
  rotate p (p.symm 0)

theorem canonical_first (p : Perm (Fin (n+2))) : canonical p 0=0 := by
  simp [canonical,rotate_apply]

theorem canonical_rotate (p : Perm (Fin (n+2))) (a : Fin (n+2)) :
    canonical (rotate p a)=canonical p := by
  have hs : (rotate p a).symm 0=p.symm 0-a := by
    apply (rotate p a).injective
    simp [rotate_apply,sub_add_cancel]
  ext i
  simp [canonical,rotate_apply,hs]
  congr 1
  abel

theorem rotate_canonical (p : Perm (Fin (n+2))) :
    rotate (canonical p) (-(p.symm 0))=p := by
  ext i
  simp [canonical,rotate_apply,add_assoc]

theorem rotate_sign_step (p : Perm (Fin (n+2))) (a : Fin (n+2))
    (h : Even (n+2)) :
    sign (rotate p (a+1))= -(sign (rotate p a)) := by
  have he : rotate p (a+1)=rotate p a * finRotate (n+2) := by
    ext i
    simp [rotate_apply,Perm.mul_apply,finRotate_apply]
    congr 1
    abel
  have ho : Odd (n+2-1) := by
    obtain ⟨m,hm⟩:=h
    exact ⟨m-1,by omega⟩
  rw [he,Perm.sign_mul,sign_finRotate,ho.neg_one_pow]
  simp

theorem mem_image_swap {I : Type*} [DecidableEq I] (s : Finset I) (a b x : I) :
    x∈s.image (Equiv.swap a b) ↔ Equiv.swap a b x∈s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [Equiv.swap_apply_self] using hy
  · intro hx
    exact ⟨Equiv.swap a b x,hx,Equiv.swap_apply_self a b x⟩

theorem swap_initial_away (a b : Fin (n+2)) (hab : a.val+1=b.val)
    (k : ℕ) (hk : k≠b.val) :
    (initial k).image (Equiv.swap a b)=initial k := by
  ext x
  rw [mem_image_swap]
  simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hxa : x=a
  · subst x
    rw [Equiv.swap_apply_left]
    omega
  · by_cases hxb : x=b
    · subst x
      rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

end PermutationPrefixes

section LiteralCorrection
open Equiv.Perm
variable {m : ℕ}

def special (p : Perm (Fin (m+6))) : Prop := p 1=0 ∨ p 2=0

local instance (p : Perm (Fin (m+6))) : Decidable (special p) := by
  unfold special
  infer_instance

def correct (p : Perm (Fin (m+6))) : Perm (Fin (m+6)) :=
  if special p then p * Equiv.swap 3 4 else p * Equiv.swap 1 2

theorem special_inverse (p : Perm (Fin (m+6))) :
    special p ↔ p.symm 0=1 ∨ p.symm 0=2 := by
  unfold special
  constructor
  · rintro (h|h)
    · exact Or.inl (p.injective (by simpa using h.symm))
    · exact Or.inr (p.injective (by simpa using h.symm))
  · rintro (h|h)
    · exact Or.inl (by rw [←h]; simp)
    · exact Or.inr (by rw [←h]; simp)

theorem correct_inverse_zero (p : Perm (Fin (m+6))) :
    (correct p).symm 0=p.symm 0 := by
  apply (correct p).injective
  simp only [Equiv.apply_symm_apply]
  unfold correct
  split_ifs with h
  · rw [special_inverse] at h
    rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne]
    · simp
    · rcases h with h|h
      · rw [h]; exact small_ne 1 3 (by omega) (by omega) (by omega)
      · rw [h]; exact small_ne 2 3 (by omega) (by omega) (by omega)
    · rcases h with h|h
      · rw [h]; exact small_ne 1 4 (by omega) (by omega) (by omega)
      · rw [h]; exact small_ne 2 4 (by omega) (by omega) (by omega)
  · rw [special_inverse] at h
    rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (fun h1=>h (Or.inl h1))
      (fun h2=>h (Or.inr h2))]
    simp

theorem correct_special (p : Perm (Fin (m+6))) : special (correct p)↔special p := by
  simp only [special_inverse,correct_inverse_zero]

theorem correct_involutive : Function.Involutive (correct (m:=m)) := by
  intro p
  by_cases h : special p
  · have h' := (correct_special p).2 h
    calc
      _ = correct p * Equiv.swap 3 4  := by exact ite_eq_left h'
      _ = (p*Equiv.swap 3 4)*Equiv.swap 3 4 := by rw [correct,ite_eq_left h]
      _ = p := by ext i; simp
  · have h' : ¬special (correct p) := fun h2=>h ((correct_special p).1 h2)
    calc
      _ = correct p * Equiv.swap 1 2  := by exact ite_eq_right h'
      _ = (p*Equiv.swap 1 2)*Equiv.swap 1 2 := by rw [correct,ite_eq_right h]
      _ = p := by ext i; simp

theorem correct_sign (p : Perm (Fin (m+6))) : sign (correct p)= -(sign p) := by
  unfold correct
  split_ifs
  · have h : (3 : Fin (m+6))≠4 := small_ne 3 4 (by omega) (by omega) (by omega)
    rw [Perm.sign_mul,sign_swap h]
    simp
  · have h : (1 : Fin (m+6))≠2 := small_ne 1 2 (by omega) (by omega) (by omega)
    rw [Perm.sign_mul,sign_swap h]
    simp

theorem correct_canonical_sign (p : Perm (Fin (m+6))) :
    sign (canonical (correct p))= -(sign (canonical p)) := by
  unfold canonical rotate
  rw [Perm.sign_mul,Perm.sign_mul,correct_inverse_zero,correct_sign]
  simp

theorem initial_two : initial (n:=m+4) 2={0,1} := by
  ext i
  simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,
    show (0 : Fin (m+6)).val=0 from rfl,
    show (1 : Fin (m+6)).val=1 from small_val 1 (by omega)]
  omega

theorem initial_four : initial (n:=m+4) 4={0,1,2,3} := by
  ext i
  simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,
    show (0 : Fin (m+6)).val=0 from rfl,
    show (1 : Fin (m+6)).val=1 from small_val 1 (by omega),
    show (2 : Fin (m+6)).val=2 from small_val 2 (by omega),
    show (3 : Fin (m+6)).val=3 from small_val 3 (by omega)]
  omega

theorem swap_two_prefix (k : ℕ) :
    (initial (n:=m+4) k).image (Equiv.swap 1 2)=
      if k=2 then skippedPair else initial k := by
  by_cases h : k=2
  · subst k
    rw [ite_eq_left rfl,initial_two]
    have h01 : (0 : Fin (m+6))≠1 := small_ne 0 1 (by omega) (by omega) (by omega)
    have h02 : (0 : Fin (m+6))≠2 := small_ne 0 2 (by omega) (by omega) (by omega)
    simp [skippedPair,Equiv.swap_apply_of_ne_of_ne h01 h02]
  · rw [ite_eq_right h]
    apply swap_initial_away
    · rw [show (1 : Fin (m+6)).val=1 from small_val 1 (by omega),
          show (2 : Fin (m+6)).val=2 from small_val 2 (by omega)]
    · simpa only [show (2 : Fin (m+6)).val=2 from small_val 2 (by omega)] using h

theorem swap_four_prefix (k : ℕ) :
    (initial (n:=m+4) k).image (Equiv.swap 3 4)=
      if k=4 then skippedFour else initial k := by
  by_cases h : k=4
  · subst k
    rw [ite_eq_left rfl,initial_four]
    have h03 : (0 : Fin (m+6))≠3 := small_ne 0 3 (by omega) (by omega) (by omega)
    have h04 : (0 : Fin (m+6))≠4 := small_ne 0 4 (by omega) (by omega) (by omega)
    have h13 : (1 : Fin (m+6))≠3 := small_ne 1 3 (by omega) (by omega) (by omega)
    have h14 : (1 : Fin (m+6))≠4 := small_ne 1 4 (by omega) (by omega) (by omega)
    have h23 : (2 : Fin (m+6))≠3 := small_ne 2 3 (by omega) (by omega) (by omega)
    have h24 : (2 : Fin (m+6))≠4 := small_ne 2 4 (by omega) (by omega) (by omega)
    simp [skippedFour,Equiv.swap_apply_of_ne_of_ne h03 h04,
      Equiv.swap_apply_of_ne_of_ne h13 h14,Equiv.swap_apply_of_ne_of_ne h23 h24]
  · rw [ite_eq_right h]
    apply swap_initial_away
    · rw [show (3 : Fin (m+6)).val=3 from small_val 3 (by omega),
          show (4 : Fin (m+6)).val=4 from small_val 4 (by omega)]
    · simpa only [show (4 : Fin (m+6)).val=4 from small_val 4 (by omega)] using h

theorem correct_prefix (p : Perm (Fin (m+6))) (k : ℕ) :
    permPrefix (correct p) k=
      if special p then
        (if k=4 then skippedFour else initial k).image p
      else
        (if k=2 then skippedPair else initial k).image p := by
  unfold correct permPrefix
  split
  · rw [←swap_four_prefix,Finset.image_image]
    rfl
  · rw [←swap_two_prefix,Finset.image_image]
    rfl

theorem one_special_per_parity (p : Perm (Fin (m+6))) (a b : Fin (m+6))
    (hN : Even (m+6)) (hs : sign (rotate p a)=sign (rotate p b))
    (ha : special (rotate p a)) (hb : special (rotate p b)) : a=b := by
  have htwo : (2 : Fin (m+6))=1+1 := by
    apply Fin.ext
    change 2 % (m+6)=(1 % (m+6)+1 % (m+6)) % (m+6)
    have h1 : 1 % (m+6)=1 := Nat.mod_eq_of_lt (by omega)
    rw [h1,Nat.mod_eq_of_lt (by omega)]
  unfold special at ha hb
  simp only [rotate_apply] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact add_left_cancel (p.injective (ha.trans hb.symm))
  · have hh : (1 : Fin (m+6))+a=2+b := p.injective (ha.trans hb.symm)
    have hab : a=b+1 := by
      calc
        a = (1+a)-1 := by abel
        _ = (2+b)-1 := by rw [hh]
        _ = b+1 := by rw [htwo]; abel
    rw [hab,rotate_sign_step p b hN] at hs
    have hv := congrArg (fun z : ℤˣ=> (z:ℤ)) hs
    have hn : (↑(sign (rotate p b)):ℤ)≠0 := Units.ne_zero _
    change -(↑(sign (rotate p b)):ℤ)=↑(sign (rotate p b)) at hv
    omega
  · have hh : (2 : Fin (m+6))+a=1+b := p.injective (ha.trans hb.symm)
    have hab : b=a+1 := by
      calc
        b = (1+b)-1 := by abel
        _ = (2+a)-1 := by rw [←hh]
        _ = a+1 := by rw [htwo]; abel
    rw [hab,rotate_sign_step p a hN] at hs
    have hv := congrArg (fun z : ℤˣ=> (z:ℤ)) hs
    have hn : (↑(sign (rotate p a)):ℤ)≠0 := Units.ne_zero _
    change (↑(sign (rotate p a)):ℤ)= -↑(sign (rotate p a)) at hv
    omega
  · exact add_left_cancel (p.injective (ha.trans hb.symm))

def correctedRow (p : Perm (Fin (m+6))) (e : ℤˣ) : Perm (Fin (m+6)) :=
  if sign p=e then p else correct p

def correctedShape (p : Perm (Fin (m+6))) (e : ℤˣ) (k : ℕ) : Finset (Fin (m+6)) :=
  if sign p=e then initial k
  else if special p then if k=4 then skippedFour else initial k
  else if k=2 then skippedPair else initial k

theorem correctedRow_prefix (p : Perm (Fin (m+6))) (e : ℤˣ) (k : ℕ) :
    permPrefix (correctedRow p e) k=(correctedShape p e k).image p := by
  unfold correctedRow correctedShape
  split
  · rfl
  · rw [correct_prefix]
    split <;> rfl

theorem image_rotate (s : Finset (Fin (m+6))) (p : Perm (Fin (m+6))) (a : Fin (m+6)) :
    s.image (rotate p a)=(shiftSet s a).image p := by
  unfold shiftSet
  rw [Finset.image_image]
  rfl

theorem shape_two (p : Perm (Fin (m+6))) (e : ℤˣ) :
    correctedShape p e 2 =
      if sign p≠e ∧ ¬special p then skippedPair else initial 2 := by
  unfold correctedShape
  by_cases h : sign p=e <;> by_cases hs : special p <;> simp [h,hs]

theorem shape_four (p : Perm (Fin (m+6))) (e : ℤˣ) :
    correctedShape p e 4 =
      if sign p≠e ∧ special p then skippedFour else initial 4 := by
  unfold correctedShape
  by_cases h : sign p=e <;> by_cases hs : special p <;> simp [h,hs]

theorem shape_other (p : Perm (Fin (m+6))) (e : ℤˣ) (k : ℕ)
    (h2 : k≠2) (h4 : k≠4) : correctedShape p e k=initial k := by
  unfold correctedShape
  by_cases h : sign p=e <;> by_cases hs : special p <;> simp [h,hs,h2,h4]

theorem units_ne_neg (u : ℤˣ) : u≠-u := by
  intro h
  have he := congrArg (fun z : ℤˣ=>(z:ℤ)) h
  change (u:ℤ)=-(u:ℤ) at he
  have hn : (u:ℤ)≠0 := Units.ne_zero u
  omega

theorem signs_eq_of_ne {u v e : ℤˣ} (hu : u≠e) (hv : v≠e) : u=v := by
  have h1 := Int.units_eq_one_or u
  have h2 := Int.units_eq_one_or v
  have h3 := Int.units_eq_one_or e
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;>
    simp_all

theorem corrected_orbit_prefix_separation (p : Perm (Fin (m+6))) (a b : Fin (m+6))
    (hN : Even (m+6)) (hab : a≠b) (e : ℤˣ) (k : ℕ) (hk : 0<k) (hk' : k<m+6) :
    permPrefix (correctedRow (rotate p a) e) k ≠
      permPrefix (correctedRow (rotate p b) e) k := by
  intro h
  rw [correctedRow_prefix,correctedRow_prefix,image_rotate,image_rotate] at h
  have he := Finset.image_injective p.injective h
  by_cases h2 : k=2
  · subst k
    rw [shape_two,shape_two] at he
    split_ifs at he with ha hb
    · exact hab (shifted_skippedPair_injective he)
    · exact shifted_skippedPair_not_interval a b 2 (by omega) (by omega) he
    · exact shifted_skippedPair_not_interval b a 2 (by omega) (by omega) he.symm
    · exact hab (shifted_interval_injective 2 (by omega) (by omega) he)
  · by_cases h4 : k=4
    · subst k
      rw [shape_four,shape_four] at he
      split_ifs at he with ha hb
      · exact hab (one_special_per_parity p a b hN (signs_eq_of_ne ha.1 hb.1) ha.2 hb.2)
      · exact shifted_skippedFour_not_interval a b 4 (by omega) (by omega) he
      · exact shifted_skippedFour_not_interval b a 4 (by omega) (by omega) he.symm
      · exact hab (shifted_interval_injective 4 (by omega) (by omega) he)
    · rw [shape_other _ _ _ h2 h4,shape_other _ _ _ h2 h4] at he
      exact hab (shifted_interval_injective k hk hk' he)

def chosenOrbitMember (p : Perm (Fin (m+6))) : Perm (Fin (m+6)) :=
  if sign (canonical p)=1 then p else correct p

def parityColor (p : Perm (Fin (m+6))) : Perm (Fin (m+6)) :=
  canonical (chosenOrbitMember p)

theorem parityColor_first (p : Perm (Fin (m+6))) : parityColor p 0=0 :=
  canonical_first _

theorem parityColor_sign (p : Perm (Fin (m+6))) : sign (parityColor p)=1 := by
  unfold parityColor chosenOrbitMember
  split_ifs with h
  · exact h
  · rw [correct_canonical_sign]
    rcases Int.units_eq_one_or (sign (canonical p)) with hh|hh
    · exact (h hh).elim
    · rw [hh]; simp

theorem chosen_recover (p : Perm (Fin (m+6))) :
    correctedRow (chosenOrbitMember p) (sign p)=p := by
  unfold chosenOrbitMember
  split_ifs
  · simp [correctedRow]
  · have hne : sign (correct p)≠sign p := by
      rw [correct_sign]
      exact fun h=>units_ne_neg _ h.symm
    unfold correctedRow
    rw [ite_eq_right hne,correct_involutive]

theorem parity_color_separation (p q : Perm (Fin (m+6))) (hs : sign p=sign q)
    (hN : Even (m+6)) (hne : p≠q) (hcolor : parityColor p=parityColor q)
    (k : ℕ) (hk : 0<k) (hk' : k<m+6) : permPrefix p k≠permPrefix q k := by
  let x:=chosenOrbitMember p
  let y:=chosenOrbitMember q
  let a:= -(x.symm 0)
  let b:= -(y.symm 0)
  have hxy : canonical x=canonical y := hcolor
  have hx : x=rotate (canonical x) a := (rotate_canonical x).symm
  have hy : y=rotate (canonical x) b := by rw [hxy]; exact (rotate_canonical y).symm
  have hab : a≠b := by
    intro h
    have he : x=y := by rw [hx,hy,h]
    apply hne
    calc
      p = correctedRow x (sign p) := (chosen_recover p).symm
      _ = correctedRow y (sign q) := by rw [he,hs]
      _ = q := chosen_recover q
  have hp : p=correctedRow (rotate (canonical x) a) (sign p) := by
    rw [←hx]; exact (chosen_recover p).symm
  have hq : q=correctedRow (rotate (canonical x) b) (sign p) := by
    rw [←hy,hs]; exact (chosen_recover q).symm
  rw [hp,hq]
  exact corrected_orbit_prefix_separation _ _ _ hN hab _ _ hk hk'

end LiteralCorrection

section GeneralPalette
open Equiv.Perm

theorem rotate_sign_same_step (p : Perm (Fin (n+2))) (a : Fin (n+2))
    (h : Odd (n+2)) : sign (rotate p (a+1))=sign (rotate p a) := by
  have he : rotate p (a+1)=rotate p a * finRotate (n+2) := by
    ext i
    simp [rotate_apply,Perm.mul_apply,finRotate_apply]
    congr 1
    abel
  have heven : Even (n+2-1) := by
    obtain ⟨m,hm⟩:=h
    exact ⟨m,by omega⟩
  rw [he,Perm.sign_mul,sign_finRotate,heven.neg_one_pow,mul_one]

theorem rotate_sign_odd (p : Perm (Fin (n+2))) (a : Fin (n+2)) (h : Odd (n+2)) :
    sign (rotate p a)=sign p := by
  have hh : ∀ j : ℕ, sign (rotate p (Fin.ofNat (n+2) j))=sign p := by
    intro j
    induction j with
    | zero =>
      have he : rotate p 0=p := by ext i; simp [rotate_apply]
      exact congrArg sign he
    | succ j ih =>
      have he : Fin.ofNat (n+2) (j+1)=Fin.ofNat (n+2) j+1 := by
        rw [Fin.ofNat_add]
        rfl
      rw [he,rotate_sign_same_step _ _ h,ih]
  simpa only [Fin.ofNat_val_eq_self] using hh a.val

theorem canonical_sign_odd (p : Perm (Fin (n+2))) (h : Odd (n+2)) :
    sign (canonical p)=sign p := rotate_sign_odd _ _ h

theorem canonical_odd_separation (p q : Perm (Fin (n+2))) (hne : p≠q)
    (hc : canonical p=canonical q) (k : ℕ) (hk : 0<k) (hk' : k<n+2) :
    permPrefix p k≠permPrefix q k := by
  let a:= -(p.symm 0)
  let b:= -(q.symm 0)
  have hp : p=rotate (canonical p) a := (rotate_canonical p).symm
  have hq : q=rotate (canonical p) b := by rw [hc]; exact (rotate_canonical q).symm
  have hab : a≠b := by intro h; apply hne; rw [hp,hq,h]
  rw [hp,hq]
  exact rotation_prefix_separation _ _ _ hab _ hk hk'

/-- The actual canonical 0-first palette of prescribed permutation sign. -/
abbrev CanonicalPalette (n : ℕ) (e : ℤˣ) :=
  {p : Perm (Fin (n+2)) // p 0=0 ∧ sign p=e}

/-- The 0-first flag labels are precisely permutations of the remaining
vertices with the same sign, using Mathlib's actual decomposeFin equivalence. -/
def canonicalPaletteEquiv (e : ℤˣ) :
    CanonicalPalette n e ≃ {p : Perm (Fin (n+1)) // sign p=e} where
  toFun p := ⟨(decomposeFin p.val).2,by
    have he := decomposeFin.symm_apply_apply p.val
    have h0 := congrArg (fun q : Perm (Fin (n+2))=>q 0) he
    have hfst : (decomposeFin p.val).1=0 := by
      conv at h0 => lhs; rw [←Prod.mk.eta (p := decomposeFin p.val),decomposeFin_symm_apply_zero]
      exact h0.trans p.property.1
    have hh : decomposeFin p.val=(0,(decomposeFin p.val).2) := Prod.ext hfst rfl
    have hsign := congrArg sign he
    rw [hh,decomposeFin.symm_sign] at hsign
    simpa using hsign.trans p.property.2⟩
  invFun p := ⟨decomposeFin.symm (0,p.val),by
    constructor
    · exact decomposeFin_symm_apply_zero 0 p.val
    · simpa [decomposeFin.symm_sign] using p.property⟩
  left_inv p := by
    apply Subtype.ext
    have he := decomposeFin.symm_apply_apply p.val
    have h0 := congrArg (fun q : Perm (Fin (n+2))=>q 0) he
    have hfst : (decomposeFin p.val).1=0 := by
      conv at h0 => lhs; rw [←Prod.mk.eta (p := decomposeFin p.val),decomposeFin_symm_apply_zero]
      exact h0.trans p.property.1
    have hh : decomposeFin p.val=(0,(decomposeFin p.val).2) := Prod.ext hfst rfl
    exact congrArg decomposeFin.symm hh.symm |>.trans he
  right_inv p := by
    apply Subtype.ext
    exact congrArg Prod.snd (decomposeFin.apply_symm_apply (0,p.val))

def negativeSignEquiv (n : ℕ) (hne : 1≤n) :
    {p : Perm (Fin (n+1)) // sign p=(-1 : ℤˣ)} ≃
      {p : Perm (Fin (n+1)) // sign p=(1 : ℤˣ)} := by
  have h01 : (0 : Fin (n+1))≠1 := by
    intro h
    have hv:=congrArg Fin.val h
    change 0=1 % (n+1) at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  refine ⟨fun p=>⟨p.val*Equiv.swap 0 1,by rw [Perm.sign_mul,sign_swap h01,p.property]; simp⟩,
    fun p=>⟨p.val*Equiv.swap 0 1,by rw [Perm.sign_mul,sign_swap h01,p.property]; simp⟩,?_,?_⟩
  · intro p; apply Subtype.ext; ext i; simp
  · intro p; apply Subtype.ext; ext i; simp

def signComplementEquiv (n : ℕ) :
    {p : Perm (Fin (n+1)) // sign p≠1} ≃
    {p : Perm (Fin (n+1)) // sign p=(-1 : ℤˣ)} where
  toFun p := ⟨p.val,by rcases Int.units_eq_one_or (sign p.val) with h|h
                       · exact (p.property h).elim
                       · exact h⟩
  invFun p := ⟨p.val,by rw [p.property]; decide⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem positive_permutation_card (hn : 1≤n) :
    Fintype.card {p : Perm (Fin (n+1)) // sign p=(1 : ℤˣ)}=(n+1).factorial/2 := by
  have hc := Fintype.card_congr (Equiv.sumCompl (fun p : Perm (Fin (n+1))=>sign p=1))
  rw [Fintype.card_sum,Fintype.card_congr (signComplementEquiv n),
    Fintype.card_congr (negativeSignEquiv n hn),Fintype.card_perm,Fintype.card_fin] at hc
  omega

theorem canonical_palette_card (e : ℤˣ) (hn : 1≤n) :
    Fintype.card (CanonicalPalette n e)=(n+1).factorial/2 := by
  rw [Fintype.card_congr (canonicalPaletteEquiv e)]
  rcases Int.units_eq_one_or e with rfl|rfl
  · exact positive_permutation_card hn
  · rw [Fintype.card_congr (negativeSignEquiv n hn)]
    exact positive_permutation_card hn

/-- Actual even-order orientation flag coloring with exactly the canonical
half-factorial palette. It separates every pair sharing a proper prefix set. -/
theorem even_orientation_coloring {m : ℕ} (hN : Even (m+6)) (e : ℤˣ) :
    ∃ c : {p : Perm (Fin (m+6)) // sign p=e}→Fin ((m+5).factorial/2),
      ∀ p q,p≠q→c p=c q→∀ k,0<k→k<m+6→permPrefix p.val k≠permPrefix q.val k := by
  let E := Fintype.equivFinOfCardEq (canonical_palette_card (n:=m+4) 1 (by omega))
  refine ⟨fun p=>E ⟨parityColor p.val,parityColor_first _,parityColor_sign _⟩,?_⟩
  intro p q hne he k hk hk'
  have hh:=congrArg Subtype.val (E.injective he)
  exact parity_color_separation _ _ (p.property.trans q.property.symm) hN
    (fun h=>hne (Subtype.ext h)) hh _ hk hk'

/-- Actual odd-order orientation flag coloring using the canonical cyclic
orbits, with the same balanced half-factorial palette. -/
theorem odd_orientation_coloring (hN : Odd (n+2)) (hn : 1≤n) (e : ℤˣ) :
    ∃ c : {p : Perm (Fin (n+2)) // sign p=e}→Fin ((n+1).factorial/2),
      ∀ p q,p≠q→c p=c q→∀ k,0<k→k<n+2→permPrefix p.val k≠permPrefix q.val k := by
  let E := Fintype.equivFinOfCardEq (canonical_palette_card (n:=n) e hn)
  refine ⟨fun p=>E ⟨canonical p.val,canonical_first _,(canonical_sign_odd _ hN).trans p.property⟩,?_⟩
  intro p q hne he k hk hk'
  have hh:=congrArg Subtype.val (E.injective he)
  exact canonical_odd_separation _ _ (fun h=>hne (Subtype.ext h)) hh _ hk hk'

end GeneralPalette

end
end D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
