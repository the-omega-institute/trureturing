/- GID: D5/S3/Geometry/AngularReadouts/ConcentricSlotWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricSlotWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four frames on each side of a central cut form each shell. Cumulative window tests are equivalent to independent eight-frame completion tests with shell targets. -/
import D5.S3.Geometry.AngularReadouts.NestedWindowRank

namespace D5.S3.Geometry.AngularReadouts.ConcentricSlotWindows
open IntervalTape IntervalSlotReader FreeSlotPolynomial PartialSlotFeasibility
open LaminarSlotWindows NestedWindowStates NestedWindowRank CrossingSlotProfiles SlotCompletion
set_option autoImplicit false

abbrev Half (k : ℕ) := k*4
abbrev Length (k : ℕ) := Half k+Half k
def localWindow (c : Fin 3) : Window := ⟨0,8,c⟩

def suffix {A : Type} [AddCommMonoid A] {k : ℕ} (j : ℕ) (f : Fin k → A) :=
  ∑ i, if j≤ i.val then f i else 0

def window {k : ℕ} (colors : Fin k → Fin 3) (j : Fin k) : Window :=
  ⟨4*j.val,8*k-4*j.val,suffix j.val colors⟩

def windows {k : ℕ} (colors : Fin k → Fin 3) := List.ofFn (window colors)

def left {k : ℕ} (j : Fin k) (t : Fin 4) : Fin (Half k) := finProdFinEquiv (j,t)
def right {k : ℕ} (j : Fin k) (t : Fin 4) : Fin (Half k) := finProdFinEquiv (j.rev,t)

/-- Enumerate each physical frame once, with the four left frames first in each shell. -/
def position (k : ℕ) : Fin k × Fin 8 ≃ Fin (Length k) :=
  ((Equiv.prodCongr (Equiv.refl (Fin k)) (finSumFinEquiv (m:=4) (n:=4)).symm).trans
    (Equiv.prodSumDistrib _ _ _)).trans
    ((Equiv.sumCongr finProdFinEquiv ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
      finProdFinEquiv)).trans finSumFinEquiv)

theorem position_left {k : ℕ} (j : Fin k) (t : Fin 4) :
    position k (j,Fin.castAdd 4 t)=Fin.castAdd (Half k) (left j t) := by
  have h := (finSumFinEquiv (m:=4) (n:=4)).symm_apply_apply (Sum.inl t)
  change finSumFinEquiv.symm (Fin.castAdd 4 t)=Sum.inl t at h
  simp only [position,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,h]
  rfl

theorem position_right {k : ℕ} (j : Fin k) (t : Fin 4) :
    position k (j,Fin.natAdd 4 t)=Fin.natAdd (Half k) (right j t) := by
  have h := (finSumFinEquiv (m:=4) (n:=4)).symm_apply_apply (Sum.inr t)
  change finSumFinEquiv.symm (Fin.natAdd 4 t)=Sum.inr t at h
  simp only [position,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,h]
  rfl

private theorem member {k : ℕ} (cs : Fin k → Fin 3) (i j : Fin k) (t : Fin 8) :
    inside (window cs i) (position k (j,t)).val=decide (i.val≤j.val) := by
  apply Bool.eq_iff_iff.mpr
  induction t using Fin.addCases (m:=4) (n:=4) with
  | left t =>
    rw [position_left]
    change decide (4*i.val≤t.val+4*j.val ∧ t.val+4*j.val<8*k-4*i.val)=true ↔ _
    simp only [decide_eq_true_eq]; have := t.isLt; have := i.isLt; have := j.isLt; omega
  | right t =>
    rw [position_right]
    change decide (4*i.val≤k*4+(t.val+4*(k-(j.val+1))) ∧
      k*4+(t.val+4*(k-(j.val+1)))<8*k-4*i.val)=true ↔ _
    simp only [decide_eq_true_eq]; have := t.isLt; have := i.isLt; have := j.isLt; omega

private def residueHom : Fin 3 →+ Fin 9 where
  toFun := residue
  map_zero' := by decide
  map_add' := by decide

private theorem target_suffix {k : ℕ} (cs : Fin k → Fin 3) (i : Fin k) :
    target (window cs i)=suffix i.val (fun j => residue (cs j)) := by
  change residueHom (∑ j, if i.val≤j.val then cs j else 0)=_
  simp only [map_sum,suffix]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

private theorem score_suffix {k : ℕ} (cs : Fin k → Fin 3) (f : Fin (Length k) → Gate) (i : Fin k) :
    score 0 (List.ofFn f) (window cs i) =
      suffix i.val (fun j => ∑ t, modNine (f (position k (j,t)))) := by
  rw [score_eq_sum,←(position k).sum_comp]
  simp only [Fintype.sum_prod_type,Nat.zero_add,member,decide_eq_true_eq,suffix,Finset.sum_ite_irrel,
    Finset.sum_const_zero]

private theorem suffix_step {A : Type} [AddCommMonoid A] {k : ℕ} (f : Fin k → A) (j : Fin k) :
    suffix j.val f=f j+suffix (j.val+1) f := by
  have single : (∑ i, if i=j then f i else 0)=f j := by simp
  rw [suffix,suffix,←single]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=j
  · subst i; simp
  · have ne : i.val ≠ j.val := fun h => hi (Fin.ext h)
    by_cases h : j.val≤ i.val <;> simp [hi,h,show (j.val+1≤ i.val) ↔ j.val≤ i.val by omega]

/-- Recover shell colors directly from the supplied outer-to-inner window colors. -/
def shellColors {k : ℕ} (targets : Fin k → Fin 3) (j : Fin k) :=
  targets j - (if h : j.val+1<k then targets ⟨j.val+1,h⟩ else 0)

theorem recover {k : ℕ} (targets : Fin k → Fin 3) (j : Fin k) :
    (window (shellColors targets) j).color=targets j := by
  change suffix j.val (shellColors targets)=targets j
  rw [suffix_step _ j]
  by_cases h : j.val+1<k
  · have next := recover targets (⟨j.val+1,h⟩ : Fin k)
    change suffix (j.val+1) (shellColors targets)=_ at next
    simp [shellColors,h,next]
  · have none (i : Fin k) : ¬j.val+1≤ i.val := by have := i.isLt; omega
    simp [shellColors,h,suffix,none]
termination_by k-j.val
decreasing_by omega

private theorem suffix_injective {k : ℕ} {f g : Fin k → Fin 9}
    (h : ∀ i : Fin k, suffix i.val f=suffix i.val g) : f=g := by
  funext i
  have next : suffix (i.val+1) f=suffix (i.val+1) g := by
    by_cases lt : i.val+1<k
    · exact h ⟨_,lt⟩
    · have none (j : Fin k) : ¬i.val+1≤j.val := by have := j.isLt; omega
      simp [suffix,none]
  have eq := h i
  rw [suffix_step f i,suffix_step g i,next] at eq
  exact add_right_cancel eq

theorem tests_shells {k : ℕ} (cs : Fin k → Fin 3) (f : Fin (Length k) → Gate) :
    tests (List.ofFn f) (windows cs) ↔ ∀ j : Fin k,
      (∑ t, modNine (f (position k (j,t))))=residue (cs j) := by
  rw [at_zero]
  constructor
  · intro h
    apply congrFun (suffix_injective ?_)
    intro i
    rw [←score_suffix,←target_suffix]
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    rw [score_suffix,target_suffix]
    rw [show (fun j => ∑ t, modNine (f (position k (j,t))))=fun j => residue (cs j) from funext h]

private theorem local_tests (c : Fin 3) (f : Fin 8 → Gate) :
    tests (List.ofFn f) [localWindow c] ↔ (∑ t, modNine (f t))=residue c := by
  rw [at_zero]
  simp only [List.mem_singleton,forall_eq]
  rw [score_eq_sum]
  simp [inside,localWindow,target,residue]

/-- Every local witness can be pasted into a single native gate record. -/
theorem feasible_shells {k : ℕ} (cs : Fin k → Fin 3) (mask : Fin (Length k) → Option Name) :
    feasible mask (windows cs) ↔ ∀ j : Fin k,
      feasible (fun t => mask (position k (j,t))) [localWindow (cs j)] := by
  constructor
  · rintro ⟨f,allowed,ok⟩ j
    exact ⟨_,fun t => allowed (position k (j,t)),(local_tests _ _).mpr ((tests_shells cs f).mp ok j)⟩
  · intro h
    choose g allowed ok using h
    let f (i : Fin (Length k)) := g ((position k).symm i).1 ((position k).symm i).2
    refine ⟨f,?_,(tests_shells cs f).mpr ?_⟩
    · intro i
      obtain ⟨⟨j,t⟩,rfl⟩ := (position k).surjective i
      simpa [f] using allowed j t
    · intro j
      simpa [f] using (local_tests _ _).mp (ok j)

end D5.S3.Geometry.AngularReadouts.ConcentricSlotWindows
