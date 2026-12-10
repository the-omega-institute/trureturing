/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallCNF
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallCNF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A CNF instance with n variables and m clauses is encoded in one Hall matrix of order 4n+m+1 with entries 0, 1 and 2. Its polynomial value is one plus the exact number of satisfying assignments, including empty clauses and unused variables. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedClauses
import Std.Sat.CNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCNF
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATHallClauseChecks KleinOctantSATHallSignedClauses KleinOctantSATHallThreshold
variable {n : ℕ}

def label (i : Fin n) (b : Bool) : Fin (n+n) := finSumFinEquiv (if b then Sum.inl i else Sum.inr i)
def pair (i : Fin n) : Finset (Fin (n+n)) := {label i true,label i false}
def literals (c : Std.Sat.CNF.Clause (Fin n)) : Finset (Fin (n+n)) :=
  (c.literals.map (fun l => label l.1 l.2)).toFinset

def positive (F : Std.Sat.CNF (Fin n)) : Fin (n+F.clauses.size) → Finset (Fin (n+n)) :=
  Fin.append pair (fun j => literals F.clauses[j.val])

def states (a : Fin n → Bool) : Finset (Fin (n+n)) :=
  univ.filter (fun j => Sum.elim a (fun i => !a i) (finSumFinEquiv.symm j)=true)

private theorem truth (a : Fin n → Bool) (i : Fin n) (b : Bool) :
    label i b∈states a ↔ a i=b := by cases b <;> simp only [label,states,mem_filter,mem_univ,true_and,ite_true,Bool.false_eq_true,ite_false,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Bool.not_eq_true']

private theorem allowed {v p q : ℕ} (P : Fin p → Finset (Fin v)) (N : Fin q → Finset (Fin v)) (s : Finset (Fin v)) :
    Good P N s ↔ (∀ j,∃ i∈P j,i∈s) ∧ ∀ j,∃ i∈N j,i∉s := by
  classical
  simp only [Good,missedPos,missedNeg,filter_eq_empty_iff,mem_univ,true_implies,disjoint_left]
  constructor
  · rintro ⟨hp,hn⟩
    constructor
    · intro j; by_contra! h; exact @hp j (fun {i} hi inside => h i inside hi)
    · intro j; by_contra! h; exact @hn j (fun i hi => h i hi)
  · rintro ⟨hp,hn⟩
    exact ⟨fun j h => (hp j).elim (fun i ⟨hi,hj⟩ => h hj hi),
      fun j h => (hn j).elim (fun i ⟨hi,hj⟩ => hj (h hi))⟩

private theorem clause (c : Std.Sat.CNF.Clause (Fin n)) (a : Fin n → Bool) :
    (∃ i∈literals c,i∈states a) ↔ c.eval a=true := by
  simp only [literals,List.mem_toFinset,List.mem_map,Std.Sat.CNF.Clause.eval,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,ok⟩; exact ⟨l,hl,(truth ..).mp ok⟩
  · rintro ⟨l,hl,ok⟩; exact ⟨_,⟨l,hl,rfl⟩,(truth ..).mpr ok⟩

private theorem accepts_iff (F : Std.Sat.CNF (Fin n)) (a : Fin n → Bool) :
    Good (positive F) pair (states a) ↔ F.eval a=true := by
  rw [allowed,Std.Sat.CNF.eval,Array.all_eq_true_iff_forall_mem]
  constructor
  · rintro ⟨hp,_⟩ c hc
    obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.mp hc
    subst c
    apply (clause _ _).mp
    simpa only [positive,Fin.append_right] using hp (Fin.natAdd n (⟨j,hj⟩ : Fin F.clauses.size))
  · intro sat
    constructor
    · intro j
      induction j using Fin.addCases with
      | left i =>
        simp only [positive,Fin.append_left]
        exact ⟨label i (a i),by cases a i <;> simp [pair],(truth ..).mpr rfl⟩
      | right j =>
        simp only [positive,Fin.append_right]
        exact (clause _ _).mpr (sat _ (Array.getElem_mem ..))
    · intro i
      exact ⟨label i (!a i),by cases a i <;> simp [pair],fun h => by
        have eq := (truth ..).mp h
        cases e : a i <;> simp [e] at eq⟩

private theorem unique_states (F : Std.Sat.CNF (Fin n)) (s : Finset (Fin (n+n))) (ok : Good (positive F) pair s) :
    states (fun i => decide (label i true∈s))=s := by
  obtain ⟨p,q⟩ := (allowed ..).mp ok
  have spans (i : Fin n) : label i true∈s ∨ label i false∈s := by
    obtain ⟨j,hj,hs⟩ := p (Fin.castAdd F.clauses.size i)
    simp only [positive,Fin.append_left,pair,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> tauto
  have excludes (i : Fin n) : label i true∉s ∨ label i false∉s := by
    obtain ⟨j,hj,hs⟩ := q i
    simp only [pair,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> tauto
  ext j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i => change label i true∈_ ↔ _; rw [truth]; simp [label]
  | inr i =>
    change label i false∈_ ↔ label i false∈s
    rw [truth,decide_eq_false_iff_not]
    have := spans i
    have := excludes i
    tauto

open scoped Classical in
theorem count (F : Std.Sat.CNF (Fin n)) :
    (univ.filter fun a => F.eval a=true).card=(univ.filter (Good (positive F) pair)).card := by
  apply card_bij (fun a _ => states a)
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,(accepts_iff F a).mpr (mem_filter.mp ha).2⟩
  · intro a _ b _ eq
    funext i
    have e : a i=true ↔ b i=true := (truth a i true).symm.trans (eq ▸ truth b i true)
    exact Bool.eq_iff_iff.mpr e
  · intro s hs
    have eq := unique_states F s (mem_filter.mp hs).2
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,(accepts_iff ..).mp (by rw [eq]; exact (mem_filter.mp hs).2)⟩,eq⟩

def dim (F : Std.Sat.CNF (Fin n)) := (n+n)+((n+F.clauses.size)+n)+1
def encoded (F : Std.Sat.CNF (Fin n)) (g : ℚ) := query (positive F) pair g

open scoped Classical in
theorem exact_count (F : Std.Sat.CNF (Fin n)) (g : ℚ) :
    aeval (encoded F g) (polynomial (bank (dim F) (dim F))) =
      1-g*((univ.filter fun a => F.eval a=true).card:ℚ) := by
  rw [count]
  exact value ..

theorem order (F : Std.Sat.CNF (Fin n)) : dim F=4*n+F.clauses.size+1 := by unfold dim; omega

open scoped Classical in
theorem threshold (F : Std.Sat.CNF (Fin n)) (t : ℚ) :
    1+t < aeval (encoded F (-1)) (polynomial (bank (dim F) (dim F))) ↔
      t < ((univ.filter fun a => F.eval a=true).card:ℚ) := by
  rw [exact_count]
  simp

open scoped Classical in
theorem zero_threshold (F : Std.Sat.CNF (Fin n)) (T : ℕ) :
    0 < aeval (encoded F (((T:ℚ)+1)⁻¹)) (polynomial (bank (dim F) (dim F))) ↔
      (univ.filter fun a => F.eval a=true).card≤T := by
  rw [exact_count,sub_pos,←div_eq_inv_mul,div_lt_iff₀ (show (0:ℚ)<T+1 by positivity),one_mul]
  exact_mod_cast Nat.lt_succ_iff


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCNF
