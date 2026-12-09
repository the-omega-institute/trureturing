/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantResidueAutomaton
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantResidueAutomaton
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One fixed finite table and a position-independent affine transition read the signed-lift condition on every admissible denominator and chain length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantResidueReadback
import Mathlib.Data.Int.ModEq

namespace D5.S3.Geometry.AngularReadouts.KleinOctantResidueAutomaton
set_option autoImplicit false

open KleinOctantSupportPeriod KleinOctantFoldedChain KleinOctantFiniteRoots
open KleinOctantSynchronousWeights KleinOctantSynchronousRows KleinOctantGridReadback
open KleinOctantResidueReadback KleinOctantEndpointLifts KleinOctantThirdsLink KleinOctantFoldedInterval
open TernarySupportTransfer
abbrev Support := KleinOctantSupportPeriod.Mask

structure Machine where
  modulus : ℕ
  positive : 0 < modulus
  initial : List (Fin modulus)
  table : Finset (Support × Fin modulus)

def reduce {p : ℕ} (hp : 0<p) (z : ℤ) : Fin p :=
  ⟨(z%(p:ℤ)).toNat,by
    have pos : (0:ℤ)<p := by exact_mod_cast hp
    have := Int.emod_lt_of_pos z pos
    omega⟩

theorem representative {p : ℕ} (hp : 0<p) (z : ℤ) : ((reduce hp z).val:ℤ)=z%(p:ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hp.ne')

private theorem congruent {p : ℕ} (hp : 0<p) (z : ℤ) : Int.ModEq p ((reduce hp z).val:ℤ) z := by
  simp [Int.ModEq,representative]

def advance (A : Machine) (r : Fin A.modulus) := reduce A.positive (4*(r.val:ℤ)-1)

theorem advance_reduce (A : Machine) (z : ℤ) :
    advance A (reduce A.positive z)=reduce A.positive (4*z-1) := by
  have h := ((congruent A.positive z).mul_left 4).sub_right 1
  exact Fin.ext (congrArg Int.toNat h.eq)

def path (A : Machine) : Fin A.modulus → List Support → Bool
  | _,[] => true
  | r,s::ss => decide ((s,r)∈A.table) && path A (advance A r) ss

def acceptsMasks (A : Machine) (ss : List Support) := A.initial.any fun r => path A r ss

private theorem iter_head (z : ℤ) (i : ℕ) : iter (4*z-1) i=iter z (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => change 4*iter (4*z-1) i-1=4*iter z (i+1)-1; rw [ih]

theorem path_spec (A : Machine) (z : ℤ) {n : ℕ} (s : Fin n → Support) :
    path A (reduce A.positive z) (List.ofFn s)=true ↔
    ∀ i, (s i,reduce A.positive (iter z i.val))∈A.table := by
  induction n generalizing z with
  | zero => simp [path]
  | succ n ih =>
    rw [List.ofFn_succ,path,Bool.and_eq_true,decide_eq_true_eq,advance_reduce,ih,Fin.forall_fin_succ]
    simp [iter_head,iter]

def maskOf {m b : ℕ} (w : Word m b) (i : Fin (m+1)) : Support :=
  Finset.univ.filter fun j => decide (∀ h, w h (physical i j)=0)

theorem mask_eq {m b : ℕ} {d : Fin b → Digit} (hd : 0<readWord d) (w : Word m b) (i : Fin (m+1)) :
    maskOf w i=zeros (phys d w i) := by
  ext j
  simp [maskOf,zeros,phys,value_zero hd,zeroAt]

private theorem periodic_on_word {m b : ℕ} {d : Fin b → Digit} (w : Word m b) (hd : 0<readWord d)
    (hw : admissible d w) (i : Fin (m+1)) : ∃ p, 0<p ∧ periodic (maskOf w i) p := by
  obtain ⟨f,hf,grid,read⟩ := on_read hd hw
  have gr : on_grid (readWord d) (phys d w i) := by intro j; rw [←read]; exact grid i j
  have eqs : equations 1 (phys d w i) := by
    constructor
    · intro c
      rw [←read,←read,←read]
      exact congrArg Prod.fst ((hf.1 i).2.1 c)
    · intro e he
      rw [←read]
      exact congrArg Prod.fst ((hf.1 i).2.2 e he)
  have rel : root 1 (phys d w i)=(mass (f i)).1 := by
    change 1-phys d w i (coord 0 2)=1-(f i (coord 0 2)).1
    rw [read]
  obtain ⟨lo,hi⟩ := interval (hf.1 i)
  rw [mask_eq hd]
  apply positive_period hd gr eqs <;> rw [rel] <;> linarith only [lo,hi]

private theorem carry_fiber {p : ℕ} {s : Support} {x y : ℤ} (hs : periodic s p)
    (h : Int.ModEq p x y) (hx : fiber s x) : fiber s y := by
  obtain ⟨k,eq⟩ := Int.modEq_iff_add_fac.mp h
  rw [eq,mul_comm (p:ℤ)]
  exact hs _ _ hx

/-- Table entries certify periodic support and store one representative of the fiber.
A failing mask with an isolated integral root cannot create an accepting trajectory. -/
theorem fixed_machine : ∃ A : Machine, ∀ {m b} (d : Fin b → Digit) (w : Word m b), 0<readWord d →
    (admissible d w ↔ rowsMatch lines d w (fun _ => 0) ∧ pinned w ∧ ¬zeroAt w tipCell ∧
      acceptsMasks A (List.ofFn (maskOf w))=true) := by
  classical
  obtain ⟨M,_,test⟩ := word_criterion
  obtain ⟨p,hp,period⟩ := uniform_period
  obtain ⟨T,table⟩ : ∃ T : Finset (Support × Fin p), ∀ s r, (s,r)∈T ↔ periodic s p ∧ fiber s (r.val:ℤ) := by
    refine ⟨Finset.univ.filter (fun sr => periodic sr.1 p ∧ fiber sr.1 (sr.2.val:ℤ)),?_⟩
    simp
  let A : Machine := ⟨p,hp,(List.finRange M).map (fun t => reduce hp (t.val:ℤ)),T⟩
  refine ⟨A,?_⟩
  intro m b d w hd
  have run : acceptsMasks A (List.ofFn (maskOf w))=true ↔ ∃ t : Fin M,
      ∀ i, (maskOf w i,reduce hp (iter (t.val:ℤ) i.val))∈A.table := by
    simp only [acceptsMasks,A,List.any_eq_true,List.mem_map,List.mem_finRange,true_and]
    constructor
    · rintro ⟨r,⟨t,rfl⟩,h⟩
      exact ⟨t,(path_spec A (t.val:ℤ) (maskOf w)).1 h⟩
    · rintro ⟨t,h⟩
      exact ⟨_,⟨t,rfl⟩,(path_spec A (t.val:ℤ) (maskOf w)).2 h⟩
  have entry (s : Support) (z : ℤ) :
      (s,reduce hp z)∈A.table ↔ periodic s p ∧ fiber s (↑(reduce hp z).val) := table _ _
  constructor
  · intro hw
    obtain ⟨rows,pins,tipOn,t,good⟩ := (test d w hd).1 hw
    refine ⟨rows,pins,tipOn,run.2 ⟨t,fun i => ?_⟩⟩
    have per := period _ (periodic_on_word w hd hw i)
    exact (entry (maskOf w i) (iter (t.val:ℤ) i.val)).2 ⟨per,carry_fiber per (congruent hp (iter (t.val:ℤ) i.val)).symm (by simpa [mask_eq hd] using good i)⟩
  · rintro ⟨rows,pins,tipOn,ok⟩
    obtain ⟨t,pass⟩ := run.1 ok
    refine (test d w hd).2 ⟨rows,pins,tipOn,t,fun i => ?_⟩
    obtain ⟨per,hr⟩ := (entry (maskOf w i) (iter (t.val:ℤ) i.val)).1 (pass i)
    simpa [mask_eq hd] using carry_fiber per (congruent hp (iter (t.val:ℤ) i.val)) hr


end D5.S3.Geometry.AngularReadouts.KleinOctantResidueAutomaton
