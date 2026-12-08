/- GID: D5/S3/Geometry/AngularReadouts/FourFrameCentralCorrection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourFrameCentralCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Group the deleted four-frame terms by three possible first gates. Two common central gates leave seven linear forms in slot weights, ruling out the packed permanent above radius 2208. -/
import D5.S3.Geometry.AngularReadouts.FourFrameOuterShell

namespace D5.S3.Geometry.AngularReadouts.FourFrameCentralCorrection
open FourFrameRadius FourFrameOuterShell BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction
open IntervalTape IntervalSlotReader SortedRayRecords IntervalBlueprintSlots FreeSlotPolynomial
open FullBoxGradient FullBoxResidues FourFramePacking SaturatedSlotMultiplicity MvPolynomial
set_option autoImplicit false
open scoped Classical

private def key : Fin 3 → Gate := ![15,31,47]
private def bucket (g : Gate) : Fin 3 := if g=15 then 0 else if g=31 then 1 else 2

set_option maxRecDepth 16000 in
private theorem shape_check : ∀ c : Fin 3, ∀ ds∈outsideWords 2209 12 (1,1,1),
    let gs := (unpack c ds.reverse).getD []
    (gs.take 3)∈(List.finRange 3).map (fun i => [key i,63,63]) := by decide +kernel

theorem shape (B : ℕ) (big : 2209≤B) (c : Fin 3) (a : Fin 4 → Gate)
    (out : ¬address c (List.ofFn a)≤cube B) :
    a 0=key (bucket (a 0)) ∧ a 1=63 ∧ a 2=63 := by
  let w := word (blocksFor c (List.ofFn a))
  have len : w.reverse.length=12 := by simp [w,size]
  have off : ¬w.reverse.foldl child (1,1,1)≤cube 2209 :=
    fun h => out ((canonical w ▸ h).trans (monotone_cube big))
  have mem := (mem_outside 2209 w.reverse _).mpr off
  rw [len] at mem
  have test := shape_check c w.reverse mem
  simp only [List.reverse_reverse,w,unpack,parse_word,Option.map_some,gates_blocksFor,Option.getD_some] at test
  change [a 0,a 1,a 2]∈(List.finRange 3).map (fun i => [key i,63,63]) at test
  obtain ⟨i,_,same⟩ := List.mem_map.mp test
  simp only [List.cons.injEq,and_true] at same
  have back : ∀ j : Fin 3, bucket (key j)=j := by decide
  simp [←same.1,back,same.2.1.symm,same.2.2.symm]

private abbrev Tape := Fin 4 → Gate
private abbrev Forms := Fin 5 ⊕ (Unit ⊕ (Fin 3 ⊕ Fin 3))

private noncomputable def lastSum {A P : Type} [Fintype A] [CommSemiring P] (g : A → Tape) (w : Gate → P) (drop : A → Prop) (i : Fin 3) :=
  ∑ a : A, if drop a ∧ bucket (g a 0)=i then w (g a 3) else 0

/-- The correction term for bucket i is the product of the first weight,
    the central weight squared and a linear sum of eligible final weights. -/
private theorem correction {A P : Type} [Fintype A] [CommSemiring P] (g : A → Tape) (w : Gate → P) (drop : A → Prop)
    (sh : ∀ a, drop a → g a 0=key (bucket (g a 0)) ∧ g a 1=63 ∧ g a 2=63) :
    (∑ a : A, if drop a then ∏ j, w (g a j) else 0)=
    ∑ i : Fin 3, (w (key i)*w 63*w 63) *
      lastSum g w drop i := by
  classical
  simp only [lastSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hit : drop a
  · obtain ⟨first,b,c⟩ := sh a hit
    simp only [hit,ite_true,true_and,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ]
    rw [Fin.prod_univ_four,b,c,←first]
  · simp [hit]

private def discarded {A : Type} (keep test : A → Prop) (a : A) := ¬keep a ∧ test a

private theorem obstruct {A I : Type} [Fintype A] [Fintype I] (g : A → Tape) (keep test : A → Prop)
    (sh : ∀ a, ¬keep a → g a 0=key (bucket (g a 0)) ∧ g a 1=63 ∧ g a 2=63)
    (ws : List Window) (w : Name → Poly 5) (target : Poly 5) (cell : I ↪ SaturatedSlotMultiplicity.Cell 5)
    (large : 13<Fintype.card I) (indep : LinearIndependent ℚ (fun i => pderiv (cell i) target))
    (linear : ∀ i s, ∃ b : ℚ, pderiv (cell i) (w s)=C b)
    (allTerms : (∑ a, if test a then ∏ j, w (name (slot (g a j))) else 0)=windowSum 4 ws (aggregate w))
    (kept : (∑ a, if keep a ∧ test a then ∏ j, w (name (slot (g a j))) else 0)=target) : False := by
  classical
  let drop := discarded keep test
  let wt := fun g : Gate => w (name (slot g))
  let tail := lastSum g wt drop
  let forms : Forms → Poly 5 := Sum.elim (aggregate w)
    (Sum.elim (fun _ => wt 63) (Sum.elim (fun i => wt (key i)) tail))
  have const (i : I) (j : Forms) : ∃ b : ℚ, pderiv (cell i) (forms j)=C b := by
    choose b hb using linear i
    rcases j with j|(_|j|j)
    · refine ⟨∑ s, if gap s=j then b s else 0,?_⟩
      change pderiv _ (aggregate w j)=_
      simp only [aggregate,map_sum]
      apply Finset.sum_congr rfl
      intro s _; split <;> simp [hb]
    · exact linear i _
    · exact linear i _
    · refine ⟨∑ a : A, if drop a ∧ bucket (g a 0)=j then b (name (slot (g a 3))) else 0,?_⟩
      simp only [forms,Sum.elim_inr,tail,lastSum,map_sum]
      apply Finset.sum_congr rfl
      intro a _; split <;> simp [wt,hb]
  have card : Fintype.card Forms=12 := by decide
  have limit : Fintype.card Forms < Fintype.card I := card ▸ (by omega : 12 < Fintype.card I)
  obtain ⟨D,kill,nz⟩ := annihilator cell limit target indep forms const
  have full := window_zero D 4 ws (aggregate w) (fun j => kill (.inl j))
  rw [←allTerms] at full
  have dropped : D (∑ a : A, if drop a then ∏ j, wt (g a j) else 0)=0 := by
    have factor := correction g wt drop (fun a h => sh a h.1)
    refine (congrArg D factor).trans ?_
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change D ((wt (key i)*wt 63*wt 63)*tail i)=0
    have head0 : D (wt (key i))=0 := kill (.inr (.inr (.inl i)))
    have center0 : D (wt 63)=0 := kill (.inr (.inl ()))
    have tail0 : D (tail i)=0 := by
      simpa only [forms,Sum.elim_inr] using kill (.inr (.inr (.inr i)))
    simp [Derivation.leibniz,head0,center0,tail0]
  have splitAll :
      (∑ a : A, if test a then ∏ j, wt (g a j) else 0)=
      target + ∑ a : A, if drop a then ∏ j, wt (g a j) else 0 := by
    rw [←kept,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases chosen : keep a <;> by_cases pass : test a <;>
      simp only [drop,discarded,chosen,pass,false_and,true_and,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false,add_zero,zero_add,wt]
  change D (∑ a : A, if test a then ∏ j, wt (g a j) else 0)=0 at full
  rw [splitAll,map_add,dropped,add_zero] at full
  exact nz full

private theorem excluded (keep : Tape → Prop) (sh : ∀ a, ¬keep a →
    a 0=key (bucket (a 0)) ∧ a 1=63 ∧ a 2=63) (ws : List Window)
    (weights : Name → Poly 5) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ), weights s=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l)) :
    (∑ a : Tape, if keep a ∧ SlotCompletion.tests (List.ofFn a) ws then
      ∏ j, weights (name (slot (a j))) else 0)≠Statement.perm ℚ 5 := by
  intro eq
  obtain ⟨I,inst,cell,large,w,target,indep,linear,kept⟩ :=
    PackedPermanentObstruction.specialize_filtered 4 ws weights keep extra table eq
  exact obstruct id keep (fun a => SlotCompletion.tests (List.ofFn a) ws) sh ws w target cell
    large indep linear (group 4 ws w) kept

open RunCoefficientWitness in
theorem packed_cap {v : ℕ} (B : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → Poly 5) (extra : Cell 5 →₀ ℕ)
    (table : ∀ s : Name, ∃ (e : Cell 5 →₀ ℕ) (b : ℚ),
      aeval f (monomial (index (row (readName s)).2) ((row (readName s)).1 : ℚ))=monomial e b ∧
      (e=extra ∨ ∃ l : Label, e=exponent l))
    (eq : aeval f (BoxCoefficientTickets.polynomial B 12 c ws row)=Statement.perm ℚ 5) : B<2209 := by
  classical
  by_contra! big
  apply excluded (fun a => address c (List.ofFn a)≤cube B) (shape B big c) ws _ extra table
  change aeval f (BoxCoefficientTickets.polynomial B (3*4) c ws row)=_ at eq
  rw [BoundedSlotPermanent.frame_sum,map_sum] at eq
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) eq
  simp only [cube,native]
  split <;> simp only [map_prod,map_zero]

end D5.S3.Geometry.AngularReadouts.FourFrameCentralCorrection
