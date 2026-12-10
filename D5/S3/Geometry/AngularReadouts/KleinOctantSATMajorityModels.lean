/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMajorityModels
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMajorityModels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exhibit the exact two branches of the selector formula as a bijection. Its false selector has two extensions per satisfying assignment and its true selector has one per unrestricted assignment. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajoritySelector

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityModels
open Complexity.SAT
open KleinOctantSATClauseFreeVariables (Var assign)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATMajoritySelector
set_option autoImplicit false

abbrev Branch (f : CNF) := (Sat f × Bool) ⊕ (Var f → Bool)
def fill (f : CNF) : Branch f → Sat (formula f)
  | .inl (a,t) => ⟨pack f false t a.val,by rw [eval_pack]; simp [a.property]⟩
  | .inr a => ⟨pack f true false a,by rw [eval_pack]; rfl⟩

private theorem injective (f : CNF) : Function.Injective (fill f) := by
  rintro (⟨a,t⟩|a) (⟨b,u⟩|b) e
  all_goals have h := congrArg Subtype.val e
  · have eq := congrArg (restrictNames (f:=f)) h
    change restrictNames (pack f false t a.val)=restrictNames (pack f false u b.val) at eq
    rw [restrict_pack,restrict_pack] at eq
    have bits : t=u := congrFun h (extra f)
    rw [Subtype.ext eq,bits]
  · have bad : false=true := congrFun h (selector f)
    contradiction
  · have bad : true=false := congrFun h (selector f)
    contradiction
  · have eq := congrArg (restrictNames (f:=f)) h
    change restrictNames (pack f true false a)=restrictNames (pack f true false b) at eq
    rwa [restrict_pack,restrict_pack,←Sum.inr.injEq] at eq

private theorem surjective (f : CNF) : Function.Surjective (fill f) := by
  intro a
  let b := restrictNames a.val
  have repack := pack_restrict f a.val
  have valid := a.property
  rw [←repack,eval_pack] at valid
  cases s : a.val (selector f) with
  | false =>
    have hv : evalCNF (assign f b) f=true := by simpa only [s,Bool.not_false,Bool.true_or,
      Bool.false_or,Bool.true_and] using valid
    refine ⟨.inl (⟨b,hv⟩,a.val (extra f)),Subtype.ext ?_⟩
    change pack f false (a.val (extra f)) b=a.val
    simpa only [s] using repack
  | true =>
    have ht : a.val (extra f)=false := by simpa [s] using valid
    refine ⟨.inr b,Subtype.ext ?_⟩
    change pack f true false b=a.val
    simpa only [s,ht] using repack

noncomputable def equivalence (f : CNF) : Branch f ≃ Sat (formula f) :=
  Equiv.ofBijective (fill f) ⟨injective f,surjective f⟩

theorem branch_count (f : CNF) : Fintype.card (Sat (formula f))=
    2*Fintype.card (Sat f)+2^Fintype.card (Var f) := by
  rw [←Fintype.card_congr (equivalence f)]
  simp [Branch,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityModels
