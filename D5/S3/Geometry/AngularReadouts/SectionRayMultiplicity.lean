/- GID: D5/S3/Geometry/AngularReadouts/SectionRayMultiplicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A variable transverse bound admits exponentially many distinct successful residuals even when both other coordinate bounds are one. -/
import D5.S3.Geometry.AngularReadouts.SectionRayDecision

namespace D5.S3.Geometry.AngularReadouts.SectionRayMultiplicity
open BlueprintRayAddress ProjectiveRayTerminal SectionRaySeeds CanonicalRayTerminal
set_option autoImplicit false

def point (k : ℕ) : Ray := (1,2*k+3,1)

private theorem reads (k n : ℕ) (fit : k+1≤n) :
    primitiveRead n (point k)=some (2 :: UnitWidthRay.raw (n-1) k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have tail := (UnitWidthRay.read_line t (2*k+1) (UnitWidthRay.raw t k)).mpr ⟨k,by omega,rfl,rfl⟩
  have peel₂ : peel (point k)=some (2,(2*k+1,1,1)) := by
    simp [point,peel,show ¬(2*k+3)+1<1 by omega,show 1+1<2*k+3 by omega]
  simpa only [Nat.succ_sub_one,primitiveRead,point,content,Nat.gcd_one_right,Nat.gcd_self,ite_true] using
    (show observe (t+1) (point k)=some (2::UnitWidthRay.raw t k) by
      rw [UnitWidthRay.nextRead,peel₂]
      simpa [primitiveRead,content] using congrArg (Option.map (2 :: ·)) tail)

theorem shortest_word (k : ℕ) : seed (point k)=some (2 :: List.replicate k 1) := by
  have pos : positive (point k) := by simp [point,positive]
  have seen := reads k (k+1) le_rfl
  rw [exact_read _ pos] at seen
  cases ok : seed (point k) with
  | none => simp [ok] at seen
  | some w =>
    simp only [ok,Option.bind_some,WidthTwoRays.pad,UnitWidthRay.raw,Nat.add_sub_cancel,
      Nat.sub_self,List.replicate_zero,List.append_nil] at seen
    split at seen <;> try contradiction
    have same := Option.some.inj seen
    have len : w.length=k+1 := by
      by_contra ne
      have hn : k+1-w.length≠0 := by omega
      have zero : (0 : Fin 4) ∈ w++List.replicate (k+1-w.length) 0 :=
        List.mem_append_right _ (List.mem_replicate.mpr ⟨hn,rfl⟩)
      rw [same] at zero
      simp at zero
    simpa [len] using congrArg some same

theorem many (b : ℕ) :
    ∃ f : Fin (2^b) → Ray, Function.Injective f ∧ ∀ i,
      f i ≤ ((1,2^(b+1)+1,1) : Ray) ∧ f i∈residuals (2^(b+1)+1) 1 ∧
      seed (f i)=some (2 :: List.replicate i.val 1) ∧
      ∀ c : Fin 3, SparsePinnedRay.verify (n:=2^b) ∅ [] c (f i)=true := by
  refine ⟨fun i => point i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    have coord := congrArg (fun p : Ray => p.2.1) eq
    change 2*i.val+3=2*j.val+3 at coord
    omega
  · intro i
    have hi := i.isLt
    have box : point i.val ≤ ((1,2^(b+1)+1,1) : Ray) := by
      change 1≤1 ∧ 2*i.val+3≤2^(b+1)+1 ∧ 1≤1
      rw [pow_succ]; omega
    refine ⟨box,(in_section ..).mpr ⟨?_,?_,box.2⟩,shortest_word _,?_⟩
    · simp [positive,point]
    · change 1≤2*i.val+3+1; omega
    · intro c
      let w : Word := 2 :: List.replicate i.val 1
      have pos : positive (point i.val) := by simp [positive,point]
      have fit : 3*0+(0 : Fin 3).val+w.length≤3*(2^b) := by simp [w]; omega
      have visible := SectionRayDecision.observes (n:=2^b) ∅ [] c pos (shortest_word i.val) 0 0 fit
      simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,QuotientRayWalk.extend,Nat.zero_mul,
        Prod.mk.eta] at visible
      exact visible.symm

end D5.S3.Geometry.AngularReadouts.SectionRayMultiplicity
