/- GID: D5/S3/Geometry/AngularReadouts/UnpinnedStarRadii
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnpinnedStarRadii
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For arbitrary mixed-star masks, enumerate five unsigned residues only at the distinct leaves without a named spoke and decide all remaining signs by parity. -/
import D5.S3.Geometry.AngularReadouts.MixedStarSolver

namespace D5.S3.Geometry.AngularReadouts.UnpinnedStarRadii
open MixedStarGaps MixedStarParity EdgeBlockPaths FreeSlotPolynomial PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

def holes (m : Mask) (ss : List (Spoke V)) : List V :=
  (ss.map Prod.snd).dedup.filter (fun v => (pin m ss 0 v).isNone)

theorem distinct (m : Mask) (ss : List (Spoke V)) : (holes m ss).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

private def liftRadius (i : Fin 5) : Fin 9 := ⟨i.val,by omega⟩
private def magnitude (x : Fin 9) : Fin 5 := ⟨min x.val (9-x.val),by omega⟩

private theorem representative : ∀ x : Fin 9,
    x = liftRadius (magnitude x) ∨ x = -liftRadius (magnitude x) := by decide

private def search (accept : (V → Fin 9) → Bool) : List V → (V → Fin 9) → Bool
  | [],r => accept r
  | v::vs,r => (List.finRange 5).any (fun d => search accept vs (Function.update r v (liftRadius d)))

private theorem sound (accept : (V → Fin 9) → Bool) (vs : List V) (r : V → Fin 9)
    (ok : search accept vs r = true) : ∃ t, accept t = true := by
  induction vs generalizing r with
  | nil => exact ⟨r,ok⟩
  | cons v vs ih =>
    obtain ⟨d,_,h⟩ := List.any_eq_true.mp ok
    exact ih _ h

private theorem reaches (accept : (V → Fin 9) → Bool) (vs : List V) (r t : V → Fin 9)
    (digit : V → Fin 5) (inside : ∀ v ∈ vs, t v = liftRadius (digit v))
    (outside : ∀ v ∉ vs, r v = t v) (ok : accept t = true) : search accept vs r = true := by
  induction vs generalizing r with
  | nil =>
    have eq : r=t := funext (fun v => outside v (by simp))
    simpa [search,eq] using ok
  | cons v vs ih =>
    apply List.any_eq_true.mpr
    refine ⟨digit v,by simp,ih _ (fun u hu => inside u (List.mem_cons_of_mem _ hu)) ?_⟩
    intro u hu
    by_cases h : u=v
    · subst u; simpa using (inside v (List.mem_cons_self ..)).symm
    · simpa [Function.update_of_ne h] using outside u (by simp [h,hu])

def test (m : Mask) (ss : List (Spoke V)) : Bool :=
  let qs := checks m ss 0 none
  search (fun r => MixedStarSolver.solve (qs.map (reduce r))) (holes m ss) (radius m ss)

theorem candidates (m : Mask) (ss : List (Spoke V)) :
    Fintype.card (Fin (holes m ss).length → Fin 5) = 5 ^ (holes m ss).length := by simp

theorem correct (m : Mask) (ss : List (Spoke V)) :
    test m ss = true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) := by
  rw [MixedStarGaps.native]
  let accept (r : V → Fin 9) := MixedStarSolver.solve ((checks m ss 0 none).map (reduce r))
  have atRadius (r : V → Fin 9) : accept r=true ↔
      ∃ f : V → Bool, ∀ q ∈ checks m ss 0 none, passes (fun v => signed (r v) (f v)) q := by
    simp only [accept,MixedStarSolver.solve_holds,List.forall_mem_map,readSign]
  constructor
  · intro yes
    obtain ⟨r,h⟩ := sound accept _ _ yes
    obtain ⟨f,ok⟩ := (atRadius r).mp h
    exact ⟨_,ok⟩
  · rintro ⟨c,ok⟩
    let digit (v : V) := magnitude (c v)
    let t (v : V) := if v ∈ holes m ss then liftRadius (digit v) else radius m ss v
    let f (v : V) := decide (c v ≠ t v)
    have agree (v : V) (mem : v ∈ ss.map Prod.snd) : signed (t v) (f v) = c v := by
      have both : c v=t v ∨ c v= -t v := by
        by_cases h : v ∈ holes m ss
        · simpa [t,h,digit] using representative (c v)
        · have named : pin m ss 0 v ≠ none := by simpa [holes,mem] using h
          cases hv : pin m ss 0 v with
          | none => simp [hv] at named
          | some s => simpa [t,h,radius,hv,step] using pin_ok m c ss 0 none ok v s hv
      by_cases same : c v=t v
      · simp [signed,f,same]
      · simpa [signed,f,same] using (both.resolve_left same).symm
    apply reaches accept (holes m ss) (radius m ss) t digit (fun v h => by simp [t,h])
      (fun v h => by simp [t,h])
    apply (atRadius t).mpr
    refine ⟨f,fun q hq => ?_⟩
    have eq (o : Option V) (which : o=q.src ∨ o=q.dst) :
        value (fun v => signed (t v) (f v)) o=value c o := by
      cases o with
      | none => rfl
      | some v =>
        have mem := vertices m ss 0 none q hq v (which.imp Eq.symm Eq.symm)
        exact agree v (mem.resolve_left (by simp))
    simpa only [passes,eq q.src (Or.inl rfl),eq q.dst (Or.inr rfl)] using ok q hq

end D5.S3.Geometry.AngularReadouts.UnpinnedStarRadii
