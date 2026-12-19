/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The fixed 160-tetrahedron pairing gives exact cyclic stars and ordered endpoint fibers. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualLowerMargin
import Mathlib.Logic.Relation
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.LiteralCarrierEdgeStars
open CFMPMixedSplice (orbitRows faceMove pairs)
open CFMPPositiveCore (sectors)

def seam (a b t : Nat) := if t < 80 then b else a
def reverseSeam (a b t : Nat) := if t < 80 then a else b

def closedSucc (w : List Nat) := w.drop 1 ++ w.take 1

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def endpoints (a b : Nat) := ([0,1,2,3] : List Nat).filter (fun v => v != a && v != b)

def endpointFlags (a b : Nat) (w : List Nat) : List (Nat × Nat) :=
  (endpoints a b).flatMap fun v => w.map (fun t => (t,v))

def endpointStep (f : Nat) (tv : Nat × Nat) : Nat × Nat := (faceMove f tv.1,tv.2)

def endpointAudit (a b : Nat) (r : List Nat) : Bool :=
  let w := sectors (a,b,r)
  let e := endpoints a b
  let fw := endpointFlags a b w
  (e.length == 2) && (fw.eraseDups.length == 2*w.length) &&
    (e.all fun v => (w.zip (closedSucc w)).all fun (t,u) =>
      endpointStep (seam a b t) (t,v) == (u,v) &&
      endpointStep (reverseSeam a b u) (u,v) == (t,v))

private theorem consecutive_endpoint_flags :
    (orbitRows.all fun (a,b,r) => endpointAudit a b r) = true := by decide

/-- A seam relation on the endpoint flags of one explicit sorted star.
Its edge is an actual forward seam move, with both sectors in the star. -/
def EndpointSeam (a b : Nat) (w : List Nat) (x y : Nat × Nat) : Prop :=
  (x.1,y.1) ∈ w.zip (closedSucc w) ∧ x.2 ∈ endpoints a b ∧
    endpointStep (seam a b x.1) x = y

private theorem consecutive_mem_zip (w : List Nat) (i : ℕ)
    (hi : i+1 < w.length) : (w[i]'(by omega),w[i+1]) ∈ w.zip (closedSucc w) := by
  have hdrop : i < (w.drop 1).length := by simp; omega
  have happ : i < (closedSucc w).length := by
    unfold closedSucc
    simp
    omega
  have hz : i < (w.zip (closedSucc w)).length := by
    simp
    exact ⟨by omega,happ⟩
  have hg := List.getElem_mem (l := w.zip (closedSucc w)) (n := i) hz
  rw [List.getElem_zip] at hg
  have hget : (closedSucc w)[i] = w[i+1] := by
    change (w.drop 1 ++ w.take 1)[i]'(by simp; omega) = w[i+1]
    rw [List.getElem_append_left hdrop, List.getElem_drop]
    congr 1
    omega
  rw [hget] at hg
  exact hg

/-- Within a given literal owner row, the generated combinatorial
seam relation identifies two endpoint flags exactly when their
complementary vertex labels agree. -/
theorem actual_endpoint_fibers (a b : Nat) (r : List Nat)
    (hrow : (a,b,r) ∈ orbitRows) (t u v z : Nat)
    (ht : t ∈ sectors (a,b,r)) (hu : u ∈ sectors (a,b,r))
    (hv : v ∈ endpoints a b) (hz : z ∈ endpoints a b) :
    Relation.EqvGen (EndpointSeam a b (sectors (a,b,r))) (t,v) (u,z) ↔ v = z := by
  let w := sectors (a,b,r)
  let rel := EndpointSeam a b w
  change Relation.EqvGen rel (t,v) (u,z) ↔ v = z
  constructor
  · intro h
    have hs {x y : Nat × Nat} (hxy : Relation.EqvGen rel x y) : x.2 = y.2 := by
      induction hxy with
      | rel x y hxy =>
        have h := congrArg Prod.snd (show endpointStep (seam a b x.1) x = y from hxy.2.2)
        exact h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hs h
  · intro h
    subst z
    have hcheck := List.all_eq_true.mp consecutive_endpoint_flags (a,b,r) hrow
    unfold endpointAudit at hcheck
    change ((endpoints a b).length == 2 &&
      (endpointFlags a b w).eraseDups.length == 2*w.length &&
      ((endpoints a b).all fun c => (w.zip (closedSucc w)).all fun (x,y) =>
        endpointStep (seam a b x) (x,c) == (y,c) &&
        endpointStep (reverseSeam a b y) (y,c) == (x,c))) = true at hcheck
    simp only [Bool.and_eq_true] at hcheck
    have ha := List.all_eq_true.mp hcheck.2 v hv
    have hstep (i : ℕ) (hi : i+1<w.length) :
        rel (w[i]'(by omega),v) (w[i+1],v) := by
      have hm := consecutive_mem_zip w i hi
      have he := List.all_eq_true.mp ha _ hm
      exact ⟨hm,hv,beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).1⟩
    obtain ⟨ti,ht'⟩ := List.get_of_mem ht
    obtain ⟨ui,hu'⟩ := List.get_of_mem hu
    have hnon : 0 < w.length := ti.isLt |> Nat.zero_lt_of_lt
    have path (i : ℕ) (hi : i < w.length) :
        Relation.EqvGen rel (w[0]'hnon,v) (w[i],v) := by
      induction i with
      | zero => exact Relation.EqvGen.refl _
      | succ i ih =>
        exact Relation.EqvGen.trans _ _ _ (ih (by omega))
          (Relation.EqvGen.rel _ _ (hstep i hi))
    have h₁ := path ti.val ti.isLt
    have h₂ := path ui.val ui.isLt
    change w[ti.val] = t at ht'
    change w[ui.val] = u at hu'
    rw [ht'] at h₁
    rw [hu'] at h₂
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.LiteralCarrierEdgeStars
