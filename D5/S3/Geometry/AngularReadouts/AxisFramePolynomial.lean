/- GID: D5/S3/Geometry/AngularReadouts/AxisFramePolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AxisFramePolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With independent rational variables in every frame the native rectangular sum has a division-free circuit bounded by the frame count and the two smaller coordinate bounds. -/
import D5.S3.Geometry.AngularReadouts.AxisRaySums
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final.CClasses

namespace D5.S3.Geometry.AngularReadouts.AxisFramePolynomial
open AxisRaySums SectionRaySeeds QuotientRayWalk SparsePinnedRay SparseSlotOrientations
open IntervalTape BlueprintRayAddress IntervalSlotReader IntervalBlueprintSlots
open FreeSlotPolynomial (Name name)
open MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

/-- After orienting the box, a successful ray needs at most this much room on the long axis. -/
def headBound (n y z : ℕ) := (3*n+1)*(y+z)

theorem head_le (ps : Pins n) (ws : List Window) (c : Fin 3) {b p : Ray}
    (box : p≤b) (yes : verify ps ws c p=true) : p.1≤headBound n b.2.1 b.2.2 := by
  obtain ⟨mem,w,_,fit,back⟩ := verified_seed ps ws c box yes
  obtain ⟨_,x,y,z⟩ := (in_section ..).mp mem
  let q := remainder p
  have xq : q.1≤b.2.1+b.2.2 := x.trans (Nat.add_le_add y z)
  have mult := Nat.mul_le_mul (show ones p≤3*n by omega) (Nat.add_le_add y z)
  have coord := congrArg Prod.fst back
  change q.1+ones p*(q.2.1+q.2.2)=p.1 at coord
  change ones p*(q.2.1+q.2.2)≤3*n*(b.2.1+b.2.2) at mult
  rw [headBound,Nat.succ_mul]
  omega

def clipped (n : ℕ) (b : Ray) : Ray := (min b.1 (headBound n b.2.1 b.2.2),b.2)

theorem clip_sum {R : Type*} [AddCommMonoid R] (f : List Gate → R) (ps : Pins n) (ws : List Window)
    (c : Fin 3) (b : Ray) :
    ∑ p ∈ Finset.Iic (clipped n b), score f ps ws c p = ∑ p ∈ Finset.Iic b, score f ps ws c p := by
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨x,yz⟩ := Finset.mem_Iic.mp hp
    exact Finset.mem_Iic.mpr ⟨x.trans (min_le_left ..),yz⟩
  · intro p hp outside
    have bound := Finset.mem_Iic.mp hp
    have bad : ¬verify ps ws c p=true := fun yes => outside (Finset.mem_Iic.mpr
      ⟨le_min bound.1 (head_le ps ws c bound yes),bound.2⟩)
    simp [score,bad]

abbrev Var (n : ℕ) := Fin n × Name

/-- The i-th frame reads its own table. Two equal slots at different frames give different variables. -/
noncomputable def term (n : ℕ) (gs : List Gate) : MvPolynomial (Var n) ℚ :=
  SlotWeightFilter.term (List.ofFn fun i : Fin n => fun s => X (i,name s)) (gs.map slot)

noncomputable def polynomial (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :=
  ∑ p ∈ Finset.Iic b, score (term n) ps ws c p

private theorem indexed {m : ℕ} (gs : List Gate) (len : gs.length=m) :
    ∃ a : Fin m → Gate, List.ofFn a=gs := by
  subst m
  exact ⟨_,List.ofFn_get gs⟩

theorem term_on {m : ℕ} (a : Fin m → Gate) : term m (List.ofFn a) = ∏ i, X (i,name (slot (a i))) := by
  rw [term,List.map_ofFn,FreeSlotPrefixSum.term_fn]; rfl

theorem specialize {R : Type*} [CommRing R] [Algebra ℚ R] (v : Var n → R) (ps : Pins n)
    (ws : List Window) (c : Fin 3) (b : Ray) :
    aeval v (polynomial ps ws c b) = ∑ p ∈ Finset.Iic b,
      score (fun gs => SlotWeightFilter.term (List.ofFn fun i : Fin n => fun s => v (i,name s))
        (gs.map slot)) ps ws c p := by
  rw [polynomial,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,eq,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    rw [eq] at yes ⊢
    rw [score_address _ _ _ _ _ len yes,score_address _ _ _ _ _ len yes]
    obtain ⟨a,rfl⟩ := indexed gs len
    simp only [term_on,map_prod,aeval_X,List.map_ofFn,FreeSlotPrefixSum.term_fn]
    rfl
  · simp [score,yes]

private theorem local_size (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    Nc.CSize (score (term n) ps ws c p) (2*n+1) n := by
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,eq,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    rw [eq] at yes ⊢
    rw [score_address _ _ _ _ _ len yes]
    obtain ⟨a,rfl⟩ := indexed gs len
    rw [term_on]
    simpa [Nat.mul_comm] using Nc.CSize.prod Finset.univ (fun i _ =>
      Nc.CSize.var (F:=ℚ) (i,name (slot (a i))))
  · simp only [score,ite_eq_right yes]
    simpa using (Nc.CSize.const (X:=Var n) (0:ℚ)).mono
      (s':=2*n+1) (d':=n) (by omega) (Nat.zero_le _)

def gatesBound (n y z : ℕ) := (headBound n y z+1)*((y+1)*(z+1))*(2*n+2)+1

theorem size (ps : Pins n) (ws : List Window) (c : Fin 3) (b : Ray) :
    let q := (orient c b).2
    Nc.CSize (polynomial ps ws c b) (gatesBound n q.2.1 q.2.2) n := by
  let q := (orient c b).2
  let d := (orient c b).1
  rw [polynomial,sum_orient,←clip_sum]
  have sz := Nc.CSize.sum (Finset.Iic (clipped n q)) (fun p _ => local_size ps ws d p)
  apply sz.mono _ le_rfl
  simp only [Finset.card_Iic_prod,Nat.card_Iic,clipped,gatesBound]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.succ_le_succ (min_le_right ..)))) _

end D5.S3.Geometry.AngularReadouts.AxisFramePolynomial
