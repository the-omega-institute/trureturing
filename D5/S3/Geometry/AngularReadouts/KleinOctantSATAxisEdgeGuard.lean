/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeGuard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeGuard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite-stack program checks both endpoint bounds and excludes loops by consuming one unit of the vertex budget per simultaneous countdown. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCycleWriter

import D5.S0.Computability.BinaryMachine.StackSimulation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeGuard
open Complexity StackProgram
open StackMachine (Registers set branch)
open KleinOctantSATAxisCycleWriter (unary)
set_option autoImplicit false

/-- The caller supplies two disposable endpoint counters in 3 and 4 and a vertex budget in 8. -/
def regs (a b v : ℕ) (r : Registers 8) : Registers 8 :=
  ![r 0,r 1,r 2,unary a,unary b,r 5,r 6,r 7,unary v]

abbrev Label := Bool × Fin 6

/-- The flag records that one endpoint expired before the other. Labels 0 through 3
    consume one unit of budget and probe both endpoints. Labels 4 and 5 halt. -/
def guard : Program 8 Label where
  start := (false,0)
  code label := match label with
    | (d,0) => .pop 8 (d,5) (d,1) (d,1)
    | (d,1) => .pop 3 (d,2) (d,3) (d,3)
    | (d,2) => .pop 4 (d,4) (true,0) (true,0)
    | (d,3) => .pop 4 (true,0) (d,0) (d,0)
    | (d,4) => .halt d
    | (_,5) => .halt false

def encoding := Encoding.bool.prod (Encoding.fin 5)

private theorem dec_budget (a b v : ℕ) (r : Registers 8) :
    set (regs a b v r) 8 (unary v).tail=regs a b v.pred r := by
  funext j; fin_cases j <;> cases v <;> rfl

private theorem dec_left (a b v : ℕ) (r : Registers 8) :
    set (regs a b v r) 3 (unary a).tail=regs a.pred b v r := by
  funext j; fin_cases j <;> cases a <;> rfl

private theorem dec_right (a b v : ℕ) (r : Registers 8) :
    set (regs a b v r) 4 (unary b).tail=regs a b.pred v r := by
  funext j; fin_cases j <;> cases b <;> rfl

private theorem pop_budget (a b v : ℕ) (r : Registers 8) (d : Bool) :
    step guard (d,0) (regs a b v r)=.inr ((d,if v=0 then 5 else 1),regs a b v.pred r) := by
  change Sum.inr (_,set _ 8 (unary v).tail)=_
  rw [dec_budget]
  cases v <;> rfl

private theorem pop_left (a b v : ℕ) (r : Registers 8) (d : Bool) :
    step guard (d,1) (regs a b v r)=.inr ((d,if a=0 then 2 else 3),regs a.pred b v r) := by
  change Sum.inr (_,set _ 3 (unary a).tail)=_
  rw [dec_left]
  cases a <;> rfl

private theorem pop_right (a b v : ℕ) (r : Registers 8) (d : Bool) (emptyLeft : Bool) :
    step guard (d,if emptyLeft then 2 else 3) (regs a b v r)=
    .inr ((if emptyLeft then (if b=0 then (d,4) else (true,0))
       else (if b=0 then (true,0) else (d,0))),regs a b.pred v r) := by
  cases emptyLeft <;> change Sum.inr (_,set _ 4 (unary b).tail)=_ <;> rw [dec_right] <;> cases b <;> rfl

/-- A full scan may return early. All registers outside the three counters are preserved. -/
theorem guard_run (v a b : ℕ) (d : Bool) (r : Registers 8) :
    ∃ t x y z, t≤3*v+2 ∧ x≤a ∧ y≤b ∧ z≤v ∧
      Exec guard (d,0) (regs a b v r) t
        (decide (a<v ∧ b<v ∧ (d=true ∨ a≠b)),regs x y z r) := by
  induction v generalizing a b d with
  | zero =>
    refine ⟨2,a,b,0,by omega,le_rfl,le_rfl,le_rfl,?_⟩
    exact .next (pop_budget a b 0 r d) (.halt (by simp [StackProgram.step,guard]))
  | succ v ih =>
    have one := pop_budget a b (v+1) r d
    have two := pop_left a b v r d
    cases a with
    | zero =>
      cases b with
      | zero =>
        refine ⟨4,0,0,v,by omega,le_rfl,le_rfl,by omega,?_⟩
        refine .next one (.next two (.next (pop_right 0 0 v r d true) (.halt ?_)))
        cases d <;> simp [StackProgram.step,guard]
      | succ b =>
        obtain ⟨t,x,y,z,ht,hx,hy,hz,run⟩ := ih 0 b true
        refine ⟨t+3,x,y,z,by omega,hx,by omega,by omega,?_⟩
        have e := Exec.next one (Exec.next two (Exec.next (pop_right 0 (b+1) v r d true) run))
        by_cases hb : b<v
        · simpa [hb,show 0<v by omega] using e
        · simpa [hb] using e
    | succ a =>
      cases b with
      | zero =>
        obtain ⟨t,x,y,z,ht,hx,hy,hz,run⟩ := ih a 0 true
        refine ⟨t+3,x,y,z,by omega,by omega,hy,by omega,?_⟩
        have e := Exec.next one (Exec.next two (Exec.next (pop_right a 0 v r d false) run))
        by_cases ha : a<v
        · simpa [ha,show 0<v by omega] using e
        · simpa [ha] using e
      | succ b =>
        obtain ⟨t,x,y,z,ht,hx,hy,hz,run⟩ := ih a b d
        refine ⟨t+3,x,y,z,by omega,by omega,by omega,by omega,?_⟩
        have e := Exec.next one (Exec.next two (Exec.next (pop_right a (b+1) v r d false) run))
        simpa using e

theorem compiled_guard (a b v : ℕ) (r : Registers 8) :
    ∃ t x y z, t≤3*v+2 ∧ x≤a ∧ y≤b ∧ z≤v ∧
      StackMachine.run (compile guard encoding) t ⟨encoding.encode guard.start,regs a b v r⟩ =
        some (decide (a<v ∧ b<v ∧ a≠b),regs x y z r) := by
  obtain ⟨t,x,y,z,ht,hx,hy,hz,e⟩ := guard_run v a b false r
  exact ⟨t,x,y,z,ht,hx,hy,hz,compile_exec encoding (q:=(false,0)) (p:=guard) (by simpa using e)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeGuard
