import NativeTransferInterval
namespace NativeTransferFinish
open NativeTransferInterval NativeTransferJet NativeTransferRoot NativeTransferBounds
open NativeTransferBox NativeTransferDiff NativeTransferClear NativeTransferFive
open NativeTransferSecond NativeTransferFirst NativeTransferSparse Metric
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

theorem vectors (z : E) (hz : z ∈ closedBall center radius) (i : Fin 2) (j : Fin 8) :
    |jac z ⟨i.val+9,by omega⟩ ⟨j.val+3,by omega⟩ -
      J ⟨i.val+9,by omega⟩ ⟨j.val+3,by omega⟩| ≤ 1/5000 := by
  rw [vector z hz _ _ (by simp) (by simp)]
  obtain ⟨pa,pb,pc⟩ := budgets z hz
  obtain ⟨t,u,v,w,p,q,r,s⟩ := coords8 z hz
  have x := fourN.mul (((u.add v).add w).add NativeTransferInterval.one)
  have y := fourN.mul (((p.add q).add r).add s)
  fin_cases j
  · have d := (((u.sixB v w NativeTransferInterval.one).mul pb.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    norm_num [six] at e f
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f]
  · have d := (((t.mul (x.add ((num 2).mul u))).mul pb.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    norm_num [six] at e f
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f]
  · have d := (((t.mul (x.add ((num 8).mul v))).mul pb.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    norm_num [six] at e f
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f]
  · have d := (((t.mul (x.add ((num 14).mul w))).mul pb.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    norm_num [six] at e f
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f]
  · have d := (((y.add ((num 2).mul p)).mul pa.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    have k := (((two.mul (p.add two)).mul pa.sq).mul pb.sq).bounds
    norm_num [six] at e f k
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f,k]
  · have d := (((y.add ((num 8).mul q)).mul pa.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    have k := (((two.mul (q.add two)).mul pa.sq).mul pb.sq).bounds
    norm_num [six] at e f k
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f,k]
  · have d := (((y.add ((num 14).mul r)).mul pa.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    have k := (((two.mul (r.add two)).mul pa.sq).mul pb.sq).bounds
    norm_num [six] at e f k
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f,k]
  · have d := (((y.add ((num 20).mul s)).mul pa.sq).mul pc.sq)
    have e := (root3.mul d).bounds
    have f := d.bounds
    have k := (((two.mul (s.add two)).mul pa.sq).mul pb.sq).bounds
    norm_num [six] at e f k
    fin_cases i <;> norm_num [slopeV,g,h5,total,ca,cb,axis,J,V,abs_le,six] <;>
      constructor <;> linarith only [e,f,k]

theorem params (z : E) (hz : z ∈ closedBall center radius) (i j : Fin 2) :
    |jac z ⟨i.val+9,by omega⟩ ⟨j.val,by omega⟩ -
      J ⟨i.val+9,by omega⟩ ⟨j.val,by omega⟩| ≤ 1/5000 := by
  rw [param z hz _ _ (by simp) j.isLt]
  obtain ⟨pa,pb,pc⟩ := budgets z hz
  obtain ⟨t,u,v,w,p,q,r,s⟩ := coords8 z hz
  have x := t.mul (u.sixB v w NativeTransferInterval.one)
  have y := p.sixB q r s
  have d := p.fourB q r s
  have f := (x.mul (two.mul pb)).mul pc.sq
  have g := (x.mul pb.sq).mul (two.mul pc)
  have h := (y.mul (two.mul pa)).mul pc.sq
  have k := (y.mul pa.sq).mul (two.mul pc)
  have m := (d.mul (two.mul pa)).mul pb.sq
  have n := (d.mul pa.sq).mul (two.mul pb)
  fin_cases i <;> fin_cases j
  · have t0 := (root3.mul f).bounds
    have t1 := g.bounds
    have t2 := (root3.mul h).bounds
    have t3 := (root3.mul k).bounds
    have t4 := m.bounds
    have t5 := (root3.mul n).bounds
    norm_num [six,four] at t0 t1 t2 t3 t4 t5
    norm_num [slopeP,ca,cb,A,B5,C5,six,four,db,slopeA,axis,J,V,abs_le]
    constructor <;> linarith only [t0,t1,t2,t3,t4,t5]
  · have t0 := f.bounds
    have t1 := g.bounds
    have t2 := (root3.mul (root3.mul h)).bounds
    have t3 := (root3.mul k).bounds
    have t4 := (root3.mul m).bounds
    have t5 := n.bounds
    norm_num [six,four] at t0 t1 t2 t3 t4 t5
    norm_num [slopeP,ca,cb,A,B5,C5,six,four,db,slopeA,axis,J,V,abs_le]
    constructor <;> linarith only [t0,t1,t2,t3,t4,t5]
  · have t0 := (root3.mul (root3.mul f)).bounds
    have t1 := (root3.mul g).bounds
    have t2 := h.bounds
    have t3 := k.bounds
    have t4 := m.bounds
    have t5 := (root3.mul n).bounds
    norm_num [six,four] at t0 t1 t2 t3 t4 t5
    norm_num [slopeP,ca,cb,A,B5,C5,six,four,db,slopeA,axis,J,V,abs_le]
    constructor <;> linarith only [t0,t1,t2,t3,t4,t5]
  · have t0 := (root3.mul f).bounds
    have t1 := (root3.mul g).bounds
    have t2 := (root3.mul h).bounds
    have t3 := k.bounds
    have t4 := (root3.mul m).bounds
    have t5 := n.bounds
    norm_num [six,four] at t0 t1 t2 t3 t4 t5
    norm_num [slopeP,ca,cb,A,B5,C5,six,four,db,slopeA,axis,J,V,abs_le]
    constructor <;> linarith only [t0,t1,t2,t3,t4,t5]

theorem unique :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferSecond.remaining
  intro z hz i j hi hj
  by_cases h : j.val < 2
  · have e := params z hz ⟨i.val-9,by omega⟩ ⟨j.val,h⟩
    simpa only [Nat.sub_add_cancel hi,Fin.eta] using e
  have h3 : 3 ≤ j.val := by
    have e : j.val ≠ 2 := fun he => hj (Fin.ext he)
    omega
  have e := vectors z hz ⟨i.val-9,by omega⟩ ⟨j.val-3,by omega⟩
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel h3,Fin.eta] using e

#print axioms params
#print axioms unique
#print axioms vectors
end
end NativeTransferFinish
