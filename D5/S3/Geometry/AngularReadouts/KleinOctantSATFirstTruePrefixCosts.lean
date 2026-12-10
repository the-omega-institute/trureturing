/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixCosts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePrefixCosts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sum certified bit-level probe executions along exactly the distinct-prefix schedule used by the edge counter. Bound the probe component in terms of clause width and the original unary CNF length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixCosts
open Complexity SAT
open KleinOctantSATFirstTruePrefixMachine (fields bank program readout realizes_probe)
open KleinOctantSATFirstTrueRowCounter (probe scan countRow)
open StackProgram (Exec)
set_option autoImplicit false

/-- Each link is an actual register-machine execution. The sum charges these links only. -/
inductive Trace : Clause → Clause → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | done (seen : Clause) (j e : ℕ) : Trace [] seen j e e 0 0
  | next {l : Literal} {c seen : Clause} {j e total t u visits : ℕ} {out : StackMachine.Registers 6}
      (run : Exec program program.start (bank [] l.var 0 0 0 (fields seen)) t (true,out))
      (rest : let h := readout out l.positive
        Trace c (if h.same then seen else l::seen) (j+1)
          (e+j+(h.size+(if h.opposite then 0 else 1))) total u visits) :
      Trace (l::c) seen j e total (t+u) ((readout out l.positive).size+visits)

def budget : Clause → Clause → ℕ
  | [],_ => 0
  | l::c,seen => 10*(fields seen).length+8+budget c (if l∈seen then seen else l::seen)

theorem trace_scan (c seen : Clause) (j e visits : ℕ) :
    ∃ t k, t≤budget c seen ∧ Trace c seen j e (scan c seen j e visits).1 t k ∧
      (scan c seen j e visits).2=visits+k := by
  induction c generalizing seen j e visits with
  | nil => exact ⟨0,0,by rfl,.done seen j e,rfl⟩
  | cons l c ih =>
    let h := probe l seen
    let next := if h.same then seen else l::seen
    let edges := e+j+(h.size+(if h.opposite then 0 else 1))
    obtain ⟨t,out,ht,run,read,_,_⟩ := realizes_probe seen l
    obtain ⟨u,k,hu,rest,v⟩ := ih next (j+1) edges (visits+h.size)
    have same : h.same=decide (l∈seen) := by simp [h,KleinOctantSATFirstTrueRowCounter.probe_spec]
    have eq : next=(if l∈seen then seen else l::seen) := by simp only [next,same,decide_eq_true_eq]
    rw [eq] at hu
    refine ⟨t+u,h.size+k,by change t+u ≤ 10*(fields seen).length+8+_; omega,?_,?_⟩
    · have tr := Trace.next (c:=c) (j:=j) (e:=e) run (by rw [read]; exact rest)
      rw [read] at tr
      exact tr
    · change (scan c next (j+1) edges (visits+h.size)).2=visits+(h.size+k)
      omega

private theorem budget_le (c seen : Clause) (B : ℕ) (fits : (fields seen).length+(fields c).length≤B) :
    budget c seen ≤ c.length*(10*B+8) := by
  induction c generalizing seen with
  | nil => simp [budget]
  | cons l c ih =>
    have consLen (cs : Clause) : (fields (l::cs)).length=(encodeLiteral l).length+(fields cs).length := List.length_append
    rw [consLen] at fits
    have stay : (fields seen).length+(fields c).length ≤ B := by omega
    have insert : (fields (l::seen)).length+(fields c).length ≤ B := by rw [consLen]; omega
    have hs : (fields seen).length ≤ B := by omega
    have hb := ih (if l∈seen then seen else l::seen) (by split_ifs <;> assumption)
    simp only [budget,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem row (c : Clause) : ∃ t, Trace c [] 0 0 (countRow c).1 t (countRow c).2 ∧
    t ≤ c.length*(10*(fields c).length+8) := by
  obtain ⟨t,k,ht,trace,hk⟩ := trace_scan c [] 0 0 0
  change (countRow c).2=0+k at hk
  rw [Nat.zero_add] at hk
  exact ⟨t,hk ▸ trace,ht.trans (budget_le c [] _ (by simp [fields,writeValues]))⟩

theorem formula_budget (f : CNF) (w : ℕ) (width : ∀ c∈f, c.length≤w) :
    (f.map (fun c => budget c [])).sum ≤ 10*w*(SAT.encode f).length+8*f.flatten.length := by
  induction f with
  | nil => simp
  | cons c f ih =>
    have hb := budget_le c [] (fields c).length (by simp [fields,writeValues])
    have hc := width c (by simp)
    have hf := ih (fun x hx => width x (List.mem_cons_of_mem _ hx))
    have source := SATBounds.encode_cons_length c f
    have bits : (fields c).length≤(encodeClause c).length := by simp [fields,encodeClause,writeList]
    have product := Nat.mul_le_mul_right (10*(fields c).length) hc
    have bw := Nat.mul_le_mul_left (10*w) bits
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
    nlinarith only [hb,hf,source,product,bw,Nat.zero_le w]

/-- Collect a run for each clause and sum their register instruction counts. -/
theorem formula_runs (f : CNF) (w : ℕ) (width : ∀ c∈f, c.length≤w) : ∃ times : List ℕ,
    List.Forall₂ (fun c t => Trace c [] 0 0 (countRow c).1 t (countRow c).2) f times ∧
    times.sum≤10*w*(SAT.encode f).length+8*f.flatten.length := by
  have build (g : CNF) : ∃ ts : List ℕ,
      List.Forall₂ (fun c t => Trace c [] 0 0 (countRow c).1 t (countRow c).2) g ts ∧
      ts.sum≤(g.map (fun c => budget c [])).sum := by
    induction g with
    | nil => exact ⟨[],.nil,by rfl⟩
    | cons c g ih =>
      obtain ⟨t,k,ht,h,hk⟩ := trace_scan c [] 0 0 0
      change (countRow c).2=0+k at hk
      rw [Nat.zero_add] at hk
      obtain ⟨ts,tail,hs⟩ := ih
      exact ⟨t::ts,.cons (hk ▸ h) tail,Nat.add_le_add ht hs⟩
  obtain ⟨ts,h,ht⟩ := build f
  exact ⟨ts,h,ht.trans (formula_budget f w width)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePrefixCosts
