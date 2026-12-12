/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Mode
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Mode. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.Points

noncomputable section

open Set

namespace Pineda42339

namespace Pendants

def atIndex {k : ℝ} : {ls : List ℝ} → Pendants k ls →
    (i : Fin ls.length) → CauchyEdge k ls[i]
  | _ :: _, .cons e p, i => Fin.cases e (fun j => atIndex p j) i

theorem matches_atIndex {k U : ℝ} {ls : List ℝ} (p : Pendants k ls)
    (hm : p.satisfies U) (i : Fin ls.length) :
    (p.atIndex i).value 0 = U ∧ (p.atIndex i).velocity ls[i] = 0 := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons l ls e p ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hm.1, hm.2.1⟩
      · exact ih hm.2.2 j

theorem velocitySum_eq_sum {k : ℝ} {ls : List ℝ} (p : Pendants k ls) :
    p.velocitySum = ∑ i : Fin ls.length, (p.atIndex i).velocity 0 := by
  induction p with
  | nil => simp [velocitySum]
  | @cons l ls e p ih =>
      change (Pendants.cons e p).velocitySum = ∑ i : Fin (ls.length + 1), ((Pendants.cons e p).atIndex i).velocity 0
      rw [Fin.sum_univ_succ]
      change e.velocity 0 + p.velocitySum = e.velocity 0 + _
      rw [ih]
      rfl

theorem allZero_of_forall {k : ℝ} {ls : List ℝ} (p : Pendants k ls)
    (hz : ∀ (i : Fin ls.length) t, t ∈ Icc 0 ls[i] → (p.atIndex i).value t = 0) :
    p.allZero := by
  induction p with
  | nil => trivial
  | @cons l ls e p ih =>
      exact ⟨fun t ht => hz 0 t ht, ih (fun i t ht => hz i.succ t ht)⟩

end Pendants

namespace CauchyEdge

theorem pendant_value_eq {k l U : ℝ} (e : CauchyEdge k l)
    (hl : 0 < l) (hc : Real.cos (k * l) ≠ 0)
    (hU : e.value 0 = U) (hN : e.velocity l = 0) {t : ℝ} (ht : t ∈ Icc 0 l) :
    e.value t = U * Real.cos (k * (l - t)) / Real.cos (k * l) := by
  have hend := congrArg Prod.snd (e.state_eq_profile hl ⟨hl.le, le_rfl⟩)
  change e.velocity l = (edgeProfile k (e.value 0, e.velocity 0) l).2 at hend
  rw [hN, hU] at hend
  have hstart : e.state 0 = (U, -(Real.tan (k * l) * U)) :=
    Prod.ext hU ((pendant_neumann_iff hc).mp hend.symm)
  have heq := congrArg Prod.fst (e.state_eq_profile hl ht)
  rw [hstart] at heq
  change e.value t = (edgeProfile k (U, -(Real.tan (k * l) * U)) t).1 at heq
  rw [heq]
  simp only [edgeProfile, rotate, mul_sub, Real.cos_sub, Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

end CauchyEdge

/-- Edge interval representatives. The endpoint identifications are encoded by
the continuity conditions in a mode; Fin indices retain distinct equal-length legs. -/
inductive ModePoint (last : ℝ) : List Attachment → Type
  | spine {xs : List Attachment} : SpineCut last xs → ModePoint last xs
  | pendant {g : ℝ} {ls : List ℝ} {rest : List Attachment}
      (hg : 0 ≤ g) (i : Fin ls.length) (s : ℝ) (hs : s ∈ Icc 0 ls[i]) :
      ModePoint last ((g, ls) :: rest)
  | later {g : ℝ} {ls : List ℝ} {rest : List Attachment}
      (p : ModePoint last rest) : ModePoint last ((g, ls) :: rest)

namespace ModePoint

variable {last k : ℝ} {xs : List Attachment}

def cut : {xs : List Attachment} → ModePoint last xs → SpineCut last xs
  | _, .spine p => p
  | _, .pendant hg _ _ _ => .here _ ⟨hg, le_rfl⟩
  | _, .later p => .next p.cut

def position (p : ModePoint last xs) : ℝ := p.cut.coordinate

/-- Length and position of the pendant, if the representative lies on one. -/
def pendantData : {xs : List Attachment} → ModePoint last xs → Option (ℝ × ℝ)
  | _, .spine _ => none
  | _, @pendant _ _ ls _ _ i s _ => some (ls[i], s)
  | _, .later p => p.pendantData

def depth (p : ModePoint last xs) : ℝ := p.pendantData.elim 0 Prod.snd

/-- An indexed pendant's identity, independent of position along its interval. -/
def pendantIndex : {xs : List Attachment} → ModePoint last xs → Option (ℕ × ℕ)
  | _, .spine _ => none
  | _, .pendant _ i _ _ => some (0, i.val)
  | _, .later p => p.pendantIndex.map (fun a => (a.1 + 1, a.2))

def pathDistance (p q : ModePoint last xs) : ℝ :=
  if p.position = q.position ∧ p.pendantIndex = q.pendantIndex
  then |p.depth - q.depth|
  else p.depth + |q.position - p.position| + q.depth

def IsTipToward (p : ModePoint last xs) (x : ℝ) : Prop :=
  match p.pendantData with
  | none => x = 0
  | some (l, s) => s = l ∧ l = x

theorem depth_eq_of_isTipToward (p : ModePoint last xs) {x : ℝ}
    (h : p.IsTipToward x) : p.depth = x := by
  unfold IsTipToward at h
  unfold depth
  cases hp : p.pendantData with
  | none => simpa [hp] using (show x = 0 by simpa [hp] using h).symm
  | some a =>
      obtain ⟨l, s⟩ := a
      have hh : s = l ∧ l = x := by simpa [hp] using h
      exact hh.1.trans hh.2

end ModePoint

namespace SpinalMode

variable {last k : ℝ} {xs : List Attachment}

def cutState : {xs : List Attachment} → SpinalMode k last xs → SpineCut last xs → State
  | _, .finish e, .final t _ => e.state t
  | _, .cons e _ _, .here t _ => e.state t
  | _, .cons _ _ m, .next p => m.cutState p

def valueAt : {xs : List Attachment} → SpinalMode k last xs → ModePoint last xs → ℝ
  | _, m, .spine p => (m.cutState p).1
  | _, .cons _ ps _, .pendant _ i s _ => (ps.atIndex i).value s
  | _, .cons _ _ m, .later p => m.valueAt p

def lastCut (hlast : 0 ≤ last) : (xs : List Attachment) → SpineCut last xs
  | [] => .final last ⟨hlast, le_rfl⟩
  | _ :: xs => .next (lastCut hlast xs)

def firstCut (hlast : 0 ≤ last) (hg : ∀ e ∈ xs, 0 ≤ e.1) : SpineCut last xs :=
  match xs with
  | [] => .final 0 ⟨le_rfl, hlast⟩
  | (g, ls) :: _ => .here 0 ⟨le_rfl, hg (g, ls) (by simp)⟩

theorem lastCut_left (hlast : 0 ≤ last) :
    (lastCut hlast xs).left = (last, xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨g, ls⟩
      change Layout.prepend g ls (lastCut hlast xs).left = _
      rw [ih]
      rfl

theorem firstCut_state (m : SpinalMode k last xs) (hlast : 0 ≤ last)
    (hg : ∀ e ∈ xs, 0 ≤ e.1) : m.cutState (firstCut hlast hg) = m.initial := by
  cases m <;> rfl

theorem tail_initial_eq {g : ℝ} {ls : List ℝ} {rest : List Attachment}
    (e : CauchyEdge k g) (ps : Pendants k ls) (m : SpinalMode k last rest)
    (hm : (SpinalMode.cons e ps m).satisfies) (hg : 0 < g)
    (hl : ∀ l ∈ ls, 0 < l) (hc : ∀ l ∈ ls, Real.cos (k * l) ≠ 0) :
    m.initial = step (k * g) (coefficient ls k) (e.state 0) := by
  obtain ⟨hv, hp, hs, _⟩ := hm
  rw [ps.velocitySum_eq hp hl hc] at hs
  have hend := e.state_eq_profile hg ⟨hg.le, le_rfl⟩
  rw [step, ← show e.state g = rotate (k * g) (e.state 0) from hend]
  exact Prod.ext hv (by change m.initial.2 = e.velocity g + coefficient ls k * e.value g; linarith)

theorem cutState_eq_run (m : SpinalMode k last xs) (p : SpineCut last xs)
    (hm : m.satisfies) (hlast : 0 < last) (hg : ∀ e ∈ xs, 0 < e.1)
    (hl : ∀ e ∈ xs, ∀ l ∈ e.2, 0 < l)
    (hc : ∀ e ∈ xs, ∀ l ∈ e.2, Real.cos (k * l) ≠ 0) :
    m.cutState p = p.left.run k m.initial := by
  induction m with
  | finish e =>
      cases p with
      | final t ht => exact e.state_eq_profile hlast ht
  | @cons g ls rest e ps m ih =>
      cases p with
      | here t ht => exact e.state_eq_profile (hg (g, ls) (by simp)) ht
      | next p =>
          change m.cutState p = p.left.run k (step (k * g) (coefficient ls k) (e.state 0))
          rw [← tail_initial_eq e ps m hm (hg (g, ls) (by simp))
            (hl (g, ls) (by simp)) (hc (g, ls) (by simp))]
          exact ih p hm.2.2.2 (fun a ha => hg a (by simp [ha]))
            (fun a ha => hl a (by simp [ha])) (fun a ha => hc a (by simp [ha]))

def profileValue (k U : ℝ) : Option (ℝ × ℝ) → ℝ
  | none => U
  | some (l, s) => U * Real.cos (k * (l - s)) / Real.cos (k * l)

theorem valueAt_eq_profile (m : SpinalMode k last xs) (p : ModePoint last xs)
    (hm : m.satisfies) (hl : ∀ e ∈ xs, ∀ l ∈ e.2, 0 < l)
    (hc : ∀ e ∈ xs, ∀ l ∈ e.2, Real.cos (k * l) ≠ 0) :
    m.valueAt p = profileValue k (m.cutState p.cut).1 p.pendantData := by
  induction p with
  | spine p => cases m <;> rfl
  | @pendant g ls rest hg i s hs =>
      cases m with
      | cons e ps m =>
          obtain ⟨hU, hN⟩ := ps.matches_atIndex hm.2.1 i
          exact (ps.atIndex i).pendant_value_eq
            (hl (g, ls) (by simp) _ (List.getElem_mem i.isLt))
            (hc (g, ls) (by simp) _ (List.getElem_mem i.isLt)) hU hN hs
  | later p ih =>
      cases m with
      | cons e ps m =>
          exact ih m hm.2.2.2 (fun a ha => hl a (by simp [ha])) (fun a ha => hc a (by simp [ha]))

end SpinalMode

/-- At each attachment, each pendant fits in both distances to the spine ends. -/
def FitsAlong (D : ℝ) (start : ℝ) : List Attachment → Prop
  | [] => True
  | (g, ls) :: rest =>
      (∀ l ∈ ls, 0 < l ∧ l ≤ start + g ∧ l ≤ D - (start + g)) ∧ FitsAlong D (start + g) rest

namespace FitsAlong

theorem fits {D x : ℝ} {xs : List Attachment} (h : FitsAlong D x xs) : Fits D xs := by
  induction xs generalizing x with
  | nil => simp [Fits]
  | cons a xs ih =>
      rcases a with ⟨g, ls⟩
      intro e he l hl
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨hpos, hL, hR⟩ := h.1 l hl
        exact ⟨hpos, by linarith⟩
      · exact ih h.2 e he l hl

theorem pendant_bounds {last D x : ℝ} {xs : List Attachment} (h : FitsAlong D x xs)
    (p : ModePoint last xs) {l s : ℝ} (hp : p.pendantData = some (l, s)) :
    0 < l ∧ l ≤ x + p.position ∧ l ≤ D - (x + p.position) ∧ s ∈ Icc 0 l := by
  induction p generalizing x with
  | spine cut => simp [ModePoint.pendantData] at hp
  | @pendant g ls rest hg i t ht =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj hp
      exact ⟨(h.1 _ (List.getElem_mem i.isLt)).1, (h.1 _ (List.getElem_mem i.isLt)).2.1,
        (h.1 _ (List.getElem_mem i.isLt)).2.2, ht⟩
  | @later g ls rest p ih =>
      obtain ⟨hl, hL, hR, hs⟩ := ih h.2 hp
      change 0 < l ∧ l ≤ x + (g + p.position) ∧ l ≤ D - (x + (g + p.position)) ∧ _
      exact ⟨hl, by linarith, by linarith, hs⟩

end FitsAlong
end Pineda42339
