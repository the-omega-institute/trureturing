/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Kirchhoff
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Kirchhoff. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Edge
import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Shooting

noncomputable section

open Set

namespace Pineda42339

/-- An interval with the actual differential equations for `u` and `-u'/k`. -/
structure CauchyEdge (k l : ℝ) where
  value : ℝ → ℝ
  velocity : ℝ → ℝ
  valueDeriv : ∀ t ∈ Icc 0 l, HasDerivWithinAt value (-k * velocity t) (Icc 0 l) t
  velocityDeriv : ∀ t ∈ Icc 0 l, HasDerivWithinAt velocity (k * value t) (Icc 0 l) t

namespace CauchyEdge

def state {k l : ℝ} (e : CauchyEdge k l) (t : ℝ) : State :=
  (e.value t, e.velocity t)

def ofState (k l : ℝ) (z : State) : CauchyEdge k l where
  value := fun t => (edgeProfile k z t).1
  velocity := fun t => (edgeProfile k z t).2
  valueDeriv := fun t _ => (hasDerivAt_edge_value k z t).hasDerivWithinAt
  velocityDeriv := fun t _ => (hasDerivAt_edge_velocity k z t).hasDerivWithinAt

@[simp] theorem ofState_start (k l : ℝ) (z : State) : (ofState k l z).state 0 = z := by
  change edgeProfile k z 0 = z
  simp

theorem state_eq_profile {k l : ℝ} (e : CauchyEdge k l) (hl : 0 < l)
    {t : ℝ} (ht : t ∈ Icc 0 l) : e.state t = edgeProfile k (e.state 0) t :=
  cauchy_solution_eq_rotation hl e.value e.velocity e.valueDeriv e.velocityDeriv t ht

end CauchyEdge

/-- The indices distinguish physical pendant intervals even at repeated lengths. -/
inductive Pendants (k : ℝ) : List ℝ → Type
  | nil : Pendants k []
  | cons {l : ℝ} {ls : List ℝ} (edge : CauchyEdge k l) (tail : Pendants k ls) :
      Pendants k (l :: ls)

namespace Pendants

def velocitySum {k : ℝ} : {ls : List ℝ} → Pendants k ls → ℝ
  | _, .nil => 0
  | _, .cons edge tail => edge.velocity 0 + velocitySum tail

def satisfies {k : ℝ} : {ls : List ℝ} → Pendants k ls → ℝ → Prop
  | _, .nil, _ => True
  | l :: _, .cons edge tail, U => edge.value 0 = U ∧ edge.velocity l = 0 ∧ satisfies tail U

def allZero {k : ℝ} : {ls : List ℝ} → Pendants k ls → Prop
  | _, .nil => True
  | l :: _, .cons edge tail => (∀ t ∈ Icc 0 l, edge.value t = 0) ∧ allZero tail

def ofValue (k U : ℝ) : (ls : List ℝ) → Pendants k ls
  | [] => .nil
  | l :: ls => .cons (CauchyEdge.ofState k l (U, -(Real.tan (k * l) * U))) (ofValue k U ls)

theorem ofValue_matches (k U : ℝ) (ls : List ℝ)
    (hc : ∀ l ∈ ls, Real.cos (k * l) ≠ 0) : (ofValue k U ls).satisfies U := by
  induction ls with
  | nil => trivial
  | cons l ls ih =>
      change (edgeProfile k (U, -(Real.tan (k * l) * U)) 0).1 = U ∧
        (edgeProfile k (U, -(Real.tan (k * l) * U)) l).2 = 0 ∧ (ofValue k U ls).satisfies U
      exact ⟨by simp, (pendant_neumann_iff (hc l (by simp))).2 rfl,
        ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))⟩

theorem ofValue_velocitySum (k U : ℝ) (ls : List ℝ) :
    (ofValue k U ls).velocitySum = -(coefficient ls k * U) := by
  induction ls with
  | nil => simp [ofValue, velocitySum, coefficient]
  | cons l ls ih =>
      change (edgeProfile k (U, -(Real.tan (k * l) * U)) 0).2 +
        (ofValue k U ls).velocitySum = -((Real.tan (k * l) + coefficient ls k) * U)
      rw [edgeProfile_zero, ih]
      ring

theorem velocitySum_eq {k U : ℝ} {ls : List ℝ} (p : Pendants k ls)
    (hmatch : p.satisfies U) (hl : ∀ l ∈ ls, 0 < l)
    (hc : ∀ l ∈ ls, Real.cos (k * l) ≠ 0) : p.velocitySum = -(coefficient ls k * U) := by
  induction p with
  | nil => simp [velocitySum, coefficient]
  | @cons l ls edge tail ih =>
      obtain ⟨hU, htip, htail⟩ := hmatch
      have hlen := hl l (by simp)
      have hend := congrArg Prod.snd (edge.state_eq_profile hlen ⟨hlen.le, le_rfl⟩)
      change edge.velocity l = (edgeProfile k (edge.value 0, edge.velocity 0) l).2 at hend
      rw [htip, hU] at hend
      have hs := (pendant_neumann_iff (hc l (by simp))).1 hend.symm
      change edge.velocity 0 + tail.velocitySum = -((Real.tan (k * l) + coefficient ls k) * U)
      rw [hs, ih htail (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
      ring

theorem allZero_of_matches_zero {k : ℝ} {ls : List ℝ} (p : Pendants k ls)
    (hmatch : p.satisfies 0) (hl : ∀ l ∈ ls, 0 < l)
    (hc : ∀ l ∈ ls, Real.cos (k * l) ≠ 0) : p.allZero := by
  induction p with
  | nil => trivial
  | @cons l ls edge tail ih =>
      obtain ⟨hU, htip, htail⟩ := hmatch
      have hlen := hl l (by simp)
      have hend := congrArg Prod.snd (edge.state_eq_profile hlen ⟨hlen.le, le_rfl⟩)
      change edge.velocity l = (edgeProfile k (edge.value 0, edge.velocity 0) l).2 at hend
      rw [htip, hU] at hend
      have hs := (pendant_neumann_iff (hc l (by simp))).1 hend.symm
      have hstart : edge.state 0 = (0, 0) := Prod.ext hU (by simpa [CauchyEdge.state] using hs)
      refine ⟨?_, ih htail (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))⟩
      intro t ht
      have heq := congrArg Prod.fst (edge.state_eq_profile hlen ht)
      rw [hstart] at heq
      simpa [CauchyEdge.state, edgeProfile, rotate] using heq

end Pendants

/-- Edgewise interval profiles on the spine, with the appropriate pendant bundle
at each successive attachment. -/
inductive SpinalMode (k last : ℝ) : List Attachment → Type
  | finish (edge : CauchyEdge k last) : SpinalMode k last []
  | cons {h : ℝ} {ls : List ℝ} {rest : List Attachment}
      (edge : CauchyEdge k h) (pendants : Pendants k ls) (tail : SpinalMode k last rest) :
      SpinalMode k last ((h, ls) :: rest)

namespace SpinalMode

def initial {k last : ℝ} : {attachments : List Attachment} → SpinalMode k last attachments → State
  | _, .finish edge => edge.state 0
  | _, .cons edge _ _ => edge.state 0

/-- At the internal vertex, the unscaled outward derivative sum is `k`
times the incoming velocity minus the two outgoing contributions. -/
def satisfies {k last : ℝ} : {attachments : List Attachment} → SpinalMode k last attachments → Prop
  | _, .finish edge => edge.velocity last = 0
  | (h, _) :: _, .cons edge pendants tail =>
      tail.initial.1 = edge.value h ∧ pendants.satisfies (edge.value h) ∧
      tail.initial.2 + pendants.velocitySum = edge.velocity h ∧ tail.satisfies

def allZero {k last : ℝ} : {attachments : List Attachment} → SpinalMode k last attachments → Prop
  | _, .finish edge => ∀ t ∈ Icc 0 last, edge.value t = 0
  | (h, _) :: _, .cons edge pendants tail =>
      (∀ t ∈ Icc 0 h, edge.value t = 0) ∧ pendants.allZero ∧ tail.allZero

def ofState (k last : ℝ) : (attachments : List Attachment) → State → SpinalMode k last attachments
  | [], z => .finish (CauchyEdge.ofState k last z)
  | (h, ls) :: rest, z =>
      .cons (CauchyEdge.ofState k h z) (Pendants.ofValue k (edgeProfile k z h).1 ls)
        (ofState k last rest (step (k * h) (coefficient ls k) z))

@[simp] theorem ofState_initial (k last : ℝ) (attachments : List Attachment) (z : State) :
    (ofState k last attachments z).initial = z := by
  cases attachments with
  | nil => exact CauchyEdge.ofState_start _ _ _
  | cons entry rest =>
      rcases entry with ⟨h, ls⟩
      exact CauchyEdge.ofState_start _ _ _

theorem ofState_matches {k last : ℝ} (attachments : List Attachment) (z : State)
    (hc : ∀ entry ∈ attachments, ∀ l ∈ entry.2, Real.cos (k * l) ≠ 0)
    (hroot : (transfer last k attachments z).2 = 0) :
    (ofState k last attachments z).satisfies := by
  induction attachments generalizing z with
  | nil => exact hroot
  | cons entry rest ih =>
      rcases entry with ⟨h, ls⟩
      let next := step (k * h) (coefficient ls k) z
      let U := (edgeProfile k z h).1
      change (ofState k last rest next).initial.1 = U ∧ (Pendants.ofValue k U ls).satisfies U ∧
        (ofState k last rest next).initial.2 + (Pendants.ofValue k U ls).velocitySum =
          (edgeProfile k z h).2 ∧ (ofState k last rest next).satisfies
      rw [ofState_initial, Pendants.ofValue_velocitySum]
      refine ⟨rfl, Pendants.ofValue_matches k U ls (hc (h, ls) (by simp)), ?_, ?_⟩
      · change (edgeProfile k z h).2 + coefficient ls k * U + -(coefficient ls k * U) = _
        ring
      · exact ih next (fun entry he => hc entry (List.mem_cons_of_mem _ he)) hroot

private lemma step_eq_tail_initial {k last h : ℝ} {ls : List ℝ} {rest : List Attachment}
    (edge : CauchyEdge k h) (p : Pendants k ls) (tail : SpinalMode k last rest)
    (hh : 0 < h) (hl : ∀ l ∈ ls, 0 < l) (hc : ∀ l ∈ ls, Real.cos (k * l) ≠ 0)
    (hm : (SpinalMode.cons edge p tail).satisfies) :
    tail.initial = step (k * h) (coefficient ls k) (edge.state 0) := by
  obtain ⟨hval, hpen, hsum, _⟩ := hm
  rw [p.velocitySum_eq hpen hl hc] at hsum
  have hprofile := edge.state_eq_profile hh ⟨hh.le, le_rfl⟩
  rw [step, show rotate (k * h) (edge.state 0) = edge.state h from hprofile.symm]
  exact Prod.ext hval (by change tail.initial.2 = edge.velocity h + coefficient ls k * edge.value h; linarith)

theorem transfer_second_zero_of_matches {k last : ℝ} {attachments : List Attachment}
    (m : SpinalMode k last attachments) (hm : m.satisfies)
    (hlast : 0 < last) (hg : ∀ entry ∈ attachments, 0 < entry.1)
    (hl : ∀ entry ∈ attachments, ∀ l ∈ entry.2, 0 < l)
    (hc : ∀ entry ∈ attachments, ∀ l ∈ entry.2, Real.cos (k * l) ≠ 0) :
    (transfer last k attachments m.initial).2 = 0 := by
  induction m with
  | finish edge =>
      have ht := congrArg Prod.snd (edge.state_eq_profile hlast ⟨hlast.le, le_rfl⟩)
      exact ht.symm.trans hm
  | @cons h ls rest edge p tail ih =>
      have hh := hg (h, ls) (by simp)
      have hp := step_eq_tail_initial edge p tail hh (hl (h, ls) (by simp)) (hc (h, ls) (by simp)) hm
      change (transfer last k rest (step (k * h) (coefficient ls k) (edge.state 0))).2 = 0
      rw [← hp]
      exact ih hm.2.2.2 (fun e he => hg e (List.mem_cons_of_mem _ he))
        (fun e he => hl e (List.mem_cons_of_mem _ he)) (fun e he => hc e (List.mem_cons_of_mem _ he))

theorem allZero_of_initial_zero {k last : ℝ} {attachments : List Attachment}
    (m : SpinalMode k last attachments) (hm : m.satisfies)
    (hlast : 0 < last) (hg : ∀ entry ∈ attachments, 0 < entry.1)
    (hl : ∀ entry ∈ attachments, ∀ l ∈ entry.2, 0 < l)
    (hc : ∀ entry ∈ attachments, ∀ l ∈ entry.2, Real.cos (k * l) ≠ 0)
    (hz : m.initial = (0, 0)) : m.allZero := by
  induction m with
  | finish edge =>
      intro t ht
      change edge.state 0 = (0, 0) at hz
      have heq := edge.state_eq_profile hlast ht
      rw [hz] at heq
      simpa [CauchyEdge.state, edgeProfile, rotate] using congrArg Prod.fst heq
  | @cons h ls rest edge p tail ih =>
      have hh := hg (h, ls) (by simp)
      have hl' := hl (h, ls) (by simp)
      have hc' := hc (h, ls) (by simp)
      have hp := step_eq_tail_initial edge p tail hh hl' hc' hm
      change edge.state 0 = (0, 0) at hz
      rw [hz] at hp
      have hu (t : ℝ) (ht : t ∈ Icc 0 h) : edge.value t = 0 := by
        have heq := edge.state_eq_profile hh ht
        rw [hz] at heq
        simpa [CauchyEdge.state, edgeProfile, rotate] using congrArg Prod.fst heq
      have hpen := hm.2.1
      rw [hu h ⟨hh.le, le_rfl⟩] at hpen
      refine ⟨hu, p.allZero_of_matches_zero hpen hl' hc', ?_⟩
      exact ih hm.2.2.2 (fun e he => hg e (List.mem_cons_of_mem _ he))
        (fun e he => hl e (List.mem_cons_of_mem _ he)) (fun e he => hc e (List.mem_cons_of_mem _ he))
        (by simpa [step, rotate, shear] using hp)

theorem initial_value_zero_of_allZero {k last : ℝ} {attachments : List Attachment}
    (m : SpinalMode k last attachments) (hlast : 0 < last)
    (hg : ∀ entry ∈ attachments, 0 < entry.1) (hz : m.allZero) :
    m.initial.1 = 0 := by
  cases m with
  | finish edge => exact hz 0 ⟨le_rfl, hlast.le⟩
  | @cons h ls rest edge p tail => exact hz.1 0 ⟨le_rfl, (hg (h, ls) (by simp)).le⟩

end SpinalMode

theorem transfer_scale (last k : ℝ) (attachments : List Attachment) (z : State) (c : ℝ) :
    transfer last k attachments (c * z.1, c * z.2) =
      (c * (transfer last k attachments z).1, c * (transfer last k attachments z).2) := by
  induction attachments generalizing z with
  | nil =>
      apply Prod.ext <;> simp only [transfer, rotate] <;> ring
  | cons entry rest ih =>
      rcases entry with ⟨h, ls⟩
      rw [transfer, transfer]
      let w := step (k * h) (coefficient ls k) z
      have heq : step (k * h) (coefficient ls k) (c * z.1, c * z.2) = (c * w.1, c * w.2) := by
        apply Prod.ext <;> simp only [w, step, rotate, shear] <;> ring
      rw [heq, ih]

/-- Exact equivalence for classical interval-coordinate modes, using arbitrary
nonzero profiles in the forward direction and explicitly constructing a mode
in the reverse direction. -/
theorem subthreshold_kirchhoff_iff_neumann_root {k last : ℝ} {attachments : List Attachment}
    (hlast : 0 < last) (hg : ∀ entry ∈ attachments, 0 < entry.1)
    (hD : 0 < totalLength last attachments)
    (hfit : Fits (totalLength last attachments) attachments)
    (hk : k ∈ Ioo 0 (Real.pi / totalLength last attachments)) :
    (∃ m : SpinalMode k last attachments, m.initial.2 = 0 ∧ m.satisfies ∧ ¬ m.allZero) ↔
      k ∈ neumannRoots last attachments := by
  have hl : ∀ entry ∈ attachments, ∀ l ∈ entry.2, 0 < l := fun e he l hl => (hfit e he l hl).1
  have hc : ∀ entry ∈ attachments, ∀ l ∈ entry.2, Real.cos (k * l) ≠ 0 := by
    intro e he l hmem
    have hlen := hfit e he l hmem
    have hkl := mul_le_mul_of_nonneg_left hlen.2 hk.1.le
    have hkD := (lt_div_iff₀ hD).1 hk.2
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hk.1 hlen.1, Real.pi_pos], by linarith⟩).ne'
  constructor
  · rintro ⟨m, hN, hm, hn⟩
    have hM : m.initial.1 ≠ 0 := by
      intro hzero
      exact hn (m.allZero_of_initial_zero hm hlast hg hl hc (Prod.ext hzero hN))
    have hmroot := m.transfer_second_zero_of_matches hm hlast hg hl hc
    have hs : (m.initial.1 * (1 : ℝ), m.initial.1 * (0 : ℝ)) = m.initial := by
      apply Prod.ext <;> simp [hN]
    have hscale := congrArg Prod.snd (transfer_scale last k attachments (1, 0) m.initial.1)
    rw [hs, hmroot] at hscale
    exact ⟨hk.1, hk.2, (mul_eq_zero.mp hscale.symm).resolve_left hM⟩
  · rintro ⟨_, _, hroot⟩
    let m := SpinalMode.ofState k last attachments (1, 0)
    have hinit : m.initial = (1, 0) := SpinalMode.ofState_initial ..
    have hm : m.satisfies := SpinalMode.ofState_matches attachments (1, 0) hc hroot
    refine ⟨m, by rw [hinit], hm, ?_⟩
    intro hzero
    have hz := m.initial_value_zero_of_allZero hlast hg hzero
    simp [hinit] at hz

end Pineda42339
