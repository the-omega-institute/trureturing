/- GID: D5/S3/Geometry/AngularReadouts/VisibleConnectorWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleConnectorWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The third private color uniquely indexes all completions, while rational unary weights at the first two private sites preserve endpoint independence exactly under explicit linear relations. -/
import D5.S3.Geometry.AngularReadouts.VisibleColorConnector

namespace D5.S3.Geometry.AngularReadouts.VisibleConnectorWeights
open VisibleColorConnector
set_option autoImplicit false

abbrev Cell (h x : Color) := {p : Inside // allows h x p}
def read (h x : Color) (p : Cell h x) : {z : Color // z≠h} := ⟨p.val 2,p.property.2.1.symm⟩

noncomputable def choices (h x : Color) : Cell h x ≃ {z : Color // z≠h} :=
  Equiv.ofBijective (read h x) ((by decide +kernel : ∀ a b : Color, Function.Bijective (read a b)) h x)

def mass {R : Type*} [AddCommMonoid R] (s : Fin 3) (h x : Color) (w : Color → R) :=
  ∑ p : Cell h x, w (p.val s)

theorem last_mass {R : Type*} [AddCommMonoid R] (h x : Color) (w : Color → R) :
    mass 2 h x w=∑ z : {z : Color // z≠h}, w z.val :=
  (choices h x).sum_comp (fun z => w z.val)

private def hits (s x z : Color) :=
  (Finset.univ.filter (fun p : Cell 1 x => p.val s=z)).card

private theorem split {R : Type*} [AddCommMonoid R] (s x : Color) (w : Color → R) :
    mass s 1 x w=∑ z : Color, hits s x z • w z := by
  classical
  unfold mass hits
  rw [← Finset.sum_fiberwise (s:=Finset.univ) (g:=fun p : Cell 1 x => p.val s)]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

private def entries : Color → Color → Color → ℕ :=
  ![![![0,2,0],![1,0,1],![0,2,0]],
    ![![0,0,2],![1,0,1],![2,0,0]],
    ![![1,0,1],![1,0,1],![1,0,1]]]

private theorem rows : ∀ s x z : Color, hits s x z=entries s x z := by decide +kernel

theorem rational_table (s x : Color) (w : Color → ℚ) :
    mass s 1 x w = (![![2*w 1,w 0+w 2,2*w 1],
      ![2*w 2,w 0+w 2,2*w 0],![w 0+w 2,w 0+w 2,w 0+w 2]] : Color → Color → ℚ) s x := by
  rw [split,Fin.sum_univ_three]
  simp only [rows]
  fin_cases s <;> fin_cases x
  all_goals first
    | change (0:ℕ) • w 0 + (2:ℕ) • w 1 + (0:ℕ) • w 2 = 2*w 1
    | change (1:ℕ) • w 0 + (0:ℕ) • w 1 + (1:ℕ) • w 2 = w 0+w 2
    | change (0:ℕ) • w 0 + (0:ℕ) • w 1 + (2:ℕ) • w 2 = 2*w 2
    | change (2:ℕ) • w 0 + (0:ℕ) • w 1 + (0:ℕ) • w 2 = 2*w 0
  all_goals simp [two_mul]

theorem first_uniform (w : Color → ℚ) :
    (∀ x, mass 0 1 x w=mass 0 1 1 w) ↔ w 0+w 2=2*w 1 := by
  simp [Fin.forall_fin_succ,rational_table,eq_comm]

theorem second_uniform (w : Color → ℚ) :
    (∀ x, mass 1 1 x w=mass 1 1 1 w) ↔ w 0=w 2 := by
  simp [Fin.forall_fin_succ,rational_table]
  constructor
  · rintro ⟨h,_⟩; linarith
  · rintro h; rw [h]; constructor <;> ring

end D5.S3.Geometry.AngularReadouts.VisibleConnectorWeights
