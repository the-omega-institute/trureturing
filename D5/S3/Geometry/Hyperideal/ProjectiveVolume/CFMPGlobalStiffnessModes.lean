/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalStiffnessModes
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPGlobalStiffnessModes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact three-rank hard-mode row system and five-dimensional soft space on the literal eight-owner carrier. -/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalStiffnessModes

/-- The four actual compressed gradient rows of the 12-tetrahedron
carrier at the common opposite-wide flat stratum, after the invertible
owner sinh-diagonal change. Each occurs three times. -/
def row00 (v : Fin 8→ℝ) : ℝ := v 0+v 4+v 3+v 7-v 2-v 6
def row01 (v : Fin 8→ℝ) : ℝ := v 0+v 5+v 3+v 7-v 2-v 6
def row10 (v : Fin 8→ℝ) : ℝ := v 1+v 4+v 3+v 7-v 2-v 6
def row11 (v : Fin 8→ℝ) : ℝ := v 1+v 5+v 3+v 7-v 2-v 6

theorem parallelogram (v : Fin 8→ℝ) :
    row00 v+row11 v=row01 v+row10 v := by unfold row00 row01 row10 row11; ring

theorem rows_kernel (v : Fin 8→ℝ) :
    (row00 v=0 ∧ row01 v=0 ∧ row10 v=0 ∧ row11 v=0) ↔
    (v 0=v 1 ∧ v 4=v 5 ∧ row00 v=0) := by
  unfold row00 row01 row10 row11
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by linarith,by linarith,h0⟩
  · rintro ⟨h0,h1,h2⟩
    exact ⟨h2,by linarith,by linarith,by linarith⟩

def modeEnergy (w00 w01 w10 w11 : ℝ) (v : Fin 8→ℝ) : ℝ :=
    w00*(row00 v)^2+w01*(row01 v)^2+w10*(row10 v)^2+w11*(row11 v)^2

theorem modeEnergy_zero_iff (w00 w01 w10 w11 : ℝ)
    (h00 : 0<w00) (h01 : 0<w01) (h10 : 0<w10) (h11 : 0<w11) (v : Fin 8→ℝ) :
    modeEnergy w00 w01 w10 w11 v=0 ↔ (v 0=v 1 ∧ v 4=v 5 ∧ row00 v=0) := by
  rw [← rows_kernel]
  unfold modeEnergy
  constructor
  · intro h
    have hA := mul_nonneg h00.le (sq_nonneg (row00 v))
    have hB := mul_nonneg h01.le (sq_nonneg (row01 v))
    have hC := mul_nonneg h10.le (sq_nonneg (row10 v))
    have hD := mul_nonneg h11.le (sq_nonneg (row11 v))
    have hh (x w : ℝ) (hw : 0<w) (hz : w*x^2=0) : x=0 := by
      rcases mul_eq_zero.mp hz with h|h
      · exact False.elim (hw.ne' h)
      · by_contra hne; exact pow_ne_zero 2 hne h
    exact ⟨hh _ _ h00 (by linarith),hh _ _ h01 (by linarith),
      hh _ _ h10 (by linarith),hh _ _ h11 (by linarith)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    simp [h0,h1,h2,h3]

/-- The actual soft-mode kernel as a submodule of all eight shared owners. -/
def softModes : Submodule ℝ (Fin 8→ℝ) where
  carrier := {v | v 0=v 1 ∧ v 4=v 5 ∧ row00 v=0}
  zero_mem' := by simp [row00]
  add_mem' := by
    intro a b ha hb
    change a 0=a 1 ∧ a 4=a 5 ∧ row00 a=0 at ha
    change b 0=b 1 ∧ b 4=b 5 ∧ row00 b=0 at hb
    rcases ha with ⟨ha0,ha1,ha2⟩
    rcases hb with ⟨hb0,hb1,hb2⟩
    change a 0+b 0=a 1+b 1 ∧ a 4+b 4=a 5+b 5 ∧ row00 (a+b)=0
    refine ⟨by rw [ha0,hb0],by rw [ha1,hb1],?_⟩
    unfold row00 at ha2 hb2 ⊢
    simp only [Pi.add_apply]
    linarith
  smul_mem' := by
    intro c a ha
    change a 0=a 1 ∧ a 4=a 5 ∧ row00 a=0 at ha
    rcases ha with ⟨ha0,ha1,ha2⟩
    change c*a 0=c*a 1 ∧ c*a 4=c*a 5 ∧ row00 (c • a)=0
    refine ⟨by rw [ha0],by rw [ha1],?_⟩
    unfold row00 at ha2 ⊢
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c*ha2

/-- Five freely varying owner coordinates give every soft mode, exactly. -/
def softParam (u : Fin 5→ℝ) : Fin 8→ℝ :=
    ![u 0,u 0,u 1,u 2,u 3,u 3,u 4,u 1+u 4-u 0-u 3-u 2]

theorem softParam_mem (u : Fin 5→ℝ) : softParam u∈softModes := by
  change softParam u 0=softParam u 1 ∧ softParam u 4=softParam u 5 ∧ row00 (softParam u)=0
  simp [softParam,row00]

def softEquiv : (Fin 5→ℝ) ≃ₗ[ℝ] softModes where
  toFun := fun u=>⟨softParam u,softParam_mem u⟩
  invFun := fun v=>![v.1 0,v.1 2,v.1 3,v.1 4,v.1 6]
  left_inv := by intro u; funext i; fin_cases i <;> rfl
  right_inv := by
    intro v
    have hv := v.2
    change v.1 0=v.1 1 ∧ v.1 4=v.1 5 ∧ row00 v.1=0 at hv
    rcases hv with ⟨h0,h1,h2⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [softParam,row00] at h2 ⊢ <;> linarith
  map_add' := by
    intro u v
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [softParam]
    all_goals ring
  map_smul' := by
    intro c u
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [softParam]
    all_goals ring

theorem softModes_finrank : Module.finrank ℝ softModes=5 := by
  rw [← softEquiv.finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card]

#print axioms modeEnergy_zero_iff
#print axioms softModes_finrank
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalStiffnessModes
