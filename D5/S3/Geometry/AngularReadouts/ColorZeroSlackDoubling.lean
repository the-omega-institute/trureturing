/- GID: D5/S3/Geometry/AngularReadouts/ColorZeroSlackDoubling
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorZeroSlackDoubling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two zero-slack conflicts per successor double its mass. A final conflict between distinct leaves makes the least common grid denominator exactly two to the number of doubling steps plus one, with an explicit compatible signed witness. -/
import D5.S3.Geometry.AngularReadouts.ColorConflictModel

namespace D5.S3.Geometry.AngularReadouts.ColorZeroSlackDoubling
set_option autoImplicit false
variable {m : ℕ}
abbrev Vertex (m : ℕ) := Fin (m+1) ⊕ Bool
abbrev Values (m : ℕ) (R : Type*) := Vertex m → Fin 3 → R

-- Both edges are designated to have zero slack. Their parental endpoint has color 2.
def tight {R : Type*} [Add R] [One R] (f : Values m R) (p c : Vertex m) :=
  f p 2+f c 0=1 ∧ f p 2+f c 1=1
def rows {R : Type*} [Add R] [One R] (f : Values m R) :=
  (∀ v, f v 0+f v 1+f v 2=1) ∧
  (∀ i : Fin m, tight f (.inl i.castSucc) (.inl i.succ)) ∧
  ∀ b, tight f (.inl (Fin.last m)) (.inr b)

def terminal {R : Type*} [Ring R] (f : Values m R) :=
  1-f (.inr false) 2-f (.inr true) 2

def paired (a : Values m ℚ) (z : Values m ℤ) :=
  rows a ∧ rows z ∧ (∀ v k, 0≤a v k ∧ (a v k=0 → z v k=0)) ∧
  0≤terminal a ∧ (terminal a=0 → terminal z=0)

def mass {R : Type*} [CommRing R] (a : Values m R) (v : Vertex m) := 1-a v 2

private theorem double {R : Type*} [CommRing R] {a : Values m R} (h : rows a) {v w} (edge : tight a v w) :
    mass a w=2*mass a v := by
  obtain ⟨left,right⟩ := edge
  unfold mass
  linear_combination left+right-h.1 w

theorem leaf_mass {R : Type*} [CommRing R] {a : Values m R} (h : rows a) (b : Bool) :
    mass a (.inr b)=(2:R)^(m+1)*mass a (.inl 0) := by
  have chain (i : Fin (m+1)) : mass a (.inl i)=(2:R)^i.val*mass a (.inl 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [double h (h.2.1 i),ih,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  rw [double h (h.2.2 b),chain,Fin.val_last,pow_succ]
  ring

theorem denominator {a : Values m ℚ} {z : Values m ℤ} (h : paired a z)
    (D : ℕ) (positive : 0<D) (k : ℤ) (grid : (D:ℚ)*a (.inl 0) 2=k) : 2^(m+1)<D := by
  let t := mass a (.inl 0)
  let P : ℚ := 2^(m+1)
  have h0 : 1-a (.inr false) 2=P*t := leaf_mass h.1 false
  have h1 : 1-a (.inr true) 2=P*t := leaf_mass h.1 true
  have term := h.2.2.2.1
  unfold terminal at term
  have lo : 0<P*t := by linarith only [h0,h1,term]
  have leafPos : 0<a (.inr false) 2 := by
    apply lt_of_le_of_ne (h.2.2.1 (.inr false) 2).1
    intro eq
    have zero := (h.2.2.1 (.inr false) 2).2 eq.symm
    have link := leaf_mass h.2.1 false
    unfold mass at link
    rw [zero,sub_zero,pow_succ] at link
    have dvd : (2:ℤ) ∣ 1 := ⟨2^m*(1-z (.inl 0) 2),by linear_combination link⟩
    norm_num at dvd
  have hi : P*t<1 := by linarith only [h0,leafPos]
  have hP : 0<P := by dsimp [P]; positivity
  have ht : 0<t := (mul_pos_iff_of_pos_left hP).mp lo
  have hD : (0:ℚ)<D := by exact_mod_cast positive
  have scaled : (D:ℚ)*t=(D:ℤ)-k := by dsimp [t,mass]; push_cast; linarith only [grid]
  have positiveInt : (0:ℤ)<(D:ℤ)-k := by exact_mod_cast (show (0:ℚ)<(D:ℤ)-k by rw [←scaled]; exact mul_pos hD ht)
  have one : (1:ℚ)≤(D:ℤ)-k := by exact_mod_cast (show (1:ℤ)≤(D:ℤ)-k by omega)
  rw [←scaled] at one
  have bound : P<(D:ℚ) := by nlinarith only [mul_le_mul_of_nonneg_left one hP.le,mul_lt_mul_of_pos_left hi hD]
  dsimp [P] at bound
  exact_mod_cast bound

private def level (m : ℕ) : Vertex m → ℕ := Sum.elim Fin.val (fun _ => m+1)
def bound (m : ℕ) : ℕ := 2^(m+1)+1
private def half : ℕ → ℤ
  | 0 => 0
  | j+1 => 2^j
private def num (m j : ℕ) : Fin 3 → ℤ :=
  ![2^j-half j,half j,(bound m:ℤ)-2^j]
private def rational (m : ℕ) (v : Vertex m) (k : Fin 3) : ℚ := (num m (level m v) k:ℚ)/bound m
private def integral (m : ℕ) (_ : Vertex m) (k : Fin 3) : ℤ := if k=2 then 1 else 0

def onGrid (D : ℕ) (a : Values m ℚ) := ∀ v k, ∃ z : ℤ, (D:ℚ)*a v k=z
theorem least_grid (m : ℕ) :
    (∃ (a : Values m ℚ) (z : Values m ℤ), paired a z ∧ onGrid (bound m) a) ∧
    ∀ D, 0<D → (∃ (a : Values m ℚ) (z : Values m ℤ), paired a z ∧ onGrid D a) → bound m≤D := by
  have pos : (0:ℚ)<bound m := by unfold bound; positivity
  have tight' (u v : Vertex m) (h : level m v=level m u+1) : tight (rational m) u v := by
    simp [tight,rational,h,num,half,pow_succ]
    constructor <;> field_simp <;> ring
  have rat : rows (rational m) := by
    refine ⟨fun v => ?_,fun i => tight' _ _ rfl,fun _ => tight' _ _ rfl⟩
    simp [rational,num]; field_simp; ring
  have int : rows (integral m) := by simp [rows,tight,integral]
  have coord (v : Vertex m) (k : Fin 3) : 0≤rational m v k ∧ (rational m v k=0 → integral m v k=0) := by
    have lev : level m v≤m+1 := by cases v with
      | inl i => exact i.isLt.le
      | inr b => rfl
    have cap : (2:ℤ)^(level m v)<bound m := by
      have h : (2:ℤ)^(level m v)≤2^(m+1) := pow_le_pow_right₀ (by decide) lev
      unfold bound; push_cast; omega
    have half_le (j : ℕ) : 0≤half j ∧ half j≤2^j := by
      cases j with
      | zero => simp [half]
      | succ j =>
        have h : (0:ℤ)≤2^j := by positivity
        simp only [half,pow_succ]; omega
    have h := half_le (level m v)
    fin_cases k
    · refine ⟨div_nonneg (by exact_mod_cast (show 0≤(2:ℤ)^level m v-half (level m v) by omega)) pos.le,fun _ => rfl⟩
    · exact ⟨div_nonneg (by exact_mod_cast h.1) pos.le,fun _ => rfl⟩
    · have numPos : 0<num m (level m v) 2 := sub_pos.mpr cap
      have hp : 0<rational m v 2 := div_pos (by exact_mod_cast numPos) pos
      exact ⟨hp.le,fun eq => (hp.ne' eq).elim⟩
  have slack : 0<terminal (rational m) := by
    have power : (1:ℚ) < 2^(m+1) := one_lt_pow₀ (by norm_num) (by omega)
    simp [terminal,rational,level,num,bound]
    field_simp
    nlinarith
  refine ⟨⟨rational m,integral m,⟨rat,int,coord,slack.le,fun eq => (slack.ne' eq).elim⟩,?_⟩,?_⟩
  · intro v k; refine ⟨num m (level m v) k,?_⟩
    unfold rational; field_simp
  · rintro D positive ⟨a,z,h,g⟩
    obtain ⟨k,hk⟩ := g (.inl 0) 2
    exact denominator h D positive k hk

end D5.S3.Geometry.AngularReadouts.ColorZeroSlackDoubling
