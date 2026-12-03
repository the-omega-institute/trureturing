/- GID: D5/S3/Observer/Conditioning/NoisyIntensityGrid
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/NoisyIntensityGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equally spaced rows of sine-squared phase pairs obstruct finite local tests at fixed nonzero tolerance. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.NoisyIntensityGrid
open Real

private def response (d a : ℝ) := |sin (π*(d-a))|
private def aligned (x : ℝ) := |cos (π*x)|

private theorem integer_shift (x : ℝ) (m : ℤ) : aligned (x+m)=aligned x := by
  unfold aligned
  rw [show π*(x+m)=π*x+(m:ℝ)*π by ring,cos_add_int_mul_pi,abs_mul,abs_neg_one_zpow]
  ring

private theorem change_origin (d a : ℝ) : response d a=aligned (d-(a+1/2)) := by
  unfold response aligned
  rw [show π*(d-a)=π*(d-(a+1/2))+π/2 by ring,sin_add_pi_div_two]

private theorem half_arc (x : ℝ) (bound : |x|≤1/2) : aligned x=cos (π*|x|) := by
  unfold aligned
  have p : cos (π*|x|)=cos (π*x) := by rw [← abs_of_pos pi_pos,← abs_mul,cos_abs,abs_of_pos pi_pos]
  rw [←p,abs_of_nonneg]
  apply cos_nonneg_of_mem_Icc
  exact ⟨by nlinarith only [mul_nonneg pi_pos.le (abs_nonneg x),pi_pos],
    by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr bound)]⟩

/-- Each installation sees a row whose response is at least the half-cell cosine. -/
private theorem nearest_row (n : ℕ) (hn : 0<n) (a : ℝ) :
    ∃ j : Fin n, cos (π/(2*n)) ≤ response ((j:ℝ)/n) a := by
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  let x := (n:ℝ)*(a+1/2)
  let k : ℤ := round x
  let j : Fin n := ⟨(k%n).toNat, by
    have h := Int.emod_lt_of_pos k (by exact_mod_cast hn : (0:ℤ)<n)
    exact_mod_cast (show ((k%n).toNat : ℤ)<n by rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))];exact h)⟩
  let δ := (k:ℝ)/n-(a+1/2)
  have absBound : |δ|≤1/(2*n) := by
    have r := abs_sub_round x
    have eq : δ=((k:ℝ)-x)/n := by dsimp [δ,x]; field_simp
    rw [eq,abs_div,abs_of_pos npos]
    apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).mpr
    have h : |(k:ℝ)-x|≤1/2 := by rwa [abs_sub_comm]
    field_simp [npos.ne']
    linarith
  have frac : (j:ℝ)/n-(a+1/2) = δ + (-(k/n):ℤ) := by
    have ee : (k%n:ℤ)=(k:ℤ)-n*(k/n) := (Int.emod_def _ _)
    have cast : (j:ℝ)= ((k%n:ℤ):ℝ) := by
      change ((k%n).toNat:ℝ)=_
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    rw [cast,ee];push_cast;dsimp [δ];field_simp;ring
  refine ⟨j,?_⟩
  have hh : 1/(2*(n:ℝ))≤1/2 := by field_simp;linarith
  rw [change_origin,frac,integer_shift,half_arc δ (absBound.trans hh)]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) _ _
  · apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).mpr
    nlinarith only [pi_pos,mul_nonneg pi_pos.le (sub_nonneg.mpr one)]
  · rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left absBound pi_pos.le

/-- Centering the blind spot at an omitted row lowers every surviving row response. -/
private theorem omitted_row {n : ℕ} (j k : Fin n) (different : j ≠ k) :
    response ((j : ℝ)/n) ((k : ℝ)/n-1/2) ≤ cos (π/n) := by
  have npos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have gap_low : (1 : ℝ) ≤ |(j : ℝ)-(k : ℝ)| := by
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => different (Fin.ext h)) with h | h
    · have h' : (j : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h' : (k : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have jhi : (j : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  have khi : (k : ℝ)+1 ≤ n := by exact_mod_cast k.isLt
  have gap_high : |(j : ℝ)-(k : ℝ)| ≤ n-1 := by
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ j.val by positivity,show (0 : ℝ) ≤ k.val by positivity]
  let x := π*|(j : ℝ)-(k : ℝ)|/n
  have low : π/n ≤ x := by
    apply div_le_div_of_nonneg_right _ npos.le
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr gap_low)]
  have high : x ≤ π-π/n := by
    dsimp [x]; rw [le_sub_iff_add_le, ←add_div]
    apply (div_le_iff₀ npos).mpr
    nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr gap_high)]
  have πn : 0 ≤ π/(n:ℝ) := by positivity
  have xnonneg : 0 ≤ x := πn.trans low
  have xle : x ≤ π := by linarith
  rw [change_origin]
  have eq : ((j : ℝ)/n-((k : ℝ)/n-1/2+1/2))=((j : ℝ)-(k : ℝ))/n := by ring
  rw [eq]
  unfold aligned
  have trig : cos (π*(((j : ℝ)-(k : ℝ))/n)) = cos x := by
    rw [←cos_abs,abs_mul,abs_div,abs_of_pos pi_pos,abs_of_pos npos];congr 1;dsimp [x];ring
  rw [trig,abs_le]
  constructor
  · have hi := cos_le_cos_of_nonneg_of_le_pi xnonneg (show π-π/(n:ℝ)≤π by linarith) high
    rwa [cos_pi_sub] at hi
  · exact cos_le_cos_of_nonneg_of_le_pi πn xle low

/-- The longest empty cyclic interval between columns 0,w,…,mw has length 1−mw. -/
private theorem cover_columns (m : ℕ) (w : ℝ) (positive : 0 < w)
    (short : (m+1 : ℝ)*w ≤ 1) (t : ℝ) :
    ∃ j : Fin (m+1), ∃ h : ℤ, |(j : ℝ)*w-t+h| ≤ (1-m*w)/2 := by
  let x := Int.fract t
  have xlo : 0 ≤ x := Int.fract_nonneg t
  have xhi : x ≤ 1 := (Int.fract_lt_one t).le
  have offset : t=x+⌊t⌋ := (Int.fract_add_floor t).symm
  have length : w ≤ 1-(m:ℝ)*w := by linarith
  by_cases inside : x ≤ (m:ℝ)*w
  · let k := round (x/w)
    have low : 0 ≤ x/w := div_nonneg xlo positive.le
    have high : x/w ≤ m := (div_le_iff₀ positive).mpr inside
    have dist := abs_le.mp (abs_sub_round (x/w))
    have loK : 0 ≤ k := by
      by_contra! hx
      have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      change _ ≤ _ ∧ _ ≤ _ at dist
      dsimp [k] at h
      linarith
    have hiK : k ≤ (m:ℤ) := by
      by_contra! hx
      have h : (m:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show (m:ℤ)+1 ≤ k by omega)
      dsimp [k] at h
      linarith
    let j : Fin (m+1) := ⟨k.toNat,by omega⟩
    have cast : (j : ℝ)=(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg loK
    refine ⟨j,⌊t⌋,?_⟩
    rw [cast,show (k:ℝ)*w-t+⌊t⌋=((k:ℝ)-x/w)*w by have h : x / w * w = x := div_mul_cancel₀ _ positive.ne';nlinarith only [h,offset],abs_mul,abs_of_pos positive]
    have gap : |(k:ℝ)-x/w| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round _
    nlinarith only [mul_le_mul_of_nonneg_right gap positive.le,length]
  · by_cases nearEnd : x ≤ (1+(m:ℝ)*w)/2
    · refine ⟨Fin.last m,⌊t⌋,?_⟩
      change |(m:ℝ)*w-t+⌊t⌋| ≤ _
      rw [show (m:ℝ)*w-t+⌊t⌋=(m:ℝ)*w-x by linarith,abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨0,⌊t⌋+1,?_⟩
      simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_sub,Int.cast_add,Int.cast_one]
      rw [show -t+((⌊t⌋:ℝ)+1)=1-x by linarith,abs_of_nonneg (by linarith)]
      linarith

private theorem column_lower (m : ℕ) (w t : ℝ) (hw : 0 < w)
    (short : (m+1 : ℝ)*w ≤ 1) :
    ∃ j : Fin (m+1), sin (π*((m:ℝ)*w)/2) ≤ response ((j:ℝ)*w) t := by
  obtain ⟨j,h,bound⟩ := cover_columns m w hw short (t+1/2)
  have span : 0 ≤ (m:ℝ)*w := by positivity
  have cap : (m:ℝ)*w ≤ 1 := by nlinarith
  let δ := (j:ℝ)*w-(t+1/2)
  change |δ+(h:ℝ)| ≤ _ at bound
  refine ⟨j,?_⟩
  rw [change_origin]
  change _ ≤ aligned δ
  rw [← integer_shift δ h,half_arc _ (by linarith)]
  have id : sin (π*((m:ℝ)*w)/2)=cos (π*((1-(m:ℝ)*w)/2)) := by
    rw [show π*((1-(m:ℝ)*w)/2) = π/2-π*((m:ℝ)*w)/2 by ring,cos_pi_div_two_sub]
  rw [id]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith only [mul_nonneg pi_pos.le span,pi_pos]
  · exact mul_le_mul_of_nonneg_left bound pi_pos.le

private theorem column_upper (m : ℕ) (w : ℝ) (hw : 0 < w)
    (short : (m+1 : ℝ)*w ≤ 1) (j : Fin (m+1)) :
    response ((j:ℝ)*w) ((m:ℝ)*w/2) ≤ sin (π*((m:ℝ)*w)/2) := by
  have jmax : (j:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have cap : (m:ℝ)*w ≤ 1 := by nlinarith
  let x := (j:ℝ)*w-(m:ℝ)*w/2
  have band : |x| ≤ (m:ℝ)*w/2 := by
    rw [abs_le];dsimp [x]
    constructor
    · linarith [show 0≤(j:ℝ)*w by positivity]
    · linarith [mul_le_mul_of_nonneg_right jmax hw.le]
  have leHalf : π*|x| ≤ π/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left band pi_pos.le,mul_le_mul_of_nonneg_left cap pi_pos.le]
  unfold response
  change |sin (π*x)| ≤ _
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_mul,abs_of_pos pi_pos];linarith [pi_pos]),abs_mul,abs_of_pos pi_pos]
  apply sin_le_sin_of_le_of_le_pi_div_two (by nlinarith only [mul_nonneg pi_pos.le (abs_nonneg x),pi_pos])
  · nlinarith only [mul_le_mul_of_nonneg_left cap pi_pos.le]
  · nlinarith only [mul_le_mul_of_nonneg_left band pi_pos.le]

/-- Choose a row count and column spacing that straddle any prescribed positive tolerance. -/
private theorem tune_grid (τ : ℝ) (positive : 0 < τ) (below : τ < 1) (k : ℕ) :
    ∃ n m : ℕ, ∃ w : ℝ, k<n ∧ 2<n ∧ 0<w ∧ ((m:ℝ)+1)*w ≤ 1 ∧
      τ < cos (π/(2*n))*sin (π*((m:ℝ)*w)/2) ∧
      cos (π/n)*sin (π*((m:ℝ)*w)/2) < τ := by
  have openArc := arccos_pos.mpr below
  obtain ⟨n,big⟩ := exists_nat_gt (max (max (k:ℝ) 2) (π/arccos τ))
  have nk : (k:ℝ)<n := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt big)
  have n2 : (2:ℝ)<n := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt big)
  have npos : (0:ℝ)<n := by linarith
  have angular : π/(n:ℝ) < arccos τ := by
    apply (div_lt_iff₀ npos).mpr
    have h := (div_lt_iff₀ openArc).mp ((le_max_right _ _).trans_lt big)
    linarith
  have αpos : 0 < π/(2*(n:ℝ)) := by positivity
  have slope : π/(2*(n:ℝ)) < π/n := by
    apply div_lt_div_of_pos_left pi_pos npos (by linarith)
  have cell : π/(n:ℝ) < π/2 := by apply div_lt_div_of_pos_left pi_pos (by norm_num) n2
  let A := cos (π/(2*(n:ℝ)))
  let B := cos (π/(n:ℝ))
  have bpos : 0 < B := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],cell⟩
  have order : B < A := cos_lt_cos_of_nonneg_of_le_pi αpos.le (by linarith [pi_pos]) slope
  have apos : 0 < A := bpos.trans order
  have τA : τ < A := by
    rw [←cos_arccos (show -1≤τ by linarith) below.le]
    exact cos_lt_cos_of_nonneg_of_le_pi αpos.le (arccos_le_pi _) (slope.trans angular)
  have interval : τ/A < min 1 (τ/B) := lt_min ((div_lt_one apos).mpr τA)
    (div_lt_div_of_pos_left positive bpos order)
  obtain ⟨v,left,right⟩ := exists_between interval
  have vpos : 0 < v := (div_pos positive apos).trans left
  have vhi : v < 1 := right.trans_le (min_le_left _ _)
  let L := 2*arcsin v/π
  have lp : 0 < L := div_pos (mul_pos (by norm_num) (arcsin_pos.mpr vpos)) pi_pos
  have lu : L < 1 := by
    apply (div_lt_one pi_pos).mpr
    linarith [arcsin_lt_pi_div_two.mpr vhi]
  obtain ⟨m,large⟩ := exists_nat_gt (L/(1-L))
  have mp : (0:ℝ) < m := (div_pos lp (by linarith)).trans large
  let w := L/m
  have wpos : 0<w := div_pos lp mp
  have eq : (m:ℝ)*w=L := by dsimp [w]; field_simp
  have bound : ((m:ℝ)+1)*w ≤ 1 := by
    have h := (div_lt_iff₀ (by linarith : 0<1-L)).mp large
    dsimp [w];field_simp;linarith
  have width : sin (π*((m:ℝ)*w)/2) = v := by
    rw [eq,show π*L/2=arcsin v by dsimp [L];field_simp]
    exact sin_arcsin (by linarith) vhi.le
  refine ⟨n,m,w,by exact_mod_cast nk,by exact_mod_cast n2,wpos,bound,?_,?_⟩
  · rw [width,mul_comm]
    exact (div_lt_iff₀ apos).mp left
  · rw [width,mul_comm]
    exact (lt_div_iff₀ bpos).mp (right.trans_le (min_le_right _ _))

/-- Row and column phase coordinates and the two real offsets for an intensity observation. -/
structure Probe where
  row : ℝ
  col : ℝ
  left : ℝ
  right : ℝ

/-- The absolute difference between the two sine-squared intensity readings at one address. -/
def discrepancy (p : Probe) : ℝ :=
  |sin (π*(p.left+(p.row+p.col)/2))^2-sin (π*(p.right+(p.col-p.row)/2))^2|

private theorem factors (p : Probe) :
    discrepancy p = response p.row (p.right-p.left)*response p.col (-p.right-p.left) := by
  let a := π*(p.left+(p.row+p.col)/2)
  let b := π*(p.right+(p.col-p.row)/2)
  have difference : sin (a-b)*sin (a+b)=sin a^2-sin b^2 := by
    calc
      _ = sin a^2*cos b^2-cos a^2*sin b^2 := by rw [sin_sub,sin_add];ring
      _ = _ := by linear_combination (sin a)^2*(sin_sq_add_cos_sq b)-(sin b)^2*(sin_sq_add_cos_sq a)
  change |sin a^2-sin b^2|=_
  rw [←difference,abs_mul]
  have h₁ : a-b=π*(p.row-(p.right-p.left)) := by dsimp [a,b];ring
  have h₂ : a+b=π*(p.col-(-p.right-p.left)) := by dsimp [a,b];ring
  rw [h₁,h₂];rfl

/-- There are equally spaced rows around the full circle, and a finite arithmetic progression of columns. -/
structure Grid where
  rows : ℕ
  intervals : ℕ
  spacing : ℝ

abbrev Address (g : Grid) := Fin g.rows × Fin (g.intervals+1)
abbrev Install := ℝ × ℝ

def sample (g : Grid) (z : Install) (v : Address g) : Probe :=
  ⟨(v.1:ℝ)/g.rows,(v.2:ℝ)*g.spacing,z.1,z.2⟩

/-- Every installation fails somewhere on the full finite grid, although each small address set
admits a separate installation placing all its discrepancies strictly below the same tolerance. -/
def obstructionLaw (τ : ℝ) (k : ℕ) (read : Probe → ℝ) : Prop :=
  ∃ g : Grid,
    (∀ z : Install, ∃ v : Address g, τ < read (sample g z v)) ∧
    (∀ subset : Finset (Address g), subset.card ≤ k → ∃ z : Install,
      ∀ v ∈ subset, read (sample g z v) < τ)

/-- No finite upper bound on certificate size exists for any strictly interior positive
tolerance in the independent-offset intensity model. -/
theorem noisy_grid_obstruction (τ : ℝ) (τpos : 0 < τ) (τhi : τ < 1) (k : ℕ) :
    obstructionLaw τ k discrepancy := by
  obtain ⟨n,m,w,nk,n2,wp,short,full,missing⟩ := tune_grid τ τpos τhi k
  let g : Grid := ⟨n,m,w⟩
  have npos : 0<n := by omega
  have rp : 0 ≤ cos (π/(2*(n:ℝ))) := cos_nonneg_of_mem_Icc ⟨by
    have pos : 0 < π/(2*(n:ℝ)) := by positivity
    linarith [pi_pos],by
    apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    have : (2:ℝ)<n := by exact_mod_cast n2
    linarith⟩
  have cp : 0 ≤ sin (π*((m:ℝ)*w)/2) := by
    apply sin_nonneg_of_mem_Icc
    have length : (m:ℝ)*w ≤ 1 := by nlinarith
    exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left length pi_pos.le,pi_pos]⟩
  refine ⟨g,?_,?_⟩
  · intro z
    obtain ⟨i,hi⟩ := nearest_row n npos (z.2-z.1)
    obtain ⟨j,hj⟩ := column_lower m w (-z.2-z.1) wp short
    refine ⟨(i,j),full.trans_le ?_⟩
    rw [factors]
    exact mul_le_mul hi hj cp (rp.trans hi)
  · intro subset size
    let rows : Finset (Fin n) := subset.image Prod.fst
    have count : rows.card < n := (Finset.card_image_le.trans size).trans_lt nk
    have absent : ∃ h : Fin n, h ∉ rows := by
      by_contra! no
      have equal : rows=Finset.univ := Finset.eq_univ_iff_forall.mpr no
      simp [equal] at count
    obtain ⟨h,absent⟩ := absent
    let a := (h:ℝ)/n-1/2
    let b := (m:ℝ)*w/2
    let z : Install := (-(a+b)/2,(a-b)/2)
    refine ⟨z,?_⟩
    intro v mem
    have diff : v.1 ≠ h := by
      intro same
      apply absent
      exact Finset.mem_image.mpr ⟨v,mem,same⟩
    have row := omitted_row v.1 h diff
    have col := column_upper m w wp short v.2
    have nonneg (d t : ℝ) : 0 ≤ response d t := abs_nonneg _
    rw [factors]
    change response _ (z.2-z.1)*response _ (-z.2-z.1)<_
    rw [show z.2-z.1=a by dsimp [z];ring,show -z.2-z.1=b by dsimp [z];ring]
    exact (mul_le_mul row col (nonneg _ _) ((nonneg _ _).trans row)).trans_lt missing

end D5.S3.Observer.Conditioning.NoisyIntensityGrid
