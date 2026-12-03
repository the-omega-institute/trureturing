/- GID: D5/S3/Observer/Conditioning/LabelledSettingDistance
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/LabelledSettingDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairwise separated labelled throat settings give a direction code with exact minimum grouped distance N−1. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.LabelledSettingDistance

abbrev Point := ℝ × ℝ
def unit (p : Point) : Prop := p.1^2+p.2^2=1
def horizontal (a p : Point) := a.1*p.1-a.2*p.2
def vertical (a p : Point) := a.2*p.1+a.1*p.2
def record (a p : Point) : ℝ × ℝ :=
  (15*|vertical a p|/(34+16*horizontal a p),15*|vertical a p|/(34-16*horizontal a p))
def distance {n : ℕ} (a : Fin n → Point) (p q : Point) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => record (a i) p ≠ record (a i) q).card

/-- Pairwise nonparallel and nonperpendicular calibrated axes. -/
def separated {n : ℕ} (a : Fin n → Point) : Prop :=
  (∀ i, unit (a i)) ∧ ∀ i j, i≠j →
    (a i).1*(a j).2-(a i).2*(a j).1≠0 ∧ (a i).1*(a j).1+(a i).2*(a j).2≠0

private theorem rot_norm {a p : Point} (ha : unit a) (hp : unit p) :
    (horizontal a p)^2+(vertical a p)^2=1 := by
  dsimp [horizontal,vertical,unit] at *
  linear_combination (p.1^2+p.2^2)*ha+hp

private theorem recover {a p q : Point} (ha : unit a) (hp : unit p) (hq : unit q)
    (he : record a p=record a q) :
    horizontal a p=horizontal a q ∨ vertical a p=0 ∧ vertical a q=0 := by
  let c := horizontal a p
  let d := horizontal a q
  let v := vertical a p
  let w := vertical a q
  have e : c^2+v^2=1 := rot_norm ha hp
  have f : d^2+w^2=1 := rot_norm ha hq
  have edge {x y : ℝ} (h : x^2+y^2=1) : -1≤x ∧ x≤1 := by
    constructor <;> nlinarith only [h,sq_nonneg y,sq_nonneg (x+1),sq_nonneg (x-1)]
  obtain ⟨c₀,c₁⟩ := edge e
  obtain ⟨d₀,d₁⟩ := edge f
  have one : 15*|v|/(34+16*c)=15*|w|/(34+16*d) := congrArg Prod.fst he
  have two : 15*|v|/(34-16*c)=15*|w|/(34-16*d) := congrArg Prod.snd he
  have h₁ := (div_eq_div_iff (by linarith : 34+16*c≠0) (by linarith : 34+16*d≠0)).mp one
  have h₂ := (div_eq_div_iff (by linarith : 34-16*c≠0) (by linarith : 34-16*d≠0)).mp two
  have hw : |v|=|w| := by linarith only [h₁,h₂]
  rw [←hw] at h₁
  have hdc : (c-d)*|v|=0 := by linarith only [h₁]
  rcases mul_eq_zero.mp hdc with hd | hv
  · exact Or.inl (sub_eq_zero.mp hd)
  · exact Or.inr ⟨abs_eq_zero.mp hv,abs_eq_zero.mp (hw ▸ hv)⟩

private theorem perpendicular {a b p : Point} (hp : unit p)
    (hx : horizontal a p=0) (hv : vertical b p=0) :
    a.1*b.1+a.2*b.2=0 := by
  dsimp [horizontal,vertical,unit] at *
  linear_combination (b.1*p.1-b.2*p.2)*hx+(a.2*p.1+a.1*p.2)*hv-(a.1*b.1+a.2*b.2)*hp

private theorem parallel {a b p : Point} (hp : unit p)
    (hx : horizontal a p=0) (hy : horizontal b p=0) :
    a.1*b.2-a.2*b.1=0 := by
  dsimp [horizontal,unit] at *
  linear_combination (b.2*p.1+b.1*p.2)*hx-(a.2*p.1+a.1*p.2)*hy-(a.1*b.2-a.2*b.1)*hp

private theorem parallels {a b p : Point} (hp : unit p)
    (hx : vertical a p=0) (hy : vertical b p=0) :
    a.1*b.2-a.2*b.1=0 := by
  dsimp [vertical,unit] at *
  linear_combination (-b.1*p.1+b.2*p.2)*hx+(a.1*p.1-a.2*p.2)*hy-(a.1*b.2-a.2*b.1)*hp

private theorem inject_coord {a p q : Point} (ha : unit a) (hp : horizontal a p=horizontal a q)
    (hv : vertical a p=vertical a q) : p=q := by
  dsimp [unit,horizontal,vertical] at *
  apply Prod.ext
  · linear_combination a.1*hp+a.2*hv-(p.1-q.1)*ha
  · linear_combination -a.2*hp+a.1*hv-(p.2-q.2)*ha

private theorem two_horizontal {a b p q : Point}
    (hd : a.1*b.2-a.2*b.1≠0) (h₁ : horizontal a p=horizontal a q)
    (h₂ : horizontal b p=horizontal b q) : p=q := by
  dsimp [horizontal] at *
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination b.2*h₁-a.2*h₂
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination b.1*h₁-a.1*h₂

private theorem vertical_pair {a p q : Point} (ha : unit a) (hp : unit p) (hq : unit q)
    (ne : p≠q) (h : vertical a p=0) (h' : vertical a q=0) : q=(-p.1,-p.2) := by
  have x := rot_norm ha hp
  have y := rot_norm ha hq
  rw [h] at x
  rw [h'] at y
  have sq : (horizontal a q)^2=(horizontal a p)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with one | two
  · exact False.elim (ne (inject_coord ha one.symm (h.trans h'.symm)))
  · apply inject_coord (a:=a) ha
    · dsimp [horizontal] at two ⊢
      linarith only [two]
    · dsimp [vertical] at h h' ⊢
      linarith only [h,h']

private theorem one_match {n : ℕ} {a : Fin n → Point} (hm : separated a)
    {p q : Point} (hp : unit p) (hq : unit q) (ne : p≠q) {i j : Fin n}
    (hi : record (a i) p=record (a i) q) (hj : record (a j) p=record (a j) q) : i=j := by
  by_contra ij
  obtain ⟨det,dot⟩ := hm.2 i j ij
  have oi := recover (hm.1 i) hp hq hi
  have oj := recover (hm.1 j) hp hq hj
  by_cases neg : q=(-p.1,-p.2)
  · subst q
    have atAxis (r : Point) (h : horizontal r p=horizontal r (-p.1,-p.2) ∨
        vertical r p=0 ∧ vertical r (-p.1,-p.2)=0) : horizontal r p=0 ∨ vertical r p=0 := by
      rcases h with h | h
      · left
        dsimp [horizontal] at *
        linarith
      · exact Or.inr h.1
    rcases atAxis _ oi with h | h <;> rcases atAxis _ oj with k | k
    · exact det (parallel hp h k)
    · exact dot (perpendicular hp h k)
    · exact dot (by simpa [mul_comm,add_comm] using perpendicular hp k h)
    · exact det (parallels hp h k)
  · rcases oi with oi | oi
    · rcases oj with oj | oj
      · exact ne (two_horizontal det oi oj)
      · exact neg (vertical_pair (hm.1 j) hp hq ne oj.1 oj.2)
    · exact neg (vertical_pair (hm.1 i) hp hq ne oi.1 oi.2)

private theorem bound {n : ℕ} {a : Fin n → Point} (hm : separated a)
    {p q : Point} (hp : unit p) (hq : unit q) (ne : p≠q) : n-1≤distance a p q := by
  classical
  let agree := Finset.univ.filter fun i => record (a i) p=record (a i) q
  have card : agree.card≤1 := Finset.card_le_one.mpr fun i hi j hj =>
    one_match hm hp hq ne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i => record (a i) p=record (a i) q)
  change agree.card+distance a p q=Finset.univ.card at total
  simp only [Finset.card_univ,Fintype.card_fin] at total
  omega

/-- A setting list carries its own finite length. -/
abbrev Menu := Σ n : ℕ, Fin n → Point

/-- The number of unequal labelled blocks in the two candidate records. -/
def observed (menu : Menu) (states : Point × Point) : ℕ :=
  distance menu.2 states.1 states.2

/-- Every two distinct unit directions disagree on all but at most one labelled
setting. For any nonempty separated menu, a distinct pair attains that distance. -/
theorem exact_group_distance (menu : Menu) (states : Point × Point) (hm : separated menu.2)
    (hn : 0<menu.1) (hp : unit states.1) (hq : unit states.2) (ne : states.1≠states.2) :
    menu.1-1≤observed menu states ∧
      ∃ v w : Point, unit v ∧ unit w ∧ v≠w ∧ distance menu.2 v w=menu.1-1 := by
  obtain ⟨n,a⟩ := menu
  obtain ⟨p,q⟩ := states
  change n-1≤distance a p q ∧ ∃ v w : Point, unit v ∧ unit w ∧ v≠w ∧ distance a v w=n-1
  classical
  refine ⟨bound hm hp hq ne,?_⟩
  let i : Fin n := ⟨0,hn⟩
  let a₀ := a i
  let v : Point := (a₀.1,-a₀.2)
  let w : Point := (-a₀.1,a₀.2)
  have hu : unit a₀ := hm.1 i
  have hv : unit v := by simpa [unit,v] using hu
  have hw : unit w := by simpa [unit,w] using hu
  have neq : v≠w := by
    intro eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    change a₀.1= -a₀.1 at a
    change -a₀.2=a₀.2 at b
    have hx : a₀.1=0 := by linarith
    have hy : a₀.2=0 := by linarith
    norm_num [unit,hx,hy] at hu
  have hit : record (a i) v=record (a i) w := by
    have z : vertical (a i) v=0 := by dsimp [v,a₀,vertical]; ring
    have z' : vertical (a i) w=0 := by dsimp [w,a₀,vertical]; ring
    simp [record,z,z']
  have upper : distance a v w≤n-1 := by
    have sub : (Finset.univ.filter fun j => record (a j) v≠record (a j) w) ⊆
        (Finset.univ.erase i) := by
      intro j hj
      apply Finset.mem_erase.mpr
      exact ⟨fun eq => (Finset.mem_filter.mp hj).2 (eq ▸ hit),Finset.mem_univ _⟩
    simpa [distance,Finset.card_erase_of_mem] using Finset.card_le_card sub
  exact ⟨v,w,hv,hw,neq,le_antisymm upper (bound hm hv hw neq)⟩

end D5.S3.Observer.Conditioning.LabelledSettingDistance
