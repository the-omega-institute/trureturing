/- GID: D5/S3/Quantum/Recovery/Projection/LiteralDirectedRoot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/LiteralDirectedRoot
   mirror-E: none(waiver:exact-directed-root-incidence-certificate)
   anchors: []
   utility: none
   digest: Literal three-source physical incidence optimum attained by a necessarily nonreversible stationary decoder. -/
import D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
import Mathlib.Tactic
namespace D5.S3.Quantum.Recovery.Projection.LiteralDirectedRoot
open scoped BigOperators
open D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false
def Bnd (x lo hi : ℝ) : Prop := lo≤x ∧ x≤hi
theorem Bnd.of_eq {x y l u : ℝ} (h : x=y) (hy : Bnd y l u) : Bnd x l u := by simpa [h] using hy
theorem badd {x y lx ux ly uy L U : ℝ}
  (hx : Bnd x lx ux) (hy : Bnd y ly uy) (hl : L≤lx+ly) (hu : ux+uy≤U) :
  Bnd (x+y) L U := ⟨le_trans hl (add_le_add hx.1 hy.1),le_trans (add_le_add hx.2 hy.2) hu⟩
theorem bsub {x y lx ux ly uy L U : ℝ}
  (hx : Bnd x lx ux) (hy : Bnd y ly uy) (hl : L≤lx-uy) (hu : ux-ly≤U) :
  Bnd (x-y) L U := ⟨le_trans hl (sub_le_sub hx.1 hy.2),le_trans (sub_le_sub hx.2 hy.1) hu⟩
theorem bmul {x y lx ux ly uy L U : ℝ}
  (hx : Bnd x lx ux) (hy : Bnd y ly uy) (hx0 : 0≤lx) (hy0 : 0≤ly)
  (hl : L≤lx*ly) (hu : ux*uy≤U) :
  Bnd (x*y) L U := by
  have hx' : 0≤x := hx0.trans hx.1
  have hy' : 0≤y := hy0.trans hy.1
  exact ⟨hl.trans (mul_le_mul hx.1 hy.1 hy0 hx'),
    (mul_le_mul hx.2 hy.2 hy' (hx'.trans hx.2)).trans hu⟩
theorem bdiv {x y lx ux ly uy L U : ℝ}
  (hx : Bnd x lx ux) (hy : Bnd y ly uy) (hx0 : 0≤lx) (hy0 : 0<ly)
  (hl : L≤lx/uy) (hu : ux/ly≤U) :
  Bnd (x/y) L U := by
  have hx' : 0≤x := hx0.trans hx.1
  have hy' : 0<y := hy0.trans_le hy.1
  have huy : 0<uy := hy'.trans_le hy.2
  have hux : 0≤ux := hx'.trans hx.2
  exact ⟨hl.trans (div_le_div₀ hx' hx.1 hy' hy.2),
    (div_le_div₀ hux hx.2 hy0 hy.1).trans hu⟩

def lo : ℝ := 96324233818079/100000000000000
def hi : ℝ := 96324233818080/100000000000000
def den (t : ℝ) : Fin 3 → ℝ := ![35*t-20,20*t-5,32*t-17]
def n : Fin 3 → ℝ := ![5,7,2]
def h (t : ℝ) (i : Fin 3) : ℝ := den t i/14
def r (t : ℝ) (i : Fin 3) : ℝ := n i/den t i
def s : ℝ := 3/2500
def l01 (t : ℝ) : ℝ := t*r t 0*r t 1*den t 1/den t 0
def l12 (t : ℝ) : ℝ := t*r t 1*r t 2*den t 1/den t 2
def l02 (t : ℝ) : ℝ := t*r t 0*r t 2*den t 2/den t 0
def A (t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![r t 0-l01 t-l02 t,l01 t-s,l02 t+s],
    ![l01 t,r t 1-l01 t-l12 t,l12 t],
    ![l02 t,l12 t+s,r t 2-l02 t-l12 t-s]]
def K (t : ℝ) (i j : Fin 3) : ℝ := A t i j/r t i
def cap (t : ℝ) : Fin 3 → ℝ := ![21*t-20,6*t-5,18*t-17]
def Ctest (t : ℝ) : ℝ :=
  (r t 0-l01 t-l02 t-r t 0*r t 0)*(9/100)+
 (r t 1-l01 t-l12 t-r t 1*r t 1)-(6/10)*(l01 t-r t 0*r t 1)
theorem root_exists : ∃ t : ℝ, lo≤t ∧ t≤hi ∧ (∑ i,r t i)=1 := by
  let I := Set.Icc lo hi
  let f : ℝ → ℝ := fun t=>5/(35*t-20)+7/(20*t-5)+2/(32*t-17)
  have hc1 : ContinuousOn (fun t : ℝ=>5/(35*t-20)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hc2 : ContinuousOn (fun t : ℝ=>7/(20*t-5)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hc3 : ContinuousOn (fun t : ℝ=>2/(32*t-17)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hf : ContinuousOn f I := (hc1.add hc2).add hc3
  have hb : (1:ℝ)∈Set.Icc (f hi) (f lo) := by norm_num [Set.mem_Icc,f,lo,hi]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [lo,hi] : lo≤hi) hf hb
  exact ⟨t,ht.1,ht.2,by simpa [r,n,den,Fin.sum_univ_three,f] using he⟩

set_option maxHeartbeats 4000000 in
theorem literal_numerics (t : ℝ) (htl : lo≤t) (htu : t≤hi) : 
    (∀ i,0<den t i) ∧ (∀ i,0<r t i) ∧ (∀ i j,0<A t i j) ∧
    t*r t 0*r t 1*den t 0/den t 1≤A t 0 1 ∧
    t*r t 0*r t 2*den t 0/den t 2≤A t 0 2 ∧
    t*r t 2*r t 1*den t 2/den t 1≤A t 2 1 ∧
    (0≤hess (r t) (K t) 0 0 ∧ 0≤hess (r t) (K t) 1 1 ∧
      0≤hess (r t) (K t) 0 0*hess (r t) (K t) 1 1-(hess (r t) (K t) 0 1)^2) ∧
    finitePairs (r t) (K t) ∧ Ctest t<0 := by
  have b_tt : Bnd t (9632423381807900/10000000000000000:ℝ) (9632423381808000/10000000000000000:ℝ) := ⟨by unfold lo at htl; linarith only [htl],by unfold hi at htu; linarith only [htu]⟩
  have b_c0 : Bnd (2:ℝ) (20000000000000000/10000000000000000:ℝ) (20000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c1 : Bnd (3:ℝ) (30000000000000000/10000000000000000:ℝ) (30000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c2 : Bnd (5:ℝ) (50000000000000000/10000000000000000:ℝ) (50000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c3 : Bnd (7:ℝ) (70000000000000000/10000000000000000:ℝ) (70000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c4 : Bnd (14:ℝ) (140000000000000000/10000000000000000:ℝ) (140000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c5 : Bnd (20:ℝ) (200000000000000000/10000000000000000:ℝ) (200000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c6 : Bnd (17:ℝ) (170000000000000000/10000000000000000:ℝ) (170000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c7 : Bnd (35:ℝ) (350000000000000000/10000000000000000:ℝ) (350000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c8 : Bnd (32:ℝ) (320000000000000000/10000000000000000:ℝ) (320000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c9 : Bnd (10:ℝ) (100000000000000000/10000000000000000:ℝ) (100000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c10 : Bnd (1250:ℝ) (12500000000000000000/10000000000000000:ℝ) (12500000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  have b_c11 : Bnd (3/2500:ℝ) (12000000000000/10000000000000000:ℝ) (12000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v12 : ℝ := (35:ℝ)*t
  have b_v12 : Bnd v12 (337134818363276500/10000000000000000:ℝ) (337134818363280000/10000000000000000:ℝ) := bmul b_c7 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v13 : ℝ := v12-(20:ℝ)
  have b_v13 : Bnd v13 (137134818363276500/10000000000000000:ℝ) (137134818363280000/10000000000000000:ℝ) := bsub b_v12 b_c5 (by norm_num) (by norm_num)
  let v14 : ℝ := (20:ℝ)*t
  have b_v14 : Bnd v14 (192648467636158000/10000000000000000:ℝ) (192648467636160000/10000000000000000:ℝ) := bmul b_c5 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v15 : ℝ := v14-(5:ℝ)
  have b_v15 : Bnd v15 (142648467636158000/10000000000000000:ℝ) (142648467636160000/10000000000000000:ℝ) := bsub b_v14 b_c2 (by norm_num) (by norm_num)
  let v16 : ℝ := (32:ℝ)*t
  have b_v16 : Bnd v16 (308237548217852800/10000000000000000:ℝ) (308237548217856000/10000000000000000:ℝ) := bmul b_c8 b_tt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v17 : ℝ := v16-(17:ℝ)
  have b_v17 : Bnd v17 (138237548217852800/10000000000000000:ℝ) (138237548217856000/10000000000000000:ℝ) := bsub b_v16 b_c6 (by norm_num) (by norm_num)
  let v18 : ℝ := (5:ℝ)/v13
  have b_v18 : Bnd v18 (3646047050395793/10000000000000000:ℝ) (3646047050395887/10000000000000000:ℝ) := bdiv b_c2 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v19 : ℝ := (7:ℝ)/v15
  have b_v19 : Bnd v19 (4907168030612316/10000000000000000:ℝ) (4907168030612386/10000000000000000:ℝ) := bdiv b_c3 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v20 : ℝ := (2:ℝ)/v17
  have b_v20 : Bnd v20 (1446784918991830/10000000000000000:ℝ) (1446784918991864/10000000000000000:ℝ) := bdiv b_c0 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v21 : ℝ := v13/(14:ℝ)
  have b_v21 : Bnd v21 (9795344168805464/10000000000000000:ℝ) (9795344168805715/10000000000000000:ℝ) := bdiv b_v13 b_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v22 : ℝ := v15/(14:ℝ)
  have b_v22 : Bnd v22 (10189176259725571/10000000000000000:ℝ) (10189176259725715/10000000000000000:ℝ) := bdiv b_v15 b_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v23 : ℝ := v17/(14:ℝ)
  have b_v23 : Bnd v23 (9874110586989485/10000000000000000:ℝ) (9874110586989715/10000000000000000:ℝ) := bdiv b_v17 b_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v24 : ℝ := t*v18
  have b_v24 : Bnd v24 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v25 : ℝ := v24*v19
  have b_v25 : Bnd v25 (1723410605733773/10000000000000000:ℝ) (1723410605733862/10000000000000000:ℝ) := bmul b_v24 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v26 : ℝ := v25*v15
  have b_v26 : Bnd v26 (24584188201582557/10000000000000000:ℝ) (24584188201584172/10000000000000000:ℝ) := bmul b_v25 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v27 : ℝ := v26/v13
  have b_v27 : Bnd v27 (1792702137575103/10000000000000000:ℝ) (1792702137575267/10000000000000000:ℝ) := bdiv b_v26 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v28 : ℝ := t*v19
  have b_v28 : Bnd v28 (4726792007653029/10000000000000000:ℝ) (4726792007653147/10000000000000000:ℝ) := bmul b_tt b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v29 : ℝ := v28*v20
  have b_v29 : Bnd v29 (683865139188351/10000000000000000:ℝ) (683865139188385/10000000000000000:ℝ) := bmul b_v28 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v30 : ℝ := v29*v15
  have b_v30 : Bnd v30 (9755231417500617/10000000000000000:ℝ) (9755231417501240/10000000000000000:ℝ) := bmul b_v29 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v31 : ℝ := v30/v17
  have b_v31 : Bnd v31 (705686084805759/10000000000000000:ℝ) (705686084805821/10000000000000000:ℝ) := bdiv b_v30 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v32 : ℝ := t*v18
  have b_v32 : Bnd v32 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v33 : ℝ := v32*v20
  have b_v33 : Bnd v33 (508114753367243/10000000000000000:ℝ) (508114753367274/10000000000000000:ℝ) := bmul b_v32 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v34 : ℝ := v33*v17
  have b_v34 : Bnd v34 (7024053771880663/10000000000000000:ℝ) (7024053771881255/10000000000000000:ℝ) := bmul b_v33 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v35 : ℝ := v34/v13
  have b_v35 : Bnd v35 (512200610735738/10000000000000000:ℝ) (512200610735796/10000000000000000:ℝ) := bdiv b_v34 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v36 : ℝ := v18-v27
  have b_v36 : Bnd v36 (1853344912820526/10000000000000000:ℝ) (1853344912820784/10000000000000000:ℝ) := bsub b_v18 b_v27 (by norm_num) (by norm_num)
  let v37 : ℝ := v36-v35
  have b_v37 : Bnd v37 (1341144302084730/10000000000000000:ℝ) (1341144302085046/10000000000000000:ℝ) := bsub b_v36 b_v35 (by norm_num) (by norm_num)
  let v38 : ℝ := v27-(3/2500:ℝ)
  have b_v38 : Bnd v38 (1780702137575103/10000000000000000:ℝ) (1780702137575267/10000000000000000:ℝ) := bsub b_v27 b_c11 (by norm_num) (by norm_num)
  let v39 : ℝ := v35+(3/2500:ℝ)
  have b_v39 : Bnd v39 (524200610735738/10000000000000000:ℝ) (524200610735796/10000000000000000:ℝ) := badd b_v35 b_c11 (by norm_num) (by norm_num)
  let v40 : ℝ := v19-v27
  have b_v40 : Bnd v40 (3114465893037049/10000000000000000:ℝ) (3114465893037283/10000000000000000:ℝ) := bsub b_v19 b_v27 (by norm_num) (by norm_num)
  let v41 : ℝ := v40-v31
  have b_v41 : Bnd v41 (2408779808231228/10000000000000000:ℝ) (2408779808231524/10000000000000000:ℝ) := bsub b_v40 b_v31 (by norm_num) (by norm_num)
  let v42 : ℝ := v31+(3/2500:ℝ)
  have b_v42 : Bnd v42 (717686084805759/10000000000000000:ℝ) (717686084805821/10000000000000000:ℝ) := badd b_v31 b_c11 (by norm_num) (by norm_num)
  let v43 : ℝ := v20-v35
  have b_v43 : Bnd v43 (934584308256034/10000000000000000:ℝ) (934584308256126/10000000000000000:ℝ) := bsub b_v20 b_v35 (by norm_num) (by norm_num)
  let v44 : ℝ := v43-v31
  have b_v44 : Bnd v44 (228898223450213/10000000000000000:ℝ) (228898223450367/10000000000000000:ℝ) := bsub b_v43 b_v31 (by norm_num) (by norm_num)
  let v45 : ℝ := v44-(3/2500:ℝ)
  have b_v45 : Bnd v45 (216898223450213/10000000000000000:ℝ) (216898223450367/10000000000000000:ℝ) := bsub b_v44 b_c11 (by norm_num) (by norm_num)
  let v46 : ℝ := v37/v18
  have b_v46 : Bnd v46 (3678351605306653/10000000000000000:ℝ) (3678351605307616/10000000000000000:ℝ) := bdiv b_v37 b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v47 : ℝ := v38/v18
  have b_v47 : Bnd v47 (4883925283909198/10000000000000000:ℝ) (4883925283909775/10000000000000000:ℝ) := bdiv b_v38 b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v48 : ℝ := v39/v18
  have b_v48 : Bnd v48 (1437723110783280/10000000000000000:ℝ) (1437723110783477/10000000000000000:ℝ) := bdiv b_v39 b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v49 : ℝ := v27/v19
  have b_v49 : Bnd v49 (3653231612187904/10000000000000000:ℝ) (3653231612188291/10000000000000000:ℝ) := bdiv b_v27 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v50 : ℝ := v41/v19
  have b_v50 : Bnd v50 (4908696407387187/10000000000000000:ℝ) (4908696407387861/10000000000000000:ℝ) := bdiv b_v41 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v51 : ℝ := v31/v19
  have b_v51 : Bnd v51 (1438071980424304/10000000000000000:ℝ) (1438071980424452/10000000000000000:ℝ) := bdiv b_v31 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v52 : ℝ := v35/v20
  have b_v52 : Bnd v52 (3540267831189760/10000000000000000:ℝ) (3540267831190245/10000000000000000:ℝ) := bdiv b_v35 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v53 : ℝ := v42/v20
  have b_v53 : Bnd v53 (4960558237680903/10000000000000000:ℝ) (4960558237681449/10000000000000000:ℝ) := bdiv b_v42 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v54 : ℝ := v45/v20
  have b_v54 : Bnd v54 (1499173931128271/10000000000000000:ℝ) (1499173931129371/10000000000000000:ℝ) := bdiv b_v45 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v55 : ℝ := v46-v18
  have b_v55 : Bnd v55 (32304554910766/10000000000000000:ℝ) (32304554911823/10000000000000000:ℝ) := bsub b_v46 b_v18 (by norm_num) (by norm_num)
  let v56 : ℝ := v50-v19
  have b_v56 : Bnd v56 (1528376774801/10000000000000000:ℝ) (1528376775545/10000000000000000:ℝ) := bsub b_v50 b_v19 (by norm_num) (by norm_num)
  let v57 : ℝ := v54-v20
  have b_v57 : Bnd v57 (52389012136407/10000000000000000:ℝ) (52389012137541/10000000000000000:ℝ) := bsub b_v54 b_v20 (by norm_num) (by norm_num)
  let v58 : ℝ := v18*v46
  have b_v58 : Bnd v58 (1341144302084695/10000000000000000:ℝ) (1341144302085081/10000000000000000:ℝ) := bmul b_v18 b_v46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v59 : ℝ := v18*v46
  have b_v59 : Bnd v59 (1341144302084695/10000000000000000:ℝ) (1341144302085081/10000000000000000:ℝ) := bmul b_v18 b_v46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v60 : ℝ := v58+v59
  have b_v60 : Bnd v60 (2682288604169390/10000000000000000:ℝ) (2682288604170162/10000000000000000:ℝ) := badd b_v58 b_v59 (by norm_num) (by norm_num)
  let v61 : ℝ := v60/(2:ℝ)
  have b_v61 : Bnd v61 (1341144302084695/10000000000000000:ℝ) (1341144302085081/10000000000000000:ℝ) := bdiv b_v60 b_c0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v62 : ℝ := v18*v46
  have b_v62 : Bnd v62 (1341144302084695/10000000000000000:ℝ) (1341144302085081/10000000000000000:ℝ) := bmul b_v18 b_v46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v63 : ℝ := v62*v46
  have b_v63 : Bnd v63 (493320029652110/10000000000000000:ℝ) (493320029652382/10000000000000000:ℝ) := bmul b_v62 b_v46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v64 : ℝ := v19*v49
  have b_v64 : Bnd v64 (1792702137575077/10000000000000000:ℝ) (1792702137575293/10000000000000000:ℝ) := bmul b_v19 b_v49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v65 : ℝ := v64*v49
  have b_v65 : Bnd v65 (654915612022610/10000000000000000:ℝ) (654915612022759/10000000000000000:ℝ) := bmul b_v64 b_v49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v66 : ℝ := v63+v65
  have b_v66 : Bnd v66 (1148235641674720/10000000000000000:ℝ) (1148235641675141/10000000000000000:ℝ) := badd b_v63 b_v65 (by norm_num) (by norm_num)
  let v67 : ℝ := v20*v52
  have b_v67 : Bnd v67 (512200610735725/10000000000000000:ℝ) (512200610735809/10000000000000000:ℝ) := bmul b_v20 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v68 : ℝ := v67*v52
  have b_v68 : Bnd v68 (181332734530343/10000000000000000:ℝ) (181332734530399/10000000000000000:ℝ) := bmul b_v67 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v69 : ℝ := v66+v68
  have b_v69 : Bnd v69 (1329568376205063/10000000000000000:ℝ) (1329568376205540/10000000000000000:ℝ) := badd b_v66 b_v68 (by norm_num) (by norm_num)
  let v70 : ℝ := v61-v69
  have b_v70 : Bnd v70 (11575925879155/10000000000000000:ℝ) (11575925880018/10000000000000000:ℝ) := bsub b_v61 b_v69 (by norm_num) (by norm_num)
  let v71 : ℝ := v18*v47
  have b_v71 : Bnd v71 (1780702137575056/10000000000000000:ℝ) (1780702137575314/10000000000000000:ℝ) := bmul b_v18 b_v47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v72 : ℝ := v19*v49
  have b_v72 : Bnd v72 (1792702137575077/10000000000000000:ℝ) (1792702137575293/10000000000000000:ℝ) := bmul b_v19 b_v49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v73 : ℝ := v71+v72
  have b_v73 : Bnd v73 (3573404275150133/10000000000000000:ℝ) (3573404275150607/10000000000000000:ℝ) := badd b_v71 b_v72 (by norm_num) (by norm_num)
  let v74 : ℝ := v73/(2:ℝ)
  have b_v74 : Bnd v74 (1786702137575066/10000000000000000:ℝ) (1786702137575304/10000000000000000:ℝ) := bdiv b_v73 b_c0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v75 : ℝ := v18*v46
  have b_v75 : Bnd v75 (1341144302084695/10000000000000000:ℝ) (1341144302085081/10000000000000000:ℝ) := bmul b_v18 b_v46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v76 : ℝ := v75*v47
  have b_v76 : Bnd v76 (655004856632219/10000000000000000:ℝ) (655004856632486/10000000000000000:ℝ) := bmul b_v75 b_v47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v77 : ℝ := v19*v49
  have b_v77 : Bnd v77 (1792702137575077/10000000000000000:ℝ) (1792702137575293/10000000000000000:ℝ) := bmul b_v19 b_v49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v78 : ℝ := v77*v50
  have b_v78 : Bnd v78 (879983054223011/10000000000000000:ℝ) (879983054223238/10000000000000000:ℝ) := bmul b_v77 b_v50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v79 : ℝ := v76+v78
  have b_v79 : Bnd v79 (1534987910855230/10000000000000000:ℝ) (1534987910855724/10000000000000000:ℝ) := badd b_v76 b_v78 (by norm_num) (by norm_num)
  let v80 : ℝ := v20*v52
  have b_v80 : Bnd v80 (512200610735725/10000000000000000:ℝ) (512200610735809/10000000000000000:ℝ) := bmul b_v20 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v81 : ℝ := v80*v53
  have b_v81 : Bnd v81 (254080095893029/10000000000000000:ℝ) (254080095893099/10000000000000000:ℝ) := bmul b_v80 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v82 : ℝ := v79+v81
  have b_v82 : Bnd v82 (1789068006748259/10000000000000000:ℝ) (1789068006748823/10000000000000000:ℝ) := badd b_v79 b_v81 (by norm_num) (by norm_num)
  let v83 : ℝ := v74-v82
  have b_v83 : Bnd v83 (-2365869173757/10000000000000000:ℝ) (-2365869172955/10000000000000000:ℝ) := bsub b_v74 b_v82 (by norm_num) (by norm_num)
  let v84 : ℝ := v19*v50
  have b_v84 : Bnd v84 (2408779808231193/10000000000000000:ℝ) (2408779808231559/10000000000000000:ℝ) := bmul b_v19 b_v50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v85 : ℝ := v19*v50
  have b_v85 : Bnd v85 (2408779808231193/10000000000000000:ℝ) (2408779808231559/10000000000000000:ℝ) := bmul b_v19 b_v50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v86 : ℝ := v84+v85
  have b_v86 : Bnd v86 (4817559616462386/10000000000000000:ℝ) (4817559616463118/10000000000000000:ℝ) := badd b_v84 b_v85 (by norm_num) (by norm_num)
  let v87 : ℝ := v86/(2:ℝ)
  have b_v87 : Bnd v87 (2408779808231193/10000000000000000:ℝ) (2408779808231559/10000000000000000:ℝ) := bdiv b_v86 b_c0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v88 : ℝ := v18*v47
  have b_v88 : Bnd v88 (1780702137575056/10000000000000000:ℝ) (1780702137575314/10000000000000000:ℝ) := bmul b_v18 b_v47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v89 : ℝ := v88*v47
  have b_v89 : Bnd v89 (869681619281397/10000000000000000:ℝ) (869681619281626/10000000000000000:ℝ) := bmul b_v88 b_v47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v90 : ℝ := v19*v50
  have b_v90 : Bnd v90 (2408779808231193/10000000000000000:ℝ) (2408779808231559/10000000000000000:ℝ) := bmul b_v19 b_v50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v91 : ℝ := v90*v50
  have b_v91 : Bnd v91 (1182396879085125/10000000000000000:ℝ) (1182396879085468/10000000000000000:ℝ) := bmul b_v90 b_v50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v92 : ℝ := v89+v91
  have b_v92 : Bnd v92 (2052078498366522/10000000000000000:ℝ) (2052078498367094/10000000000000000:ℝ) := badd b_v89 b_v91 (by norm_num) (by norm_num)
  let v93 : ℝ := v20*v53
  have b_v93 : Bnd v93 (717686084805742/10000000000000000:ℝ) (717686084805838/10000000000000000:ℝ) := bmul b_v20 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v94 : ℝ := v93*v53
  have b_v94 : Bnd v94 (356012362005207/10000000000000000:ℝ) (356012362005295/10000000000000000:ℝ) := bmul b_v93 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v95 : ℝ := v92+v94
  have b_v95 : Bnd v95 (2408090860371729/10000000000000000:ℝ) (2408090860372389/10000000000000000:ℝ) := badd b_v92 b_v94 (by norm_num) (by norm_num)
  let v96 : ℝ := v87-v95
  have b_v96 : Bnd v96 (688947858804/10000000000000000:ℝ) (688947859830/10000000000000000:ℝ) := bsub b_v87 b_v95 (by norm_num) (by norm_num)
  let v97 : ℝ := v55*v56
  have b_v97 : Bnd v97 (4937353144/10000000000000000:ℝ) (4937353148/10000000000000000:ℝ) := bmul b_v55 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v98 : ℝ := v47*v49
  have b_v98 : Bnd v98 (1784211023874086/10000000000000000:ℝ) (1784211023874487/10000000000000000:ℝ) := bmul b_v47 b_v49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v99 : ℝ := v18*v19
  have b_v99 : Bnd v99 (1789176552381056/10000000000000000:ℝ) (1789176552381129/10000000000000000:ℝ) := bmul b_v18 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v100 : ℝ := v56*v57
  have b_v100 : Bnd v100 (8007014940/10000000000000000:ℝ) (8007014945/10000000000000000:ℝ) := bmul b_v56 b_v57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v101 : ℝ := v51*v53
  have b_v101 : Bnd v101 (713363980887187/10000000000000000:ℝ) (713363980887340/10000000000000000:ℝ) := bmul b_v51 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v102 : ℝ := v19*v20
  have b_v102 : Bnd v102 (709961670164873/10000000000000000:ℝ) (709961670164901/10000000000000000:ℝ) := bmul b_v19 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v103 : ℝ := v55*v57
  have b_v103 : Bnd v103 (169240371928/10000000000000000:ℝ) (169240371938/10000000000000000:ℝ) := bmul b_v55 b_v57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v104 : ℝ := v48*v52
  have b_v104 : Bnd v104 (508992487926411/10000000000000000:ℝ) (508992487926552/10000000000000000:ℝ) := bmul b_v48 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v105 : ℝ := v18*v20
  have b_v105 : Bnd v105 (527504588644727/10000000000000000:ℝ) (527504588644754/10000000000000000:ℝ) := bmul b_v18 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v106 : ℝ := t*v18
  have b_v106 : Bnd v106 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v107 : ℝ := v106*v19
  have b_v107 : Bnd v107 (1723410605733773/10000000000000000:ℝ) (1723410605733862/10000000000000000:ℝ) := bmul b_v106 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v108 : ℝ := v107*v13
  have b_v108 : Bnd v108 (23633960038264528/10000000000000000:ℝ) (23633960038266353/10000000000000000:ℝ) := bmul b_v107 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v109 : ℝ := v108/v15
  have b_v109 : Bnd v109 (1656797330522010/10000000000000000:ℝ) (1656797330522162/10000000000000000:ℝ) := bdiv b_v108 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v110 : ℝ := t*v18
  have b_v110 : Bnd v110 (3512026885940416/10000000000000000:ℝ) (3512026885940544/10000000000000000:ℝ) := bmul b_tt b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v111 : ℝ := v110*v20
  have b_v111 : Bnd v111 (508114753367243/10000000000000000:ℝ) (508114753367274/10000000000000000:ℝ) := bmul b_v110 b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v112 : ℝ := v111*v13
  have b_v112 : Bnd v112 (6968022441071790/10000000000000000:ℝ) (6968022441072394/10000000000000000:ℝ) := bmul b_v111 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v113 : ℝ := v112/v17
  have b_v113 : Bnd v113 (504061489146965/10000000000000000:ℝ) (504061489147021/10000000000000000:ℝ) := bdiv b_v112 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v114 : ℝ := t*v20
  have b_v114 : Bnd v114 (1393604488214395/10000000000000000:ℝ) (1393604488214443/10000000000000000:ℝ) := bmul b_tt b_v20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v115 : ℝ := v114*v19
  have b_v115 : Bnd v115 (683865139188351/10000000000000000:ℝ) (683865139188386/10000000000000000:ℝ) := bmul b_v114 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v116 : ℝ := v115*v17
  have b_v116 : Bnd v116 (9453584015305828/10000000000000000:ℝ) (9453584015306532/10000000000000000:ℝ) := bmul b_v115 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v117 : ℝ := v116/v15
  have b_v117 : Bnd v117 (662718932208805/10000000000000000:ℝ) (662718932208864/10000000000000000:ℝ) := bdiv b_v116 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v118 : ℝ := v18*v18
  have b_v118 : Bnd v118 (1329365909369986/10000000000000000:ℝ) (1329365909370055/10000000000000000:ℝ) := bmul b_v18 b_v18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v119 : ℝ := v37-v118
  have b_v119 : Bnd v119 (11778392714675/10000000000000000:ℝ) (11778392715060/10000000000000000:ℝ) := bsub b_v37 b_v118 (by norm_num) (by norm_num)
  have b_c120 : Bnd (9/100:ℝ) (900000000000000/10000000000000000:ℝ) (900000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v121 : ℝ := v119*(9/100:ℝ)
  have b_v121 : Bnd v121 (1060055344320/10000000000000000:ℝ) (1060055344356/10000000000000000:ℝ) := bmul b_v119 b_c120 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v122 : ℝ := v19*v19
  have b_v122 : Bnd v122 (2408029808066355/10000000000000000:ℝ) (2408029808066425/10000000000000000:ℝ) := bmul b_v19 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v123 : ℝ := v41-v122
  have b_v123 : Bnd v123 (750000164803/10000000000000000:ℝ) (750000165169/10000000000000000:ℝ) := bsub b_v41 b_v122 (by norm_num) (by norm_num)
  let v124 : ℝ := v121+v123
  have b_v124 : Bnd v124 (1810055509123/10000000000000000:ℝ) (1810055509525/10000000000000000:ℝ) := badd b_v121 b_v123 (by norm_num) (by norm_num)
  have b_c125 : Bnd (6/10:ℝ) (6000000000000000/10000000000000000:ℝ) (6000000000000000/10000000000000000:ℝ) := by norm_num [Bnd]
  let v126 : ℝ := v18*v19
  have b_v126 : Bnd v126 (1789176552381056/10000000000000000:ℝ) (1789176552381129/10000000000000000:ℝ) := bmul b_v18 b_v19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v127 : ℝ := v27-v126
  have b_v127 : Bnd v127 (3525585193974/10000000000000000:ℝ) (3525585194211/10000000000000000:ℝ) := bsub b_v27 b_v126 (by norm_num) (by norm_num)
  let v128 : ℝ := (6/10:ℝ)*v127
  have b_v128 : Bnd v128 (2115351116384/10000000000000000:ℝ) (2115351116527/10000000000000000:ℝ) := bmul b_c125 b_v127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v129 : ℝ := v124-v128
  have b_v129 : Bnd v129 (-305295607404/10000000000000000:ℝ) (-305295606859/10000000000000000:ℝ) := bsub b_v124 b_v128 (by norm_num) (by norm_num)
  have denpos0 : 0<den t 0 := by change 0<v13; linarith only [b_v13.1]
  have rpos0 : 0<r t 0 := by change 0<v18; linarith only [b_v18.1]
  have apos00 : 0<A t 0 0 := by change 0<v37; linarith only [b_v37.1]
  have apos01 : 0<A t 0 1 := by change 0<v38; linarith only [b_v38.1]
  have apos02 : 0<A t 0 2 := by change 0<v39; linarith only [b_v39.1]
  have dg0 : r t 0≤K t 0 0 := by
    change v18≤v46
    have hb : (32304554910766/10000000000000000:ℝ)≤v46-v18 := b_v55.1
    linarith only [hb]
  have denpos1 : 0<den t 1 := by change 0<v15; linarith only [b_v15.1]
  have rpos1 : 0<r t 1 := by change 0<v19; linarith only [b_v19.1]
  have apos10 : 0<A t 1 0 := by change 0<v27; linarith only [b_v27.1]
  have apos11 : 0<A t 1 1 := by change 0<v41; linarith only [b_v41.1]
  have apos12 : 0<A t 1 2 := by change 0<v31; linarith only [b_v31.1]
  have dg1 : r t 1≤K t 1 1 := by
    change v19≤v50
    have hb : (1528376774801/10000000000000000:ℝ)≤v50-v19 := b_v56.1
    linarith only [hb]
  have denpos2 : 0<den t 2 := by change 0<v17; linarith only [b_v17.1]
  have rpos2 : 0<r t 2 := by change 0<v20; linarith only [b_v20.1]
  have apos20 : 0<A t 2 0 := by change 0<v35; linarith only [b_v35.1]
  have apos21 : 0<A t 2 1 := by change 0<v42; linarith only [b_v42.1]
  have apos22 : 0<A t 2 2 := by change 0<v45; linarith only [b_v45.1]
  have dg2 : r t 2≤K t 2 2 := by
    change v20≤v54
    have hb : (52389012136407/10000000000000000:ℝ)≤v54-v20 := b_v57.1
    linarith only [hb]
  have floor01 : t*r t 0*r t 1*den t 0/den t 1≤A t 0 1 := by
    change v109≤v38
    linarith only [b_v109.2,b_v38.1]
  have floor02 : t*r t 0*r t 2*den t 0/den t 2≤A t 0 2 := by
    change v113≤v39
    linarith only [b_v113.2,b_v39.1]
  have floor21 : t*r t 2*r t 1*den t 2/den t 1≤A t 2 1 := by
    change v117≤v42
    linarith only [b_v117.2,b_v42.1]
  have H00 : Bnd (hess (r t) (K t) 0 0) (11575925879155/10000000000000000:ℝ) (11575925880018/10000000000000000:ℝ) := by
    unfold hess
    rw [Fin.sum_univ_three]
    exact b_v70
  have H01 : Bnd (hess (r t) (K t) 0 1) (-2365869173757/10000000000000000:ℝ) (-2365869172955/10000000000000000:ℝ) := by
    unfold hess
    rw [Fin.sum_univ_three]
    exact b_v83
  have H11 : Bnd (hess (r t) (K t) 1 1) (688947858804/10000000000000000:ℝ) (688947859830/10000000000000000:ℝ) := by
    unfold hess
    rw [Fin.sum_univ_three]
    exact b_v96
  have h00 : (1157:ℝ)/1000000≤hess (r t) (K t) 0 0 := by linarith only [H00.1]
  have h11 : (68:ℝ)/1000000≤hess (r t) (K t) 1 1 := by linarith only [H11.1]
  have hh01 : -(237:ℝ)/1000000≤hess (r t) (K t) 0 1 := by linarith only [H01.1]
  have hn01 : hess (r t) (K t) 0 1≤0 := by linarith only [H01.2]
  have hmul : (1157:ℝ)/1000000*(68/1000000)≤
      hess (r t) (K t) 0 0*hess (r t) (K t) 1 1 :=
    mul_le_mul h00 h11 (by norm_num) (by linarith)
  have hsq : (hess (r t) (K t) 0 1)^2≤((237:ℝ)/1000000)^2 := by
    have hh := mul_le_mul (show -hess (r t) (K t) 0 1≤(237:ℝ)/1000000 by linarith)
      (show -hess (r t) (K t) 0 1≤(237:ℝ)/1000000 by linarith)
      (show 0≤-hess (r t) (K t) 0 1 by linarith) (by norm_num)
    nlinarith only [hh]
  have hdet : 0≤hess (r t) (K t) 0 0*hess (r t) (K t) 1 1-(hess (r t) (K t) 0 1)^2 := by
    nlinarith only [hmul,hsq]
  have pair01 : Real.sqrt (r t 0*r t 1)≤Real.sqrt ((K t 0 0-r t 0)*(K t 1 1-r t 1))+Real.sqrt (K t 0 1*K t 1 0) := by
    change Real.sqrt v99≤Real.sqrt v97+Real.sqrt v98
    have hd : (702:ℝ)/1000000≤Real.sqrt v97 := (Real.le_sqrt (by norm_num) (by linarith only [b_v97.1])).2 (by nlinarith only [b_v97.1])
    have ha : (422399:ℝ)/1000000≤Real.sqrt v98 := (Real.le_sqrt (by norm_num) (by linarith only [b_v98.1])).2 (by nlinarith only [b_v98.1])
    have hr : Real.sqrt v99≤(422987:ℝ)/1000000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v99.2]⟩
    linarith only [hd,ha,hr]
  have pair12 : Real.sqrt (r t 1*r t 2)≤Real.sqrt ((K t 1 1-r t 1)*(K t 2 2-r t 2))+Real.sqrt (K t 1 2*K t 2 1) := by
    change Real.sqrt v102≤Real.sqrt v100+Real.sqrt v101
    have hd : (894:ℝ)/1000000≤Real.sqrt v100 := (Real.le_sqrt (by norm_num) (by linarith only [b_v100.1])).2 (by nlinarith only [b_v100.1])
    have ha : (267088:ℝ)/1000000≤Real.sqrt v101 := (Real.le_sqrt (by norm_num) (by linarith only [b_v101.1])).2 (by nlinarith only [b_v101.1])
    have hr : Real.sqrt v102≤(266452:ℝ)/1000000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v102.2]⟩
    linarith only [hd,ha,hr]
  have pair02 : Real.sqrt (r t 0*r t 2)≤Real.sqrt ((K t 0 0-r t 0)*(K t 2 2-r t 2))+Real.sqrt (K t 0 2*K t 2 0) := by
    change Real.sqrt v105≤Real.sqrt v103+Real.sqrt v104
    have hd : (4113:ℝ)/1000000≤Real.sqrt v103 := (Real.le_sqrt (by norm_num) (by linarith only [b_v103.1])).2 (by nlinarith only [b_v103.1])
    have ha : (225608:ℝ)/1000000≤Real.sqrt v104 := (Real.le_sqrt (by norm_num) (by linarith only [b_v104.1])).2 (by nlinarith only [b_v104.1])
    have hr : Real.sqrt v105≤(229675:ℝ)/1000000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v105.2]⟩
    linarith only [hd,ha,hr]
  have pair10 : Real.sqrt (r t 1*r t 0)≤Real.sqrt ((K t 1 1-r t 1)*(K t 0 0-r t 0))+Real.sqrt (K t 1 0*K t 0 1) := by
    rw [mul_comm (r t 1) (r t 0),mul_comm (K t 1 1-r t 1) (K t 0 0-r t 0),mul_comm (K t 1 0) (K t 0 1)]
    exact pair01
  have pair20 : Real.sqrt (r t 2*r t 0)≤Real.sqrt ((K t 2 2-r t 2)*(K t 0 0-r t 0))+Real.sqrt (K t 2 0*K t 0 2) := by
    rw [mul_comm (r t 2) (r t 0),mul_comm (K t 2 2-r t 2) (K t 0 0-r t 0),mul_comm (K t 2 0) (K t 0 2)]
    exact pair02
  have pair21 : Real.sqrt (r t 2*r t 1)≤Real.sqrt ((K t 2 2-r t 2)*(K t 1 1-r t 1))+Real.sqrt (K t 2 1*K t 1 2) := by
    rw [mul_comm (r t 2) (r t 1),mul_comm (K t 2 2-r t 2) (K t 1 1-r t 1),mul_comm (K t 2 1) (K t 1 2)]
    exact pair12
  have hpairs : finitePairs (r t) (K t) := by
    constructor
    · intro i
      fin_cases i
      · exact dg0
      · exact dg1
      · exact dg2
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals first
        | exact pair01
        | exact pair02
        | exact pair12
        | exact pair10
        | exact pair20
        | exact pair21
  have hct : Ctest t<0 := by
    change v129<0
    linarith only [b_v129.2]
  refine ⟨?_,?_,?_,floor01,floor02,floor21,⟨by linarith,by linarith,hdet⟩,hpairs,hct⟩
  · intro i
    fin_cases i
    · exact denpos0
    · exact denpos1
    · exact denpos2
  · intro i
    fin_cases i
    · exact rpos0
    · exact rpos1
    · exact rpos2
  · intro i j
    fin_cases i <;> fin_cases j
    all_goals first | exact apos00 | exact apos01 | exact apos02 | exact apos10 | exact apos11 | exact apos12 | exact apos20 | exact apos21 | exact apos22

theorem A_rows (t : ℝ) : ∀ i,∑ j,A t i j=r t i := by
  intro i
  fin_cases i <;> norm_num [A,Fin.sum_univ_three] <;> ring

theorem A_cols (t : ℝ) : ∀ j,∑ i,A t i j=r t j := by
  intro j
  fin_cases j <;> norm_num [A,Fin.sum_univ_three] <;> ring

theorem A_floors (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i j,t*r t i*r t j*den t i/den t j≤A t i j := by
  obtain ⟨hd,hr,ha,h01,h02,h21,_,hp,_⟩ := literal_numerics t htl htu
  have ht1 : t≤1 := by unfold hi at htu; linarith
  intro i j
  by_cases hij : i=j
  · subst j
    have hh := mul_le_mul_of_nonneg_left (hp.1 i) (hr i).le
    have he : r t i*K t i i=A t i i := by unfold K; field_simp [(hr i).ne']
    rw [he] at hh
    have hf : t*r t i*r t i*den t i/den t i=t*(r t i)^2 := by
      field_simp [(hd i).ne']
    rw [hf]
    exact (mul_le_of_le_one_left (sq_nonneg _) ht1).trans (by simpa [pow_two] using hh)
  fin_cases i <;> fin_cases j
  all_goals try exact (hij rfl).elim
  · exact h01
  · exact h02
  · change t*r t 1*r t 0*den t 1/den t 0≤l01 t
    unfold l01
    ring_nf
    exact le_rfl
  · exact le_rfl
  · change t*r t 2*r t 0*den t 2/den t 0≤l02 t
    unfold l02
    ring_nf
    exact le_rfl
  · exact h21

theorem K_station (t : ℝ) (hr : ∀ i,0<r t i) :
    (∀ i,∑ j,K t i j=1) ∧ (∀ j,∑ i,r t i*K t i j=r t j) := by
  constructor
  · intro i
    unfold K
    rw [←Finset.sum_div,A_rows,div_self (hr i).ne']
  · intro j
    have he (i : Fin 3) : r t i*K t i j=A t i j := by
      unfold K
      field_simp [(hr i).ne']
    simp_rw [he]
    exact A_cols t j

def B (t : ℝ) : Fin 3 → Fin 3 → ℝ := physicalB t (h t) (r t) (K t)

theorem B_nonnegative (t : ℝ) (htl : lo≤t) (htu : t≤hi) (i j : Fin 3) :
    0≤B t i j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hpos : 0<r t i*r t j*den t i/den t j := by positivity [hr i,hr j,hd i,hd j]
  have he : h t j/h t i*K t i j/r t j=A t i j/(r t i*r t j*den t i/den t j) := by
    unfold h K
    field_simp [(hr i).ne',(hr j).ne',(hd i).ne',(hd j).ne']
  unfold B physicalB
  rw [he,sub_nonneg,le_div_iff₀ hpos]
  have hEq : t*(r t i*r t j*den t i/den t j)=t*r t i*r t j*den t i/den t j := by ring
  rw [hEq]
  exact A_floors t htl htu i j

theorem B_caps (t : ℝ) (htl : lo≤t) (htu : t≤hi) (j : Fin 3) :
    ∑ i,n i*B t i j=cap t j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hn (i : Fin 3) : n i=r t i*den t i := by
    unfold r
    field_simp [(hd i).ne']
  have he (i : Fin 3) : n i*(t+B t i j)=den t j/r t j*A t i j := by
    rw [hn i]
    unfold B physicalB h K
    field_simp [(hr i).ne',(hr j).ne',(hd i).ne']
    ring
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ)=>he i)
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,A_cols] at hsum
  have hs : (∑ i,n i)=14 := by norm_num [n,Fin.sum_univ_three]
  rw [hs] at hsum
  have hprod : den t j/r t j*r t j=den t j := by field_simp [(hr j).ne']
  rw [hprod] at hsum
  have hcap : den t j-14*t=cap t j := by fin_cases j <;> norm_num [den,cap] <;> ring
  linarith only [hsum,hcap]

theorem B_full_gate (t : ℝ) (htl : lo≤t) (htu : t≤hi) (hr : ∑ i,r t i=1) :
    ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (B t) p q := by
  obtain ⟨hd,hrp,hA,_,_,_,hH,hpairs,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; positivity [hd i]
  have hK (i j : Fin 3) : 0<K t i j := by unfold K; positivity [hA i j,hrp i]
  obtain ⟨hrow,hstat⟩ := K_station t hrp
  exact (physical_closed_test t (h t) (r t) (K t) hh hrp hr hrow hstat hK).2 ⟨hH,hpairs⟩

theorem all_matrices_lower (t T : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1)
    (hT : (20:ℝ)/21≤T) (b : Fin 3 → Fin 3 → ℝ)
    (hcap : ∀ j,(∑ i,n i*b i j)≤cap T j)
    (hgate : ∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability T b p q) : t≤T := by
  have hd (i : Fin 3) : 0<den T i := by fin_cases i <;> norm_num [den] <;> linarith
  have hn (i : Fin 3) : 0<n i := by fin_cases i <;> norm_num [n]
  have hN : (∑ i,n i)=14 := by norm_num [n,Fin.sum_univ_three]
  let q : Fin 3 → ℝ := fun i=>n i/14
  have qpos (i : Fin 3) : 0<q i := by dsimp [q]; positivity [hn i]
  have hpos (i : Fin 3) : 0<h T i := by unfold h; positivity [hd i]
  have hcol (j : Fin 3) : ∑ i,q i*(T+b i j)≤h T j := by
    have he : (∑ i,q i*(T+b i j))=(14*T+∑ i,n i*b i j)/14 := by
      unfold q
      simp only [Fin.sum_univ_three] at hN ⊢
      nlinarith only [congrArg (fun a : ℝ=>a*T) hN]
    have hf : h T j=(14*T+cap T j)/14 := by fin_cases j <;> norm_num [h,den,cap] <;> ring
    rw [he,hf]
    exact div_le_div_of_nonneg_right (by linarith only [hcap j]) (by norm_num)
  have hh := ReversibleMarkovIncidenceRoot.finite_root_lower T b q (h T) (fun i=>(qpos i).le) hpos hcol hgate
  have he (i : Fin 3) : q i/h T i=r T i := by unfold q h r; ring
  simp_rw [he] at hh
  by_contra! ht
  have htpos (i : Fin 3) : 0<den t i := (literal_numerics t htl htu).1 i
  have hden (i : Fin 3) : den T i<den t i := by fin_cases i <;> norm_num [den] <;> linarith
  have hrlt (i : Fin 3) : r t i<r T i := by
    unfold r
    exact div_lt_div_of_pos_left (hn i) (hd i) (hden i)
  have hsum : (∑ i,r t i)<∑ i,r T i := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    linarith only [hrlt 0,hrlt 1,hrlt 2]
  linarith only [hsum,hrt,hh]

theorem stationary_cov_nonneg (r : Fin 3 → ℝ) (K : Fin 3 → Fin 3 → ℝ)
    (hr : ∑ i,r i=1) (hr0 : ∀ i,0≤r i)
    (hrow : ∀ i,∑ j,K i j=1) (hstat : ∀ j,∑ i,r i*K i j=r j)
    (hK : ∀ i j,0<K i j) (hg : positiveGate r K) (z : Fin 3 → ℝ) :
    0≤(∑ i,r i*z i*app K z i)-(∑ i,r i*z i)^2 := by
  let u : Fin 3 → ℝ := fun i=>Real.sqrt (r i)
  let v : Fin 3 → ℝ := fun i=>Real.sqrt (r i)*app K z i
  have hu (i : Fin 3) : (u i)^2=r i := Real.sq_sqrt (hr0 i)
  have hv (i : Fin 3) : (v i)^2=r i*(app K z i)^2 := by simp [v,mul_pow,Real.sq_sqrt (hr0 i)]
  have huv (i : Fin 3) : u i*v i=r i*app K z i := by
    dsimp [u,v]
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hr0 i)]
  have he := station_diff r K hstat z
  simp_rw [mul_sub,Finset.sum_sub_distrib] at he
  have he' := sub_eq_zero.mp he
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp_rw [hu,hv,huv,hr,one_mul,he'] at hs
  have hq := (closed_directed_gate_iff r K hr hr0 hrow hstat hK).1 hg
  have hq' := (hessian_iff_minors r K hrow hstat).2 hq.1 z
  unfold qform curv at hq'
  simp_rw [mul_sub,Finset.sum_sub_distrib,←mul_assoc] at hq'
  linarith only [hs,hq']

theorem no_reversible_stationary (t : ℝ) (htl : lo≤t) (htu : t≤hi)
    (hr : ∑ i,r t i=1) (L : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ i,∑ j,L i j=1) (hstat : ∀ j,∑ i,r t i*L i j=r t j)
    (hL : ∀ i j,0<L i j) (hg : positiveGate (r t) L)
    (hsym : ∀ i j,r t i*L i j=r t j*L j i)
    (hfloor : ∀ i j,t*r t i*r t j*den t i/den t j≤r t i*L i j) : False := by
  obtain ⟨_,hrp,_,_,_,_,_,_,hct⟩ := literal_numerics t htl htu
  let z : Fin 3 → ℝ := ![-3/10,1,0]
  have hC := stationary_cov_nonneg (r t) L hr (fun i=>(hrp i).le) hrow hstat hL hg z
  have h01 : l01 t≤r t 0*L 0 1 := by
    rw [hsym 0 1]
    have he : l01 t=t*r t 1*r t 0*den t 1/den t 0 := by unfold l01; ring
    rw [he]; exact hfloor 1 0
  have h02 : l02 t≤r t 0*L 0 2 := by
    rw [hsym 0 2]
    have he : l02 t=t*r t 2*r t 0*den t 2/den t 0 := by unfold l02; ring
    rw [he]; exact hfloor 2 0
  have h12 : l12 t≤r t 1*L 1 2 := hfloor 1 2
  have h0 := congrArg (fun a : ℝ=>r t 0*a) (hrow 0)
  have h1 := congrArg (fun a : ℝ=>r t 1*a) (hrow 1)
  rw [Fin.sum_univ_three] at h0 h1
  have hsym01 := hsym 0 1
  have hEq : (∑ i,r t i*z i*app L z i)-(∑ i,r t i*z i)^2 =
      Ctest t-(r t 0*L 0 1-l01 t)*(169/100)-(r t 0*L 0 2-l02 t)*(9/100)-(r t 1*L 1 2-l12 t) := by
    simp [Fin.sum_univ_three,z,app,Ctest]
    nlinarith only [h0,h1,hsym01]
  rw [hEq] at hC
  linarith only [hC,hct,h01,h02,h12]

theorem literal_exact_directed_optimum :
    ∃ t : ℝ,lo≤t ∧ t≤hi ∧ (∑ i,r t i)=1 ∧
    (∀ i j,0≤B t i j) ∧
    (∀ j,(∑ i,n i*B t i j)=cap t j) ∧
    (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability t (B t) p q) ∧
    (∀ T : ℝ,(20:ℝ)/21≤T → ∀ b : Fin 3 → Fin 3 → ℝ,
      (∀ j,(∑ i,n i*b i j)≤cap T j) →
      (∀ p q : Fin 3 → ℝ,prob p → prob q → rowProbability T b p q) → t≤T) ∧
    ¬ (∃ L : Fin 3 → Fin 3 → ℝ,(∀ i,∑ j,L i j=1) ∧
      (∀ j,∑ i,r t i*L i j=r t j) ∧ (∀ i j,0<L i j) ∧ positiveGate (r t) L ∧
      (∀ i j,r t i*L i j=r t j*L j i) ∧
      (∀ i j,t*r t i*r t j*den t i/den t j≤r t i*L i j)) := by
  obtain ⟨t,htl,htu,hr⟩ := root_exists
  refine ⟨t,htl,htu,hr,B_nonnegative t htl htu,B_caps t htl htu,B_full_gate t htl htu hr,?_,?_⟩
  · intro T hT b hb hg
    exact all_matrices_lower t T htl htu hr hT b hb hg
  · rintro ⟨L,hrow,hstat,hL,hg,hsym,hfloor⟩
    exact no_reversible_stationary t htl htu hr L hrow hstat hL hg hsym hfloor

end
end D5.S3.Quantum.Recovery.Projection.LiteralDirectedRoot
