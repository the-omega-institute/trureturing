# Integral representations of rounded left endpoints

## Abstract

Integral representations of rounded left endpoints.

For n≥1 and each integer y with 0≤y≤W(n), the site p=(L_n(y),y) has an integral generator representation. This means p is the normalization vector plus the sum of c_d d over the original primitive directions, with each integer c_d between zero and the multiplicity ⌊n/max(|d₁|,|d₂|)⌋. The active supporting line fixes every nonparallel coefficient at an endpoint. Round down the upward coefficient on the active edge. If the remaining lattice offset is nonzero, its vertical component is strictly below the primitive edge rise. Its primitive direction is distinct from the edge direction. The support sign selects an inward step and the step count fits the available multiplicity.

## Lean proof declarations

**Theorem 1.1 (eval_embed).**

$$\forall\,(u\,v\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,v)\,=\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,v)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_embed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.eval_embed`.

**Theorem 1.2 (eval_add).**

$$\begin{aligned}\forall\,(u\,:\,\mathrm{MehrdadAllRadii}.P)\,(x\,y\,:\,\mathrm{MehrdadAllRadii}.R),\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(x\,+\,y)\,=\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,x\,+\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,y\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.eval_add`.

**Theorem 1.3 (eval_smul).**

$$\begin{aligned}\forall\,(u\,:\,\mathrm{MehrdadAllRadii}.P)\,(t\,:\,\mathbb{R})\,(z\,:\,\mathrm{MehrdadAllRadii}.R),\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(t\,\cdot\,z)\,=\,t\,\cdot\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,z\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.eval_smul`.

**Theorem 1.4 (eval_sum).**

$$\begin{aligned}\forall\,(u\,:\,\mathrm{MehrdadAllRadii}.P)\,(s\,:\,\mathrm{Finset}\,\mathrm{MehrdadAllRadii}.P)\,(z\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathrm{MehrdadAllRadii}.R),\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(\sum\,d\,\in\,s,\,z\,d)\,=\,\sum\,d\,\in\,s,\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(z\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.eval_sum`.

**Theorem 1.5 (embed_add).**

$$\forall\,(x\,y\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(x\,+\,y)\,=\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,x\,+\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,y$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.embed_add`.

**Theorem 1.6 (embed_smul).**

$$\forall\,(a\,:\,\mathbb{Z})\,(d\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(a\,\cdot\,d)\,=\,\mathrm{cast}\,a\,\cdot\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,d$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.embed_smul`.

**Theorem 1.7 (embed_sum).**

$$\begin{aligned}\forall\,(s\,:\,\mathrm{Finset}\,\mathrm{MehrdadAllRadii}.P)\,(f\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\sum\,d\,\in\,s,\,f\,d)\,=\,\sum\,d\,\in\,s,\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,(f\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.embed_sum`.

**Theorem 1.8 (real_coefficients).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{z\,:\,\mathrm{MehrdadAllRadii}.R\},\\z\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\\\exists\,c,\\(\forall\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,d\,\land\,c\,d\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d))\,\land\\z\,=\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadThinRing}.\mathrm{origin}\,n)\,+\\\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,c\,d\,\cdot\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.real_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.real_coefficients`.

**Theorem 1.9 (summand_bound).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,u\,:\,\mathrm{MehrdadAllRadii}.P\}\,\{t\,:\,\mathbb{R}\},\\0\,\leq\,t\,\land\,t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d)\,\Rightarrow\\t\,\cdot\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d)\,\leq\,\mathrm{cast}\,(\mathrm{max}\,0\,(\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d)\,\cdot\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.summand_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.summand_bound`.

**Theorem 1.10 (eval_coefficients).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,:\,\mathrm{MehrdadAllRadii}.P)\,(c\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathbb{R}),\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\\(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadThinRing}.\mathrm{origin}\,n)\,+\\\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,c\,d\,\cdot\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,d)\,=\\\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,(\mathrm{MehrdadThinRing}.\mathrm{origin}\,n))\,+\\\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,c\,d\,\cdot\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.eval_coefficients`.

**Theorem 1.11 (support_bound).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{z\,:\,\mathrm{MehrdadAllRadii}.R\},\\z\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\,\forall\,(u\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,z\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,u)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.support_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.support_bound`.

**Theorem 1.12 (point_rep).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{c\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathbb{Z}\},\\(\forall\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,d\,\land\,c\,d\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d))\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,c)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.point_rep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.point_rep`.

**Theorem 1.13 (endpointCoeff_bounds).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,d\,:\,\mathrm{MehrdadAllRadii}.P),\\0\,\leq\,\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d\,\land\,\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpointCoeff_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.endpointCoeff_bounds`.

**Theorem 1.14 (endpointCoeff_eval).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,d\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d\,\cdot\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,=\\\mathrm{max}\,0\,(\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d)\,\cdot\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpointCoeff_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.endpointCoeff_eval`.

**Theorem 1.15 (endpoint_support).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,(\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u)))\,=\\\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,u)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.endpoint_support`.

**Theorem 1.16 (endpoint_mem).**

$$\begin{aligned}\forall\,(n\,:\,\mathbb{N})\,(u\,:\,\mathrm{MehrdadAllRadii}.P),\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u))\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.endpoint_mem`.

**Theorem 1.17 (mem_directions).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadAllRadii}.P\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\iff\\(0\,\leq\,d.1\,\land\,d.1\,\leq\,\mathrm{cast}\,n)\,\land\,(-\mathrm{cast}\,n\,\leq\,d.2\,\land\,d.2\,\leq\,\mathrm{cast}\,n)\,\land\,(0\,<\,d.1\,\lor\,0\,<\,d.2)\,\land\,d.1.\mathrm{natAbs}.\mathrm{Coprime}\,d.2.\mathrm{natAbs}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.mem_directions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.mem_directions`.

**Theorem 1.18 (walk_left_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{R}\},\\\mathrm{MehrdadZonotopeRows}.\mathrm{prefixHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{MehrdadZonotopeRows}.\mathrm{throughHeight}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,\Rightarrow\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,(-\mathrm{cast}\,d.2,\,d.1)\,(\mathrm{MehrdadZonotopeRows}.\mathrm{walkLine}\,n\,(\mathrm{MehrdadFacets}.\mathrm{cost}\,d)\,y,\,y)\,=\\\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,(-\mathrm{cast}\,d.2,\,d.1))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.walk_left_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.walk_left_support`.

**Theorem 1.19 (coefficients_at_support).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{u\,:\,\mathrm{MehrdadAllRadii}.P\}\,\{z\,:\,\mathrm{MehrdadAllRadii}.R\},\\z\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,u\,z\,=\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,u)\,\Rightarrow\\\exists\,c,\\(\forall\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,d\,\land\,c\,d\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d))\,\land\\z\,=\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadThinRing}.\mathrm{origin}\,n)\,+\\\sum\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,c\,d\,\cdot\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,d\,\land\\\forall\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\\\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,\neq\,0\,\Rightarrow\,c\,d\,=\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.coefficients_at_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.coefficients_at_support`.

**Theorem 1.20 (primitive_parallel).**

$$\begin{aligned}\forall\,\{v\,j\,:\,\mathrm{MehrdadAllRadii}.P\},\\0\,<\,v.2\,\Rightarrow\\v.1.\mathrm{natAbs}.\mathrm{Coprime}\,v.2.\mathrm{natAbs}\,\Rightarrow\\j.1.\mathrm{natAbs}.\mathrm{Coprime}\,j.2.\mathrm{natAbs}\,\Rightarrow\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,(-v.2,\,v.1)\,j\,=\,0\,\Rightarrow\,j\,=\,v\,\lor\,j\,=\,-v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.primitive_parallel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.primitive_parallel`.

**Theorem 1.21 (directions_ne_neg).**

$$\forall\,\{n\,:\,\mathbb{N}\}\,\{i\,j\,:\,\mathrm{MehrdadAllRadii}.P\},\,i\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\,i\,\neq\,-j$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.directions_ne_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.directions_ne_neg`.

**Theorem 1.22 (update_point).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{c\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathbb{Z}\}\,\{j\,:\,\mathrm{MehrdadAllRadii}.P\},\\j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\\forall\,(t\,:\,\mathbb{Z}),\,\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,(\mathrm{Function}.\mathrm{update}\,c\,j\,(c\,j\,+\,t))\,=\,\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,c\,+\,t\,\cdot\,j\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.update_point` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.update_point`.

**Theorem 1.23 (endpoint_line).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{v\,j\,:\,\mathrm{MehrdadAllRadii}.P\},\\0\,<\,v.2\,\Rightarrow\\j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\j\,=\,v\,\lor\,j\,=\,-v\,\Rightarrow\\\forall\,\{z\,:\,\mathrm{MehrdadAllRadii}.R\},\\z\,\in\,\mathrm{MehrdadThinRing}.\mathrm{hull}\,n\,\Rightarrow\\\mathrm{MehrdadAllRadii}.\mathrm{eval}\,(-v.2,\,v.1)\,z\,=\,\mathrm{cast}\,(\mathrm{MehrdadAllRadii}.\mathrm{support}\,n\,(-v.2,\,v.1))\,\Rightarrow\\\mathrm{have}\,u\,:=\,(-v.2,\,v.1);\\\exists\,t,\\0\,\leq\,t\,\land\\t\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,j)\,\land\\z\,=\\\mathrm{MehrdadThinRing}.\mathrm{embed}\,(\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u))\,+\\t\,\cdot\,\mathrm{MehrdadThinRing}.\mathrm{embed}\,v\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.endpoint_line`.

**Theorem 1.24 (canonical_upward).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{d\,:\,\mathrm{MehrdadFacets}.\mathrm{Direction}\},\\d\,\in\,\mathrm{MehrdadFacets}.\mathrm{generators}\,n\,\Rightarrow\,\exists\,j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,j\,=\,(d.1,\,\mathrm{cast}\,d.2)\,\lor\,j\,=\,-(d.1,\,\mathrm{cast}\,d.2)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.canonical_upward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.canonical_upward`.

**Theorem 1.25 (rounded_residue).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{v\,:\,\mathrm{MehrdadAllRadii}.P\},\\0\,<\,v.2\,\Rightarrow\\-\mathrm{cast}\,n\,\leq\,v.1\,\land\,v.1\,\leq\,\mathrm{cast}\,n\,\Rightarrow\\v.2\,\leq\,\mathrm{cast}\,n\,\Rightarrow\\v.1.\mathrm{natAbs}.\mathrm{Coprime}\,v.2.\mathrm{natAbs}\,\Rightarrow\\\forall\,\{t\,:\,\mathbb{R}\},\\0\,\leq\,t\,\land\,t\,<\,1\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{Z}\},\\\mathrm{cast}\,y\,=\,t\,\cdot\,\mathrm{cast}\,v.2\,\Rightarrow\\\mathrm{have}\,r\,:=\,(\mathrm{ceil}(t\,\cdot\,\mathrm{cast}\,v.1),\,y);\\\mathrm{have}\,u\,:=\,(-v.2,\,v.1);\\r\,=\,0\,\lor\\\exists\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\\\exists\,b,\\0\,<\,b.\mathrm{natAbs}\,\land\\b.\mathrm{natAbs}\,\leq\,\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d\,\land\\\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,\neq\,0\,\land\,(b\,>\,0\,\iff\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,<\,0)\,\land\,r\,=\,b\,\cdot\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.rounded_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.rounded_residue`.

**Theorem 1.26 (add_upward_steps).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{v\,j\,:\,\mathrm{MehrdadAllRadii}.P\},\\0\,<\,v.2\,\Rightarrow\\j\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\j\,=\,v\,\lor\,j\,=\,-v\,\Rightarrow\\\forall\,\{k\,:\,\mathbb{Z}\},\\0\,\leq\,k\,\land\,k\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,j)\,\Rightarrow\\\mathrm{have}\,u\,:=\,(-v.2,\,v.1);\\\mathrm{have}\,A\,:=\,\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u);\\\exists\,c,\\(\forall\,d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,d\,\land\,c\,d\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d))\,\land\\\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,c\,=\,A\,+\,k\,\cdot\,v\,\land\\\forall\,(d\,:\,\mathrm{MehrdadAllRadii}.P),\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,\neq\,0\,\Rightarrow\,c\,d\,=\,\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.add_upward_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.add_upward_steps`.

**Theorem 1.27 (add_residue).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\}\,\{u\,d\,:\,\mathrm{MehrdadAllRadii}.P\}\,\{c\,:\,\mathrm{MehrdadAllRadii}.P\,\Rightarrow\,\mathbb{Z}\},\\d\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n\,\Rightarrow\\(\forall\,e\,\in\,\mathrm{MehrdadThinRing}.\mathrm{directions}\,n,\,0\,\leq\,c\,e\,\land\,c\,e\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,e))\,\Rightarrow\\c\,d\,=\,\mathrm{MehrdadAllRadii}.\mathrm{endpointCoeff}\,n\,u\,d\,\Rightarrow\\\forall\,\{b\,:\,\mathbb{Z}\},\\0\,<\,b.\mathrm{natAbs}\,\Rightarrow\\b.\mathrm{natAbs}\,\leq\,\mathrm{MehrdadThinRing}.\mathrm{capacity}\,n\,d\,\Rightarrow\\\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,\neq\,0\,\Rightarrow\\(b\,>\,0\,\iff\,\mathrm{MehrdadAllRadii}.\mathrm{dot}\,u\,d\,<\,0)\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,(\mathrm{MehrdadAllRadii}.\mathrm{point}\,n\,c\,+\,b\,\cdot\,d)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.add_residue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.add_residue`.

**Theorem 1.28 (left_endpoint_integral).**

$$\begin{aligned}\forall\,\{n\,:\,\mathbb{N}\},\\1\,\leq\,n\,\Rightarrow\\\forall\,\{y\,:\,\mathbb{Z}\},\\0\,\leq\,y\,\Rightarrow\\y\,\leq\,\mathrm{cast}\,(\mathrm{MehrdadFacets}.\mathrm{width}\,n)\,\Rightarrow\\\mathrm{MehrdadThinRing}.\mathrm{IntegralRepresentation}\,n\,(\mathrm{MehrdadFacets}.\mathrm{row}\,n\,(\mathrm{MehrdadFacets}.\mathrm{diagonalLevel}\,n)\,y,\,y)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.left_endpoint_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean declaration `MehrdadAllRadii.left_endpoint_integral`.

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.add_residue`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.add_upward_steps`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.canonical_upward`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.coefficients_at_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.directions_ne_neg`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_add`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_smul`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.embed_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpointCoeff_bounds`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpointCoeff_eval`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_line`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_mem`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.endpoint_support`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_add`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_coefficients`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_embed`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_smul`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.eval_sum`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.left_endpoint_integral`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.mem_directions`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.point_rep`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.primitive_parallel`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.real_coefficients`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.rounded_residue`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.summand_bound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.support_bound`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.update_point`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints.walk_left_support`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk](BoundaryWalk.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/VertexCounts](VertexCounts.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/ZonotopeRows](ZonotopeRows.md)
