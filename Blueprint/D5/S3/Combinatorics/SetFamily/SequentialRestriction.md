# Sequential preservation in a restriction system

## Abstract

Conditional binary merging preserves all finite prefix marginals over gamma-acyclic scopes.

**Definition 1.1 (The data and local law).**

Lean statement: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.RestrictionSystem`

*Formalization.* `D5/S3/Combinatorics/SetFamily/SequentialRestriction.RestrictionSystem` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an arbitrary type V, a restriction system supplies a type D(A) for every subset A of V, and a map rho(A,B):D(B) to D(A) for each inclusion A subset B. The maps obey rho(A,A)(x)=x and rho(A,B)(rho(B,C)(x))=rho(A,C)(x) whenever A subset B subset C. Lean inclusion proofs are propositionally irrelevant; they do not select different maps. Both the scope universe and the data universe are arbitrary.

It also supplies a total curried map W(A,B):D(A) to D(B) to D(A union B), equivalently a map on the product of the two input types. If rho(A intersection B,A)(x) equals rho(A intersection B,B)(y), both restrictions of W(A,B)(x,y) recover their inputs: rho(A,A union B)(W(A,B)(x,y))=x and rho(B,A union B)(W(A,B)(x,y))=y. This conditional law holds for every pair of scopes and states. No associativity, commutativity, uniqueness of gluing, separatedness or terminality of D(empty) is required.

**Definition 1.2 (The actual prefix scopes).**

Lean statement: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.prefixUnion`

*Formalization.* `D5/S3/Combinatorics/SetFamily/SequentialRestriction.prefixUnion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write U(j)=union of X(i) over i<j. The definition sets U(0)=empty, U(1)=X(0), and U(j+2)=U(j+1) union X(j+1). Thus the initial scope equality is definitional and the positive successor equality is definitional. Membership is exactly existence of an index i<j containing the point. Scopes may repeat; occurrence indices remain distinct even when their scope values coincide.

**Theorem 1.3 (Earlier scopes are included).**

$$\forall V: Type, \forall X: \mathbb{N} \Rightarrow \operatorname{Set}\left(V\right), \forall i: \mathbb{N}, \forall j: \mathbb{N}, {i < j} \Rightarrow \operatorname{X}\left(i\right) \subseteq \operatorname{U}\left(j\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/SequentialRestriction.scope_in_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For i<j the map scope_in_prefix is the set inclusion X(i) subset U(j). It is the inclusion supplied to the marginal restriction in the theorem.

**Definition 1.4 (Finite evaluation without default data).**

Lean statement: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.evaluate`

*Formalization.* `D5/S3/Combinatorics/SetFamily/SequentialRestriction.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For n a natural number, X a sequence of scopes, and supplied states r(i) in D(X(i)) only for i<n, define e(j) in D(U(j)) for 1<=j<=n. Set e(1)=r(0) and e(j+1)=W(U(j),X(j))(e(j),r(j)) for 1<=j<n. The base and positive successor scope equalities above implement the required dependent transports by definitional equality. No state at or beyond n is chosen, and there is no value e(0). A finite scope family extends to the natural-number representation by repeating X(0) when n>=1; all hypotheses and conclusions ignore the tail.

**Theorem 1.5 (Every marginal and next whole overlap).**

$$\forall V: Type, \forall R: \operatorname{RestrictionSystem}\left(V\right), \forall H: \operatorname{Set}\left(\operatorname{Set}\left(V\right)\right), \forall n: \mathbb{N}, \forall X: \mathbb{N} \Rightarrow \operatorname{Set}\left(V\right), \forall r: \forall i < n, \operatorname{Data}\left(R, \operatorname{X}\left(i\right)\right), {\neg \operatorname{WeakGammaCycle}\left(H\right)} \Rightarrow {\forall i: \mathbb{N}, {i < n} \Rightarrow \operatorname{X}\left(i\right) \in H} \Rightarrow {\forall i: \mathbb{N}, {i < n} \Rightarrow \forall k: \mathbb{N}, {{k < n} \land {i < k}} \Rightarrow \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{X}\left(i\right), \operatorname{X}\left(k\right)\right), \operatorname{X}\left(i\right), \operatorname{r}\left(i\right)\right) = \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{X}\left(i\right), \operatorname{X}\left(k\right)\right), \operatorname{X}\left(k\right), \operatorname{r}\left(k\right)\right)} \Rightarrow {\forall t: \mathbb{N}, {{1 \leq t} \land {t+1 < n}} \Rightarrow \operatorname{Intersection}\left(\operatorname{X}\left(t\right), \operatorname{U}\left(t\right)\right) \neq \emptyset} \Rightarrow {\forall j: \mathbb{N}, {{1 \leq j} \land {j \leq n}} \Rightarrow \forall i: \mathbb{N}, {i < j} \Rightarrow \operatorname{rho}\left(\operatorname{X}\left(i\right), \operatorname{U}\left(j\right), \operatorname{e}\left(j\right)\right) = \operatorname{r}\left(i\right)} \land {\forall j: \mathbb{N}, {{1 \leq j} \land {j < n}} \Rightarrow \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{U}\left(j\right), \operatorname{X}\left(j\right)\right), \operatorname{U}\left(j\right), \operatorname{e}\left(j\right)\right) = \operatorname{rho}\left(\operatorname{Intersection}\left(\operatorname{U}\left(j\right), \operatorname{X}\left(j\right)\right), \operatorname{X}\left(j\right), \operatorname{r}\left(j\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/SequentialRestriction.sequential_preservation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the displayed formula R is the complete restriction system just defined; Data(R,X(i)) denotes its scope fiber, rho(A,B,x) denotes restriction of x from B to A, Intersection denotes set intersection, and U,e are the prefix and evaluation definitions above. For every n>=1, assume X(i) belongs to H for i<n, H has no WeakGammaCycle, and every i<k<n has equal restrictions on the entire X(i) intersection X(k). Require a nonempty attachment X(t) intersection U(t) only for 1<=t and t+1<n. Then every 1<=j<=n preserves each occurrence i<j, and every 1<=j<n agrees with its next state on the entire U(j) intersection X(j). The Lean theorem also admits n=0, where both ranges are empty.

The proof directly applies the frozen no_weakGammaCycle_iff_finiteConnectedCover equivalence. The finite set S(j) of distinct scope values X(i), i<j, has union U(j). Its own intersection graph is connected: the singleton base needs no point of X(0); at each earlier attachment a point lies in a new scope and some old scope. Old paths map into the enlarged graph; equality of the two scope values gives a length-zero path, and distinct values give an actual intersection edge. Only t<j is used, so when j<n the hypothesis t+1<n supplies exactly the needed attachments.

For a positive j<n the cover theorem chooses k<j with Y=U(j) intersection X(j) contained in X(k). Put Z=X(k) intersection X(j); then Y subset Z. The restriction calculation is rho(Y,U(j))(e(j))=rho(Y,X(k))(r(k))=rho(Y,Z)(rho(Z,X(k))(r(k)))=rho(Y,Z)(rho(Z,X(j))(r(j)))=rho(Y,X(j))(r(j)). Its first equality uses the already proved k marginal and coherence; its middle equality uses the given pairwise compatibility. This proves the next whole overlap before any claim about the next merge. The two conditional W marginals then preserve U(j) and X(j); coherence preserves every earlier X(i). Induction begins with restriction identity at e(1)=r(0).

The final attachment is unnecessary: no cover application needs connectivity of S(n). In particular the last scope may be empty or disjoint. Equality on an empty overlap is still an actual equality in D(empty), which can have multiple elements. The ambient type, H, each scope and every data fiber may be empty or infinite; only the evaluated sequence is finite. Only supplied states and actual W outputs are used.

The motivating literature is Albert Atserias and Phokion G. Kolaitis, Gamma Acyclicity, Annotated Relations, and Consistency Witness Functions, ICDT 2026, Section 6 and its Claim 1 mechanism, DOI 10.4230/LIPIcs.ICDT.2026.16, CC BY 4.0. The present arbitrary restriction-system statement is not quoted as that paper's verbatim finite annotated-relation theorem. Establishing the total local W law for arbitrary-scope finitely supported weighted relations is a separate unproved model bridge. No equality across different W, arbitrary binary tree, infinite evaluation or physical-realization conclusion follows here.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.RestrictionSystem`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.evaluate`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.prefixUnion`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.scope_in_prefix`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/SequentialRestriction.sequential_preservation`
- Dependency: [D5/S3/Combinatorics/SetFamily/WeakGammaCycleCover](WeakGammaCycleCover.md)
