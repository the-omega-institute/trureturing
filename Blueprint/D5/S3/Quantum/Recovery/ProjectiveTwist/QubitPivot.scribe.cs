using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class QubitPivotDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One oriented triangle transports physical qubit phase data",
        H("One oriented triangle transports physical qubit phase data"), Blocks(
            Describe.Lean(DescribeId.Create("rt-qubit-pivot-full-triangle-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.full_triangle_readout"),
                H("One maximal pivot and all pair probabilities give every ordered triangle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The input consists of two actual families of normalized complex two-component spinors. Equal squared overlaps give equal real Bloch Gram matrices. A mixed three-by-three minor factors as sixteen times the product of the two imaginary Bargmann cycles. Therefore matching one oriented triangle with maximal principal minor supplies all the other imaginary parts; when the maximal minor vanishes the two families have real triangles. In both cases the frozen Pauli-projector Bargmann formula fixes the real parts from the pair table. This includes orthogonal pairs. At fixed pair data and a nonzero maximal pivot, determinant multiplication and the inequality between the squared principal determinants bound the absolute transport multiplier by one."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Original physical pivot and its scope"), Blocks(
                Paragraph(Text(
                    "Wenlin Zhang (AlyciaBHZ) gives the RT maximal-pivot transport and normalized metric wedge adapter in #42051, building on Quantum Geometry Appendix E and §39.9.4, "
                    + "the prior Pauli formulas in #31337, and the qubit and finite-frame phase invariants cited in the original PR. "
                    + "The receiver #45646 proves the normalized physical triangle consumer using `D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann.triple_bargmann_bloch`. "
                    + "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7542726168) "
                    + "· [Original Lean statements and proofs](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean) "
                    + "· [Original freeze record](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/Golden/Frozen/state/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean.json) "
                    + "· [Original blueprint](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.scribe.cs) "
                    + "· [Receiver Lean](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean) "
                    + "· [Pauli-projector Bargmann formula](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/D5/S3/Quantum/Information/GroupInvariantPsi/C129QubitBargmann.lean#L52-L60) "
                    + "· [Prior Pauli formulas](https://github.com/the-omega-institute/trureturing/blob/c0409c9ddbca5eb6c083cf5f1c1eaaa317bac6f9/D5/S3/Quantum/Information/GroupInvariantPsi/ShortestGateHolonomy.lean#L274-L310) "
                    + "· [Li–Wagner–Zhang](https://arxiv.org/abs/2507.14878) · [Chien–Waldron](https://arxiv.org/abs/1312.5393)")),
                new DocumentBlock.Section(H("Real cycles at arbitrary mass"), Blocks(
                    Paragraph(Text(
                        "For arbitrary spinors u,v,w in ℂ² write `m(u) = |u₁|² + |u₂|²`, `g(u,v) = conj(u₁)v₁ + conj(u₂)v₂`, "
                        + "`b(u) = (2 Re(conj(u₁)u₂), 2 Im(conj(u₁)u₂), |u₁|²−|u₂|²)` and `C(u,v,w) = g(u,v)g(v,w)g(w,u)`. "
                        + "The original `bloch_pair`, `bloch_cycle_im` and `bloch_cycle_re` give `b(u)·b(v) = 2|g(u,v)|²−m(u)m(v)`, "
                        + "`det[b(u); b(v); b(w)] = 4 Im C(u,v,w)` (vectors as rows), and "
                        + "`4 Re C(u,v,w) = m(u)m(v)m(w) + m(u)b(v)·b(w) + m(v)b(w)·b(u) + m(w)b(u)·b(v)`. "
                        + "Here |z|² is `Complex.normSq z`. The last identity follows by expansion in real and imaginary spinor coordinates. "
                        + "It holds at arbitrary masses, with no division, including zero spinors. If any spinor vanishes, its mass and Bloch vector vanish and the cycle and all four terms on the right vanish. "
                        + "For unit masses it reduces to the real part of the Pauli-projector formula used by the receiver. "
                        + "[Original arbitrary-mass identities](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean#L22-L66)")))),
                new DocumentBlock.Section(H("Exact transport and the zero pivot"), Blocks(
                    Paragraph(Text(
                        "For arbitrary ordered spinor panels A,J (three spinors each, with repetitions and zero spinors allowed), let R_A,R_J be their real Bloch row matrices. "
                        + "Write `M(A,J) = R_A R_Jᵀ`, `Δ_A = det M(A,A)`, `Δ_J = det M(J,J)`, `K = det M(A,J)` and `τ_A,τ_J` for the imaginary cyclic products of their ordered spinors. "
                        + "The determinant product gives `K = det R_A det R_J = 16 τ_A τ_J`, `Δ_A = 16 τ_A²`, `Δ_J = 16 τ_J²`, and the root-free transport `Δ_A τ_J = K τ_A`. "
                        + "In particular `K² = Δ_A Δ_J`. The single inequality `Δ_J ≤ Δ_A` implies `|K| ≤ Δ_A`, since both principal determinants are nonnegative. "
                        + "The determinant bound also holds for arbitrary real three-by-three row panels by the same factorization. "
                        + "For Δ_A > 0 the multiplier K/Δ_A has magnitude at most one at fixed pair data. This estimate concerns the oriented readout with the pair table held exact. Perturbation of the pair table is outside its scope. "
                        + "If Δ_A = 0 and Δ_J ≤ Δ_A, then Δ_J = K = τ_A = τ_J = 0 and the root-free identity still holds. No orientation measurement or division is needed when a pivot is maximal over all panels and has zero determinant. "
                        + "For normalized families the common pair table determines M via the Bloch pair identity, and the unit-mass real-cycle identity fixes the real parts even for orthogonal pairs. "
                        + "[Original transport, bound and planar branch](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean#L68-L139)")))),
                new DocumentBlock.Section(H("Four-ray sign-flip countercontrol"), Blocks(
                    Paragraph(Text(
                        "Take the literal spinors `s₁=(1,0)`, `s₂=(1,1)`, `s₃=(1,i)`, `s₄=(0,1)` and their unit representatives `u_j=s_j/√m(s_j)`, with masses (1,2,2,1). "
                        + "The raw Hermitian Gram G has these diagonal entries and upper entries `G₁₂=1`, `G₁₃=1`, `G₁₄=0`, `G₂₃=1+i`, `G₂₄=1`, `G₃₄=−i`. "
                        + "Form G′ by changing G₃₄ to i and G₄₃ to −i. Normalize both tables by dividing entry jk by √(m(s_j)m(s_k)). "
                        + "All pair magnitudes agree before and after the flip. In both normalized tables the squared entry magnitudes for distinct labels are 1/2 except for the orthogonal pair 14, whose entry has magnitude zero. "
                        + "The normalized physical Bloch vectors in label order are (0,0,1), (1,0,0), (0,1,0), (0,0,−1). Their principal Bloch determinants for 123, 124, 134, 234 are respectively 1, 0, 0, 1. "
                        + "Repeated labels give zero, and permuting a panel leaves its principal determinant unchanged. Thus 123 is an actual maximal pivot, tied with 234, and the unchanged complex pivot cycle is (1+i)/4. "
                        + "The raw cycle at 234 changes from 1−i to −1+i, hence the normalized cycle changes from (1−i)/4 to (−1+i)/4.")),
                    Paragraph(Text(
                        "The raw principal 234 block has rows `(2, 1+i, 1)`, `(1−i, 2, −i)`, `(1, i, 1)`. After the flip the third entry of the second row is i and the second entry of the third row is −i. "
                        + "The determinant changes from 0 to −4, exactly the two determinants in the original `nonphysical_sign_flip_guard`. Normalization acts on this block by congruence with diagonal (1/√2,1/√2,1), so its determinant is divided by 4 and changes from 0 to −1. "
                        + "The other three principal three-by-three determinants remain zero in both conventions. The negative principal determinant rules out positive semidefiniteness and therefore any two-spinor Gram realization, despite the matched magnitudes and maximal oriented pivot. "
                        + "[Original checked determinants](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean#L140-L153)")))),
                new DocumentBlock.Section(H("Gauge, physical realization and metric input"), Blocks(
                    Paragraph(Text(
                        "The written projective unitary lift in #42051 assumes two actual unit qubit families with the common pair table and the maximal-pivot orientation condition above (or the maximal zero branch). "
                        + "Equal real Bloch Grams define an isometry of the real spans. In dimension three the matched nonzero signed volume gives determinant +1. In dimension at most two the isometry can be extended to a proper rotation by choosing the action on the orthogonal complement. "
                        + "The written lift uses the SU(2) action covering these SO(3) rotations on the Bloch sphere, giving one common unitary U and unit phases λ_j with `v_j = λ_j U u_j`, hence the Gram diagonal gauge `g(v_j,v_k) = conj(λ_j)λ_k g(u_j,u_k)`. "
                        + "The rotation-to-unitary and projective gauge conclusion remains open as a Lean endpoint of QubitPivot. "
                        + "Wenlin Zhang's separate anchored phase fit in #41904 gives the public four-ray equivalence between three root-free anchor triangle tests and one common unit diagonal gauge (`RTAnchorGauge.three_rootfree_metric_triangles`), using the private helpers `anchor_triangle_iff_gauge` and `unnormalized_anchor_iff_gauge`. "
                        + "All three require every source entry to be nonzero. The normalized helper assumes Hermitian tables with unit diagonals and matching pair magnitudes. The raw helper and four-ray theorem assume Hermitian tables, a unit target diagonal, positive roots s_i of the actual source diagonals `M_ii = s_i²`, and scaled pair magnitudes `|C_ij|² s_i² s_j² = |M_ij|²` for all pairs. "
                        + "The integrator in receiver #45646 exposes `RTAnchorGauge.anchor_triangle_iff_gauge` and `RTAnchorGauge.unnormalized_anchor_iff_gauge` with the weaker requirement that only the source anchor row be nonzero, allowing zeros on non-anchor pairs. "
                        + "They retain the respective Hermitian, diagonal and pair-magnitude hypotheses, including the actual positive diagonal roots and scaled pair magnitudes in the raw theorem. "
                        + "[Original physical pivot scope](https://github.com/the-omega-institute/trureturing/blob/158ca74f171db7c585d44b574c6a4ba1512d1db0/D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot.lean#L196-L209) "
                        + "· [Original normalized helper](https://github.com/the-omega-institute/trureturing/blob/efef3878eee1e01a6584219caf4f4bb842255153/D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.lean#L17-L25) "
                        + "· [Original raw helper](https://github.com/the-omega-institute/trureturing/blob/efef3878eee1e01a6584219caf4f4bb842255153/D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.lean#L60-L70) "
                        + "· [Original four-ray test](https://github.com/the-omega-institute/trureturing/blob/efef3878eee1e01a6584219caf4f4bb842255153/D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.lean#L106-L126) "
                        + "· [Receiver normalized gauge](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.lean#L17-L25) "
                        + "· [Receiver raw gauge](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.lean#L61-L71)")),
                    Paragraph(Text(
                        "Raw tables require an independent physical guard, namely positive semidefiniteness and rank at most two (rank two for a spanning qubit family). The original PR describes the independent Schur guard as a written argument. "
                        + "The receiver's separate [PhysicalSchurGuard](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.scribe.cs#L10-L29) supplies conditional cleared residual and rank-one realization tests, followed by normalization with positive diagonals. "
                        + "For the sign-flip fixture the orthogonal raw anchors 1 and 4 have first diagonal and principal two-by-two minor both equal to one. The cleared residual at entry 23 would require 1+i = 1−i after the flip, so the guard fails. "
                        + "[Receiver raw realization statements](https://github.com/the-omega-institute/trureturing/blob/b1443078850cd19130983d512897bae6600ced75/D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard.lean)")),
                    Paragraph(Text(
                        "The original metric adapter consumes the same-frame wedge identity from #42007. Its hypotheses and derivation are given in the [delivered wedge explanation](https://github.com/the-omega-institute/trureturing/blob/65ee0f5851e1e0cf83ebdc9dfaf94de62a3a58d0/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.scribe.cs#L52-L62), including the required nonzero intensity product and the actual normalized overlap premise. "
                        + "Construction and transport of the raw source frame and metric, existence of compatible realized raw source and target Gram data, passage of the independent guard for the proposed data, stationarity and general RT recovery remain open at this scope. "
                        + "[Wedge supplement #45915](https://github.com/the-omega-institute/trureturing/blob/65ee0f5851e1e0cf83ebdc9dfaf94de62a3a58d0/Blueprint/D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.scribe.cs#L21-L62)")))))))));
}
