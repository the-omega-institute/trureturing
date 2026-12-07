using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography;

internal sealed class InformationalCompletenessEquivalenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered quantum readout completeness has four equivalent real-linear forms.",
        H("Informational Completeness Equivalence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quantum-informational-completeness-has-four-equivalent-forms"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence."
                        + "informational_completeness_four_way"),
                H("Quantum informational completeness has four equivalent forms"),
                StatementSource.FromAuthor(CompletenessFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each E_i is a real traceless Hermitian effect direction. Its span is "
                            + "the centered visible space. The full visible space is constructed "
                            + "as the scalar identity line plus the embedded centered span, and "
                            + "the invisible residual is its Hilbert-Schmidt orthogonal complement.")),
                    Paragraph(Text(
                        "The observer signature records the real trace expectation of every "
                            + "centered effect on each positive trace-one density state. Explicit "
                            + "perturbations about the maximally mixed state identify its "
                            + "injectivity with full centered span; finite-dimensional orthogonal "
                            + "decomposition identifies zero residual with full visibility."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Finite records for global de Finetti constraints"), Blocks(
                Paragraph(Text("For separately symmetric extensions of two state spaces, informationally complete prefix measurements extract a common physical product pair for finitely many global polynomial inequalities. The finite error at fixed retained degrees is of order 1/n_A+1/n_B, where n_A and n_B are the extension sizes. The conditional tensor expansion cancels its linear term, and hypergeometric variance controls the remainder. This gives completeness for the bilateral hierarchy posed by Plávala. The Library proof also gives a one-sided finite rate and an exact binary finite-level gap. For a single binary polynomial with maximum zero attained only at an interior bias and with even contact order m there, the largest positive shift that leaves level n feasible is of order n to the power minus m.")))),
            new DocumentBlock.Section(H("Gate and idle identification at fixed circuit depth"), Blocks(
                Paragraph(Text("When spectator operations are fixed, even correlated preparation and readout give one linear tester on the target channel. Signed rotation averages isolate its matrix units. If the tester sees a nonzero translation and the gate linear block is invertible, the signed probabilities recover the gate and idle linear blocks and fix both translations up to a common scalar. With mandatory endpoint gates the worst-case depth is five, or four when the effective gate moment has nonzero translation.")),
                Paragraph(Text("When the gate linear block is singular, six layers recover the idle on the reachable affine space if the tester sees signed gate outputs and at least one translation is nonzero. A rank-one gate can have a full reachable space and still require six layers. With a proper reachable space, idle changes outside it stay hidden at every depth. Under a fixed thermal model such changes can alter the entropy increase of a coherent idle input at the same Hamiltonian and bath temperature.")))),
            new DocumentBlock.Section(H("Variable depth with a randomized spectator suffix"), Blocks(
                Paragraph(Text("A fixed randomized spectator suffix gives a common local state and effect even when the probe length varies. With invertible gate and idle blocks and nonzero local preparation and readout vectors, three probe moments are sufficient and necessary in the worst case. Two moments leave a six-dimensional affine family when the effective gate and boundaries are fixed. A middle-idle probe gives a positive Fisher bound along every nonzero exchange in that family.")))),
            new DocumentBlock.Section(H("Gaussian crosstalk and shadow visibility"), Blocks(
                Paragraph(Text(
                    "In multiphoton shadow tomography the ideal frame eigenvalue on each "
                        + "adjoint-tower sector is multiplied by the expected normalized character of "
                        + "a Gaussian unitary crosstalk kick. The first nontrivial sector has a "
                        + "strictly positive multiplier for two or more modes at every real noise "
                        + "strength. Thus a visible adjoint sector remains identifiable, with the "
                        + "inverse on that sector amplified by the reciprocal of its multiplier.")),
                Paragraph(Text(
                    "A Laguerre comparison gives the adjoint multiplier the lower bound "
                        + "1/(20(M²−1)). For three modes every sector has a strictly positive "
                        + "multiplier at every real noise strength. An exact finite check through rank "
                        + "25 meets uniform analytic bounds for all larger ranks. The Library proof "
                        + "gives the rational certificates and the bounds in the three noise regimes.")),
                Paragraph(Text(
                    "The rank-two sector has a strictly positive multiplier for every mode count "
                        + "and every real noise strength. With M≥6 the multiplier is at least "
                        + "1/[25000 M²(M−1)(M+3)]. A projection determinantal identity gives "
                        + "positivity when the trace variance exceeds three. Exact rational "
                        + "Hermite and Bessel estimates cover the remaining strengths. "
                        + "An ideally visible rank-two sector therefore remains identifiable "
                        + "throughout this model.")),
                Paragraph(Text(
                    "At fixed nonzero noise, the high-rank multiplier decays as a positive "
                        + "constant times rank to the power 1−M. The constant is proportional to the "
                        + "periodized GUE eigenvalue-difference density at zero. For each mode count, "
                        + "sufficiently high ranks are positive uniformly over noise strengths bounded "
                        + "away from zero.")),
                Paragraph(Text(
                    "In three modes, when the squared noise strength is c/(k+1) with c positive, "
                        + "the multiplier decays exponentially as the rank k increases. The "
                        + "logarithmic growth rate of the inverse amplification per rank is the "
                        + "smaller of c and π²/c. The Library proof gives the two leading "
                        + "contributions across this transition.")),
                Paragraph(Text(
                    "For every fixed mode count M of at least three, the multiplier is positive "
                        + "at all real noise strengths once the rank is sufficiently large. With "
                        + "squared noise c/(k+(M−1)/2), the inverse amplification has logarithmic rate "
                        + "min(c,π²/c) per rank, including at c=π. The Library proof gives both exact "
                        + "prefactors for every fixed M.")),
                Paragraph(Text(
                    "For four modes every rank has a positive multiplier when squared noise "
                        + "satisfies 0 ≤ σ² ≤ 1/512 or σ² ≥ 3. The weak-noise proof uses "
                        + "quantitative winding localization and exact cutoff cancellation. "
                        + "The strong-noise proof retains the sign of a complete Fourier shell "
                        + "and controls the rest by an explicit Gaussian tail. The Library "
                        + "includes the bounds and exact rational certificates.")),
                Paragraph(Text(
                    "At fixed M and large rank, put K=k+(M−1)/2. The minimum multiplier over "
                        + "all strengths is asymptotic to 2√(AB) K^(1/4) exp(−πK), with A and B the "
                        + "two prefactors at c=π. The unique minimizing absolute strength satisfies "
                        + "Kσ²=π−log(K)/(4K)+log(A/B)/(2K)+o(1/K). Near the minimum the normalized "
                        + "multiplier has a hyperbolic cosine profile on strength intervals of width "
                        + "K^(−3/2). The reciprocal gives the worst inverse amplification on an "
                        + "ideally visible sector.")))),
            new DocumentBlock.Section(H("Input-axis calibration for entropy-only readouts"), Blocks(
                Paragraph(Text("Take a two-qubit state with both marginals I/2 and real Pauli correlation matrix T. The entropy of the four outcomes at axes u and v determines |uᵀTv|. Suppose the output axes have the real complement property, meaning that for every partition of the axes one part spans the three-dimensional real space. Any five axes with every triple independent satisfy this condition.")),
                Paragraph(Text("The grid determines negativity for all physical T exactly when the input axes span and cannot be covered by a nonorthogonal line and its complementary plane. With a spanning input, two candidates with the same records and with at least one invertible correlation matrix differ on the input by a linear involution fixing the axis rays. Orthogonal eigenspaces make the singular values agree. If both correlation matrices are singular, both states are separable.")),
                Paragraph(Text("For a nonorthogonal covering, the reflection has singular values s, 1, and 1/s with s > 1. A pair of correlation matrices related by this reflection can have the same Frobenius norm and different nuclear norms. Common scaling across the separability threshold gives opposite entanglement with equal global purity and identical entropy data for every output axis. A three-axis input therefore requires mutual orthogonality even with the full output sphere available.")),
                Paragraph(Text("Among fixed rectangular grids without an additional purity value, 15 pairs are necessary and sufficient. Use three orthonormal input axes and five full-spark output axes. The same observation criteria identify entanglement-breaking unital qubit channels via their normalized Choi states. The analytic proof and Lean target are in request #1463.")),
                Paragraph(Text("Every rectangular entropy grid with at most four axes per side admits a separable and an entangled state with equal readouts. For full-spark four-axis sets, two disjoint cycle patterns in a balanced matrix frame give the same magnitudes. Averaging over the two cycle orientations separates their nuclear norms for arbitrary calibrated axes. The regular tetrahedral grid even admits such a pair of equal purity 7/20.")),
                Paragraph(Text("For arbitrary fixed axis lists without separately supplied purity, at least 13 product settings are necessary. Four independent product forms can be selected so their common kernel realizes an open set of orthogonal polar factors. With at most 12 settings the remaining forms have a common kernel direction with nonzero nuclear-norm derivative at such a kernel matrix. The resulting pair has identical per-setting entropies and crosses the physical separability threshold after common scaling. The unrestricted minimum lies between 13 and 15.")),
                Paragraph(Text(
                    "Using only the entropy readings, 13 settings fail when the local axis rays are pairwise"
                        + " distinct on each site. A successful 14-setting list under that same distinctness condition"
                        + " must contain a linearly dependent subset of nine sensing matrices, while every ten sensing"
                        + " matrices span the full real 3-by-3 matrix space. Any successful list of at most 14 settings"
                        + " must also have at least seven entries outside every plane on either site, counting settings"
                        + " with multiplicity."
                        + " The analytic proofs in request #1463 use complementary sign kernels and rigidity of rank-one"
                        + " directions detected by few settings.")),
                Paragraph(Text(
                    "When a block of product settings matches the local axis rays by one invertible projective"
                        + " map and has sensing rank at most five, the orthogonal polar factors of invertible matrices"
                        + " in its kernel span the full real 3-by-3 matrix space. The two limits around a rank-two"
                        + " kernel matrix give opposite orthogonal completions of its partial polar factor. A successful"
                        + " entropy-only list must therefore have a spanning complement to every such block. In"
                        + " particular, six matched settings of rank at most five rule out a 14-setting list.")),
                Paragraph(Text(
                    "Suppose every triple of local axis rays is linearly independent at each site. A successful"
                        + " fourteen-setting entropy-only list must contain at least 24 linearly dependent nine-subsets"
                        + " of its sensing matrices. Every such list has an independent eight-subset with an invertible"
                        + " matrix in its kernel, and its six-setting complement is projectively matched. If one of the"
                        + " eight also obeys that correspondence, the determinant cubic forces a complete quadrilateral"
                        + " in the restricted measurement lines and gives at least 42 dependent nine-subsets.")),
                Paragraph(Text("For generic axis pairs, 17 settings are necessary and sufficient to decide separability. A partition into two sets of eight permits a sign ambiguity through an invertible kernel matrix. Its polar factor gives a nonzero nuclear-norm derivative in the complementary kernel, so the collision crosses the physical separability threshold after common scaling. With separately supplied global purity the generic threshold is 16. A direction perpendicular to the kernel matrix gives an equal-purity collision for generic lists of 15 settings. The generic statements hold on open dense sets of axis lists.")))))));

    private static Formula CompletenessFormula()
    {
        Formula d = F.Id("d"), indexType = F.Id("A"), effects = F.Id("E");
        Formula index = F.Id("i"), rho = Rho;
        Formula hermitian = Seq(
            Operatorname, Grp(F.Id("Herm")), Underscore, Grp(d));
        Formula traceZero = Seq(hermitian, Caret, Grp(D(0)));
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula centeredVisible = new Formula.Subscript(F.Id("V"), D(0));
        Formula visible = F.Id("V"), residual = F.Id("N");
        Formula effect = new Formula.Subscript(effects, index);
        Formula stateType = Call("DensityState", Call("Fin", d));
        Formula signature = Seq(
            Open, rho, Colon, Sp, stateType, Sp, Mapsto, Sp,
            Open, index, Colon, Sp, indexType, Sp, Mapsto, Sp,
            Re, Sp, Call("Tr", Seq(Call("matrix", rho), Sp, effect)), Close,
            Close);

        Formula definitions = Seq(
            centeredVisible, Sp, Eq, Sp,
            Call("span", Seq(reals, Comma, Sp,
                Open, effect, Colon, Sp, index, InMacro, Sp, indexType, Close)),
            Comma, Sp,
            visible, Sp, Eq, Sp, reals, F.Id("I"), Sp, Plus, Sp, centeredVisible,
            Comma, RowBreak,
            Grp(), residual, Sp, Eq, Sp,
            visible, Caret, Grp(Perp));

        return Disp(Seq(
            Forall, Sp, d, InMacro, Sp, naturals, Comma, Sp,
            Call("NeZero", d), Comma, Sp, indexType, Colon, Sp,
            Seq(Operatorname, Grp(F.Id("Type"))), Comma, RowBreak,
            Grp(), effects, Colon, Sp, indexType, Sp, To, Sp, traceZero, Comma, RowBreak,
            Grp(), definitions, Comma, RowBreak,
            Grp(), Call("Injective", signature), Sp, Iff, Sp,
            residual, Sp, Eq, Sp, OpenBrace, D(0), CloseBrace, Sp, Iff, Sp,
            visible, Sp, Eq, Sp, hermitian, Sp, Iff, RowBreak,
            Grp(), centeredVisible, Sp, Eq, Sp, traceZero, Dot));
    }
}
