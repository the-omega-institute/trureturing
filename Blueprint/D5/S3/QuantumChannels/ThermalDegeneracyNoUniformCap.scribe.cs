using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumChannels;

internal sealed class ThermalDegeneracyNoUniformCapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumChannels/ThermalDegeneracyNoUniformCap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Resource/vomende2022thermaloperations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive finite bath multiplicity cap, a finite Gibbs bath realizes a thermal operation of the same qutrit outside the pointwise closure of the real convex hull of the capped class.",
        H("No uniform bath multiplicity cap for a fixed qutrit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("no-uniform-bath-cap"),
                DeclarationHandle.Create(Prefix + "no_uniform_bath_cap"),
                H("A Fibonacci bath separates each finite cap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Fix the qutrit energies at 0, 1 and 2 and the inverse temperature at log 2. "
                        + "The bath has a nonempty finite energy basis with arbitrary real energies e(a). "
                        + "Prepare it independently in the Gibbs state with diagonal weights exp(−log(2) e(a)) divided by their sum. "
                        + "Conjugate the tensor product by a joint unitary commuting with the total Hamiltonian, then trace out the bath. "
                        + "The cap M bounds the number of bath basis vectors at each energy.")),
                    Paragraph(Text(
                        "Use the same input with diagonal populations (0, 2/3, 1/3) and observe the real part of the ground diagonal entry. "
                        + "For each real bath energy t, the shell capacity is the smaller of the ground multiplicity g(t) and the total excited multiplicity g(t − 1) + g(t − 2). "
                        + "Group bath energies by their fractional part and start each chain at its least energy. "
                        + "Truncating the Fibonacci response at M bounds each chain's Gibbs-weighted partition sum in terms of the weighted deficit from shell capacity. "
                        + "The first M + 1 Fibonacci terms and the geometric tail with multiplicity M give an upper bound independent of the chain length.")),
                    Paragraph(Text(
                        "For the witness, take levels 0 through M + 8 with multiplicity Fib(j + 1) at level j. "
                        + "A permutation swaps each positive-energy ground basis vector with a distinct excited vector of the same total energy. "
                        + "The unique ground basis vector at level zero stays fixed. "
                        + "The resulting ground population strictly exceeds the bound. "
                        + "The real ground entry at the fixed input is real-linear and continuous in the pointwise topology on matrix maps. "
                        + "Its sublevel set is convex and closed, so the bound holds on the pointwise closure of the real convex hull of the capped class.")),
                    Paragraph(Text(
                        "Equation (1) and the bath degeneracy question in Section V of Frederik vom Ende's arXiv:2207.11189v4 provide the setting. "
                        + "The Library note also credits the higher-dimensional obstruction from Musat and Rørdam's factorization result "
                        + "and explains how arbitrary finite bath spectra can realize the earlier qutrit examples for a single maximally mixed matrix ancilla."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Exact qubit coherence at fixed bath width"), Blocks(
                Paragraph(Text(
                    "For a qubit of gap E and a finite Gibbs bath of width at most (n−1)E, "
                        + "fix the downward transition b. The maximum coherence magnitude over "
                        + "arbitrary bath spectra and multiplicities is attained by the "
                        + "nondegenerate n-level ladder. Adjacent no-transition blocks share their "
                        + "nonunit singular values. Sorting and splitting the lists into scalar "
                        + "chains reduces the upper bound to the weighted squared difference of "
                        + "neighboring shell cosines. The exact minimum decreases strictly with "
                        + "chain length.")),
                Paragraph(Text(
                    "The optimal rotations form one continuous family from finite to infinite "
                        + "temperature. For fixed b in (0,1), the deficit from the closure "
                        + "coherence frontier decays as q to the power n−1 at fixed Gibbs ratio q<1 "
                        + "and as n⁻² at q=1. This also fixes the attainable free-energy interval "
                        + "for the hidden-coherence circuit example under the same bath width. The "
                        + "formulas and their hypotheses are recorded in "),
                    Ref("D5/L/Resource/vomende2022thermaloperations"), Text(".")),
                Paragraph(Text(
                    "Near maximal coherence at fixed transfer, the Gibbs mass of shorter "
                        + "chains is at most 2s times the coherence deficit divided by the optimal "
                        + "residual gap between the two longest chain lengths. After "
                        + "energy-preserving bath basis changes, the unitary is within a Gibbs-weighted "
                        + "distance of order the square root of the deficit from an optimal ladder "
                        + "on the retained chain and a separate unitary on the discarded "
                        + "directions. Both orders are sharp.")),
                Paragraph(Text(
                    "For channel-only discrimination between the two adjacent width optima at "
                        + "known phase, entangled probes give query costs of order q to the power "
                        + "minus n at fixed q<1 and n⁴ at q=1. If each input is unentangled and "
                        + "only classical history is retained, the costs have order q to the power "
                        + "minus 2n and n⁶. The entangled probe measures a null direction of the "
                        + "limiting Choi block.")),
                Paragraph(Text(
                    "With fresh references and classical history, the query cost with a cap "
                        + "on the smaller probe Schmidt probability "
                        + "improves once the cap is comparable to the coherence deficit from the "
                        + "boundary. Separable readout retains the product-query order. If the "
                        + "reference has dimension R and the smaller Schmidt probability of each "
                        + "normalized rank-one effect vector is at most f, unused reference "
                        + "directions raise the effective readout budget to order (R−1)f. Imposing "
                        + "the bound on the actual probe support gives effective budget f.")),
                Paragraph(Text(
                    "An exact copy of a prescribed rank-one effect of Schmidt probabilities α "
                        + "and β has minimum ambient cap given by the smaller root of "
                        + "(R−1)f−(2R−3)f²=αβ. Padding along both system Schmidt directions "
                        + "attains that cap with a separable complementary effect.")))))));
}
