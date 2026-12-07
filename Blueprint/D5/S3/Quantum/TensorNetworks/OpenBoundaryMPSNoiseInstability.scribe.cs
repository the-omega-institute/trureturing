using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks;

internal sealed class OpenBoundaryMPSNoiseInstabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/OpenBoundaryMPSNoiseInstability";
    private static readonly LibraryNoteRef Cramer =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/cramer2010efficienttomography");
    private static readonly LibraryNoteRef Walck =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/walck2009parts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact recovery from an interior triple coexists with maximal instability under proper-marginal noise.",
        H("Noise instability of normalized homogeneous open-boundary MPS"),
        Blocks(
            Describe.Lean(DescribeId.Create("normalized-recovery"),
                DeclarationHandle.Create(Module + ".normalized_interior_recovery"),
                H("Open dense phase-invariant normalized recovery locus"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For n = 3 + m with m at least two, use the actual homogeneous "
                        + "qubit chain with bond dimension two. Physical unit mass means that the sum "
                        + "of squared amplitude moduli is one. The normalized locus consists of unit "
                        + "amplitudes with a positive multiple in the principal locus of the frozen "
                        + "intrinsic interior recovery theorem.")),
                    Paragraph(Text("Scaling either boundary scales the amplitudes linearly. The raw "
                        + "interior matrix scales by the square of a real boundary scale. The radial "
                        + "saturation is a union of open preimages. Normalization is continuous off "
                        + "zero and fixes the unit section, so the saturated locus is dense in the "
                        + "unit section. The polynomial can have any degree pattern. At each interior "
                        + "triple, equality of raw marginals with any actual MPS competitor is equivalent "
                        + "to equality of amplitudes up to unit phase. Equality of raw marginals already "
                        + "forces the competitor to have unit mass because the trace equals the squared "
                        + "amplitude norm. For recovery, apply the intrinsic theorem after scaling both "
                        + "states by the same positive factor, then cancel that factor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dark-ghz"),
                DeclarationHandle.Create(Module + ".ghz_dark"),
                H("Both GHZ signs give the diagonal mixture on every proper subsystem"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Cramer, Walck),
                Blocks(
                    Paragraph(Text("The same repeated core E00, E11 and the same left boundary "
                        + "(1, 1) realize both signs with right boundaries (1, ±1) divided by the "
                        + "square root of two. The word product vanishes on every nonconstant word. "
                        + "In each proper marginal, a discarded site makes the two cross terms "
                        + "vanish. The surviving diagonal terms are the reductions of the "
                        + "equal-weight incoherent mixture of the two constant words.")),
                    Paragraph(Text("Walck and Lyons classify the exact ambiguity of pure inputs "
                        + "among arbitrary states from all one-site deletions. Cramer et al. give a "
                        + "fidelity certificate conditional on a spectral gap and describe the "
                        + "degenerate GHZ ground space. The instability here concerns generic "
                        + "exactly recoverable states approaching that boundary."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orthogonal-near-dark"),
                DeclarationHandle.Create(Module + ".orthogonal_near_dark"),
                H("Exactly orthogonal inputs at arbitrarily small proper-marginal noise"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Cramer, Walck),
                Blocks(
                    Paragraph(Text("Fix the length and the nonempty actual principal locus. For "
                        + "every positive tolerance the normalized saturation contains two orthogonal "
                        + "inputs whose complete proper-marginal tuples lie within that tolerance "
                        + "of one another and of the same fixed physical datum. The global trace "
                        + "distance of the pure densities is one. The triangle inequality forces "
                        + "the larger full-state error to be at least one half for every density output "
                        + "at the common datum. The density midpoint attains trace distance one half "
                        + "to each of the two selected targets by homogeneity of the trace norm.")),
                    Paragraph(Text("With the core and left boundary held fixed, write F for the "
                        + "right-boundary amplitude matrix and K for its Gram matrix. Send the right "
                        + "boundary r to J times the conjugate of Kr, with J the alternating "
                        + "two-by-two matrix having first row (0, 1). The two amplitude vectors "
                        + "are orthogonal. At the plus GHZ parameters K is the identity and the "
                        + "transformation gives the minus parameters. The pullback of the actual "
                        + "locus criterion is a nonzero real polynomial. The invertible Gram locus "
                        + "is nonempty and open, and the transformation is surjective on each "
                        + "right-boundary fiber there. Thus the transformed criterion is also a "
                        + "nonzero polynomial. Nonvanishing of their product gives simultaneous "
                        + "density, and normalizing preserves orthogonality.")),
                    Paragraph(Text("The data metric is the maximum absolute coordinate difference "
                        + "over the real and imaginary entries of all proper partial traces. At each "
                        + "fixed chain length it is equivalent to the maximum trace distance of "
                        + "the reductions by finite-dimensional norm equivalence on the product "
                        + "of Hermitian matrix spaces. Thus the arbitrary-tolerance result holds "
                        + "in either metric with the same global trace-distance separation."))),
                DescribeRole.Theorem))));
}
