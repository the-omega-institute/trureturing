using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.Reconstruction;

internal sealed class TernaryCubicTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/jia2026vacuumcorrelations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order-three correlation information at a fixed ternary transfer spectrum.",
        H("Cubic moments with uniform three-outcome marginals"),
        Blocks(
            Theorem("moment-bounds-from-spectrum", "moments_of_spectrum",
                "Moments at fixed singular values",
                "For two uniform ternary marginals, the two nonconstant transfer singular values "
                + "u and v fix the quadratic moment at 1 + u² + v². The cubic moment lies within "
                + "u(u² + 3v²)/2 of 1 + 3(u² + v²). The bound follows by decomposing the centered "
                + "table into zero-mean modes of the sum and difference coordinates modulo three."),
            Theorem("physical-transfer-spectrum", "uniformJoint_has_physicalSpectrum",
                "Spectrum of a uniform ternary joint law",
                "A nonnegative joint law with both ternary marginals uniform has a transfer "
                + "Gram characteristic polynomial with roots 1, u² and v², where 0 ≤ v ≤ u ≤ 1."),
            Theorem("cubic-moment-range", "uniformJoint_cubicMoment_iff_full",
                "Exact range for joint laws",
                "The upper endpoint is 1 + 3(u² + v²) + u(u² + 3v²)/2. The lower endpoint "
                + "allocates the joint-positivity budget to the two modes, starting with the "
                + "mode of larger radius. Each value in the interval is attained by uniformly "
                + "scaling those mode increments. The moments agree with the raw sandwiched Rényi "
                + "moments of the corresponding diagonal bipartite states."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
