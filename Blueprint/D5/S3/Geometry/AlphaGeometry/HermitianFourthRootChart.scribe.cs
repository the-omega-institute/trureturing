using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AlphaGeometry;

internal sealed class HermitianFourthRootChartDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart.";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Geometry/gibiliscoisola2005scalarcurvature");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The smooth fourth-root immersion of positive trace-one Hermitian matrices.",
        H("Hermitian fourth-root chart"),
        Blocks(
            Paragraph(Text(
                "Gibilisco and Isola's Definition 4.5 at p = 4 uses the Euclidean immersion A ↦ 4 A^(1/4). "
                + "The chart uses complex Hermitian matrices over the reals and the existing affine trace-one coordinates.")),
            Paragraph(Text(
                "The fourth power is the composition of the square map with itself. At a positive definite Y, both "
                + "square derivatives are injective. In the real Hermitian readout at an eigenbasis of Y, each Jordan "
                + "operator acts by the sum of two positive eigenvalues. The composite multiplier is "
                + "(y_i² + y_j²)(y_i + y_j), including 4 y_i³ when y_i = y_j. "
                + "The pointwise inverse function theorem and the functional-calculus inverse identities give "
                + "the smooth fourth root and its injective differential.")),
            Node("alphaEmbed4", "Fourth-root embedding",
                "Four times the continuous-functional-calculus power with exponent 1/4.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("root4_contDiffAt", "Smooth Hermitian fourth root",
                "The functional-calculus fourth root is infinitely differentiable at every positive definite Hermitian matrix."),
            Node("root4_derivative_injective", "Injective fourth-root differential",
                "At every positive definite Hermitian matrix the real Fréchet differential of the fourth root is injective."),
            Node("chart_level_one", "Quartic trace level",
                "For n > 0 at a positive definite chart point, the trace of the fourth power of the unscaled root equals one."),
            Node("immersion4_contDiffAt", "Smooth density immersion",
                "The scaled fourth root composed with the affine density coordinates is infinitely differentiable on their positive definite locus."),
            Node("immersion4_derivative_injective", "Injective density-immersion differential",
                "For n > 0 the scaled immersion has injective differential at every positive definite chart point.")),
        []));

    private static DocumentBlock Node(
        string name, string title, string prose, DescribeRole role = DescribeRole.Theorem,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("hermitian-fourth-root-chart-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
