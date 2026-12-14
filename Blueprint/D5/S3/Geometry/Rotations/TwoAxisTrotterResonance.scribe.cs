using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class TwoAxisTrotterResonanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/TwoAxisTrotterResonance.";

    private static DocumentBlock Result(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The second-order Euclidean splitting error at a full turn.",
        H("Two-axis splitting at a full turn"),
        Blocks(
            Result("scalar-defect", "scalar_fourth_order", "Fourth-order scalar defect",
                "For two nonzero axis vectors, subtract the cosine of the summed-axis half-angle "
                + "from the real part of the step lift. As the positive step size h tends to zero, "
                + "the defect is C h⁴ plus a remainder of order o(h⁴), where C is the squared "
                + "cross-product length divided by 96. This coefficient is zero for parallel axes. "
                + "The cosine expansions give C using the Euclidean dot and cross products."),
            Result("second-limit", "tendsto_resonant_trotter_error", "Sharp full-turn limit",
                "Suppose the cross product is nonzero and the summed-axis length r is a positive "
                + "integral multiple of two pi. Multiply the Euclidean operator norm of the error "
                + "by the square of the step count. The limit is the squared cross-product length "
                + "divided by 24r. Factoring the difference of two cosines yields the shift of the "
                + "powered half-angle. The absolute sine of that shift, multiplied by two, is "
                + "the operator error."))));
}
