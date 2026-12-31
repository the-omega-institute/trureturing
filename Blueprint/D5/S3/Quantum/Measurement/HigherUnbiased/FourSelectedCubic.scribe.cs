using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class FourSelectedCubicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.";

    private static DocumentBlock Theorem(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact noncommutative selected-sum cubic identities for the four-setting three-outcome physical-gap proof.",
        H("Four-selected-projector cubics and actual omitted-outcome reduction"),
        Blocks(
            Paragraph(Text("The exact degree-three SOS certificate for the four-setting, three-outcome Designolle–Farkas parameter supplies a universal lower bound at the largest root of the four-selected-projector cubic divided by four. The independently reviewed physical-gap proof uses actual pair-MUM projection compressions and the omitted-outcome cubic transition to force impossible three-outcome triple unbiasedness. The native algebra module checks these precise identities in an arbitrary associative rational algebra, so in particular for the actual projection operators in the tracial representation. The SOS Grams, positivity, limiting dual functionals and dimension-independent strict physical gap remain separately verified by exact arithmetic and written analysis; no hierarchy upper bound is claimed.")),
            Describe.Lean(DescribeId.Create("four-selected-cubic"), DeclarationHandle.Create(Module + "fourCubic"),
                H("Four-selected-outcome cubic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized degree-three polynomial for four selected projections with three outcomes."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-selected-cubic"), DeclarationHandle.Create(Module + "threeCubic"),
                H("Three-selected-outcome cubic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized degree-three polynomial for three selected projections with three outcomes."))), DescribeRole.Definition),
            Theorem("selected-triple-compression", "selectedTriple_compression", "Compression of the selected triple",
                "Sum the three actual one-third pair-MUM compression identities."),
            Theorem("omitted-square-sum", "omitted_square_sum", "Square sum over the omitted three-outcome setting",
                "Expand each noncommutative square; use idempotence and completeness of the omitted projections."),
            Theorem("omitted-cube-sum", "omitted_cube_sum", "Cube sum over the omitted three-outcome setting",
                "Expand each ordered cube and use both idempotence and the actual selected-triple compression."),
            Theorem("omitted-four-cubic-sum", "omitted_fourCubic_sum", "Exact transition from four to three selected projections",
                "Combine the three-outcome square, cube and linear sum identities with the exact rational polynomial constants."),
            Theorem("three-cubic-anchor", "threeCubic_anchor", "Actual anchor compression of the triple cubic",
                "Expand the cubic in the noncommutative algebra and reduce all six pair-MUM compressions."),
            Theorem("three-cubic-zero-anchor", "threeCubic_zero_anchor", "Vanishing triple cubic implies the triple anticommutator identity",
                "Substitute the cubic-zero identity into the actual anchor compression and eliminate the scalar difference.")
        )));
}
