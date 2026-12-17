using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerScalarDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Scalar";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar Fourier tests on pairs of frequencies.",
        H("Scalar Fourier tests on pairs of frequencies"),
        Blocks(
            Describe.Lean(DescribeId.Create("steptransform"),
                DeclarationHandle.Create(Module + ".stepTransform"), H("Transform of a step set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the half-order character with the negative exponent over the step set, with no normalization factor."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("withinstep"),
                DeclarationHandle.Create(Module + ".withinStep"), H("Cross coefficient within a half-frequency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Add the sum-kernel coefficient to the difference-kernel coefficient when the half-frequency is self-inverse."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("passesscalartests"),
                DeclarationHandle.Create(Module + ".PassesScalarTests"), H("Scalar tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a nonself-inverse half-frequency with a nonzero sum coefficient, the two same-parity coefficients and the difference coefficient vanish. Otherwise write z for the full positive root raised to the canonical half-index and multiplied by the within-frequency cross coefficient. Either the two same-parity coefficients agree and the imaginary part of z vanishes, or their sum and the real part of z vanish."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sparsecolumns-iff-scalartests"),
                DeclarationHandle.Create(Module + ".sparseColumns_iff_scalarTests"), H("Scalar tests characterize sparsity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a nonself-inverse half-frequency the sum kernel transfers a character to its negated full frequency. At each half-frequency the two lifts differ by half the full order. Sparsity of both columns yields the scalar tests, and the tests give sparsity in each column, including zero columns."))), DescribeRole.Theorem))));
}
