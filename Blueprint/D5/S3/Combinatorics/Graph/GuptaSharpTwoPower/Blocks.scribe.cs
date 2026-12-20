using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Blocks";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourier cancellation in parity blocks.",
        H("Fourier cancellation in parity blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("evenvertex"),
                DeclarationHandle.Create(Module + ".evenVertex"), H("Even vertex coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Send the half-index to twice any integer representative in the full cyclic group."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("evenvertex-intcast"),
                DeclarationHandle.Create(Module + ".evenVertex_intCast"), H("Integer representatives of even vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The even-vertex map doubles integer representatives."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frequency-mul-evenvertex"),
                DeclarationHandle.Create(Module + ".frequency_mul_evenVertex"), H("Character multiplication at even vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Multiplying an even vertex by a full frequency acts through half-order reduction of the frequency."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("halfreduction-halfcast"),
                DeclarationHandle.Create(Module + ".halfReduction_halfCast"), H("Reduction of the half-order residue"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The half-order residue maps to zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sum-diagonal-fiber-eq-zero"),
                DeclarationHandle.Create(Module + ".sum_diagonal_fiber_eq_zero"), H("Diagonal Fourier coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every diagonal frequency, the sum of Fourier coefficients with that image-minus-input frequency vanishes when the original matrix has zero diagonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fourier-parity-blocks"),
                DeclarationHandle.Create(Module + ".fourier_parity_blocks"), H("Circulant and cross-block kernels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two diagonal Fourier terms over a sign-reversing half-frequency cancel within either vertex parity. The remaining terms in each same-parity block use the difference coordinate. The cross block is a sum of a difference kernel and a sum kernel."))), DescribeRole.Theorem))));
}
