using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Diagonal Fourier frequency fibers at powers of two.",
        H("Diagonal Fourier frequency fibers at powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("halfreduction"),
                DeclarationHandle.Create(Module + ".halfReduction"), H("Half-order reduction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reduce a residue modulo half the full cyclic order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("halfreduction-eq-zero-iff"),
                DeclarationHandle.Create(Module + ".halfReduction_eq_zero_iff"), H("Kernel of half-order reduction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The kernel consists of zero and the half-order residue."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reduction-and-diagonal-fiber"),
                DeclarationHandle.Create(Module + ".reduction_and_diagonal_fiber"), H("Signs and diagonal-frequency fibers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An equivariant involution fixing zero preserves additive orders. After half-order reduction it sends each frequency to itself or its negative. If the reduced frequency changes, the full difference between the image and the original frequency has exactly two preimages. The two preimages differ by half the full order and belong to the same unit orbit."))), DescribeRole.Theorem))));
}
