using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerEnergyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Energy";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The spectral equality for directed-edge additive energy.",
        H("The spectral equality for directed-edge additive energy"),
        Blocks(
            Describe.Lean(DescribeId.Create("complexmatrix"),
                DeclarationHandle.Create(Module + ".complexMatrix"), H("Complex adjacency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Coerce the entries of the adjacency matrix from the rationals to the complex numbers."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edgeconvolution"),
                DeclarationHandle.Create(Module + ".edgeConvolution"), H("Directed-edge convolution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For cyclic labels the convolution counts ordered pairs of directed edges with the prescribed sum."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("edgeadditiveenergy"),
                DeclarationHandle.Create(Module + ".edgeAdditiveEnergy"), H("Additive energy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the squares of the convolution values over all sums of two directed edges."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("spectralsharp"),
                DeclarationHandle.Create(Module + ".SpectralSharp"), H("Spectral sharpness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The directed-edge additive energy equals the square of the order times the trace of the fourth adjacency power."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("spectralsharp-iff-sparsecolumns"),
                DeclarationHandle.Create(Module + ".spectralSharp_iff_sparseColumns"), H("Spectral equality and Fourier support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Parseval converts the energy into the fourth powers of the entrywise Fourier norms with the square-of-order factor. The trace excess is the sum of the same-column cross products of squared norms and the squared norms of the off-diagonal entries of the squared Fourier matrix. It vanishes exactly for sparse Fourier columns."))), DescribeRole.Theorem))));
}
