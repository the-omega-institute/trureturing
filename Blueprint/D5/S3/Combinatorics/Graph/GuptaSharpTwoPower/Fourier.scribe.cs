using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerFourierDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Fourier";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic Fourier matrix of rational adjacency.",
        H("The cyclic Fourier matrix of rational adjacency"),
        Blocks(
            Describe.Lean(DescribeId.Create("fouriermatrix"),
                DeclarationHandle.Create(Module + ".fourierMatrix"), H("Mixed-sign Fourier matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The row exponent has a negative sign and the column exponent a positive sign. The normalization is the reciprocal of the cyclic order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sparsecolumns"),
                DeclarationHandle.Create(Module + ".SparseColumns"), H("Sparse Fourier columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every column has at most one nonzero entry."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fouriermatrix-mul-eq-zero-iff"),
                DeclarationHandle.Create(Module + ".fourierMatrix_mul_eq_zero_iff"), H("Unit action on support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The cyclotomic minimal polynomial over the rationals is shared by the primitive root and its unit powers. Simultaneous unit multiplication of the row and column frequencies preserves zero entries."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fouriermatrix-ishermitian"),
                DeclarationHandle.Create(Module + ".fourierMatrix_isHermitian"), H("Hermitian Fourier matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mixed-sign transform of a rational symmetric matrix is Hermitian."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-frequency-involution"),
                DeclarationHandle.Create(Module + ".exists_frequency_involution"), H("Frequency involution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A nonzero entry in every active column identifies its image under the involution. Hermitian symmetry pairs the support. The involution fixes every zero column and fixes zero frequency when the zero-frequency diagonal entry is nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fouriermatrix-inverse"),
                DeclarationHandle.Create(Module + ".fourierMatrix_inverse"), H("Fourier inversion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inverse transform uses the opposite signs and the reciprocal of the cyclic order."))), DescribeRole.Theorem))));
}
