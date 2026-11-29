using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class PrincipalMinorSpectralReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/PrincipalMinorSpectralReadout";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/dentonparketaozhang2022eigenvectors");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A deleted principal minor recovers the weight of an eigenvector coordinate.",
        H("Eigenvector weights from principal minors"),
        Blocks(Describe.Lean(
            DescribeId.Create("principal-minor-evaluation-at-simple-eigenvalue"),
            DeclarationHandle.Create(Owner + ".charpoly_delete_eval_at_simple_eigenvalue"),
            H("The deleted principal minor at a simple eigenvalue"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(
                Paragraph(Text(
                    "Let H be a complex Hermitian matrix indexed by Fin(n+1) and let p be "
                    + "its characteristic polynomial. Choose an index k such that the eigenvalue "
                    + "x at k differs from every other indexed eigenvalue. Let u be the associated "
                    + "unit vector in the orthonormal eigenbasis. For every coordinate i, let "
                    + "dᵢ be the characteristic polynomial of H with row and column i deleted.")),
                Paragraph(Text(
                    "The derivative p′(x) is nonzero and dᵢ(x) equals p′(x) times the squared "
                    + "modulus of the coordinate uᵢ. Thus the ratio dᵢ(x)/p′(x) recovers that "
                    + "weight, including when the weight vanishes.")),
                Paragraph(Text(
                    "In the orthonormal eigenbasis, the adjugate of xI−H is diagonal. All "
                    + "entries except the k-th vanish. The k-th entry is the product of the "
                    + "other spectral differences, which is p′(x). Conjugation transports the "
                    + "adjugate to the original basis. Its i-th diagonal entry is the principal "
                    + "cofactor and hence dᵢ(x)."))),
            DescribeRole.Theorem))));
}
