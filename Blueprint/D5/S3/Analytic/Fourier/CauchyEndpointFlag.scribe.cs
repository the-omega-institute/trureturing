using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyEndpointFlagDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Dlmf =
        LibraryNoteRef.Create("D5/L/Analysis/nist2010dlmfjacobi");
    private const string ReviewedProof = "https://github.com/the-omega-institute/"
        + "trureturing-books/issues/10415#issuecomment-7689263029";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized endpoint flag direction and its top-mode overlap for the fixed-rank Cauchy cut.",
        H("The Cauchy endpoint flag direction"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-endpoint-flag-vector"),
            DeclarationHandle.Create("D5/S3/Analytic/Fourier/CauchyEndpointFlag.endpointFlagVector_spec"),
            H("The normalized flag vector and its strict coupling to the top mode"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Dlmf),
            Blocks(Paragraph(Text(
                "In dimension ell+n+1, take sqrt(2n+1) times q^n times the shifted Jacobi "
                + "polynomial of degree ell with parameter 2n+1. This polynomial belongs to "
                + "the order-n flag and is perpendicular to every polynomial in the next "
                + "flag for the ambient unweighted integral on [0,1]. Its squared norm is "
                + "one and its order-n coefficient is sqrt(2n+1) times choose(ell+2n+1,ell). "
                + "Repeated integration by parts gives weighted orthogonality from cleared "
                + "Rodrigues. Integrating the derivative of q^(2n+1) times the squared "
                + "Jacobi polynomial gives the ambient norm, using the value at one and "
                + "orthogonality against the polynomial derivative. Write d=ell+n. The "
                + "ambient pairing with the positive-leading top Legendre vector is "
                + "(-1)^ell times sqrt(2n+1)/sqrt(2d+1) times choose(2d+1,ell)/choose(2d,d). "
                + "The top Legendre moment reduces this pairing to the leading coefficient "
                + "of the flag vector. The squared pairing is strictly positive, including "
                + "order zero and the last mode. "
                + "[Reviewed Books proof, equations (8)–(10)](" + ReviewedProof + ")."))),
            DescribeRole.Theorem))));
}
