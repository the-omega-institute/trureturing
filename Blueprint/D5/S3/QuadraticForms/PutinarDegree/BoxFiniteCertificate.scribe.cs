using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.PutinarDegree;

internal sealed class BoxFiniteCertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/baldikocvara2026conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite sums of squares for the box family",
        H("Finite sums of squares for the box family"), Blocks(
            Describe.Lean(DescribeId.Create("box-finite-certificate-box-family-has-finite-certificate"),
                DeclarationHandle.Create(Prefix + "box_family_has_finite_certificate"),
                H("Existence of finite SOS degree for every positive pair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every ε ≥ 0 and δ > 0 there exists a natural d such that the box polynomial belongs to the degree-d truncated quadratic module. Choose N ≥ 1/√δ and c = 1/(N+1). The square generators split into a tail t²ᴺ(1 − t²) and a sum-of-squares geometric part. The weighted geometric identity expresses c minus the tail as a sum of squares. Combining the two coordinates with the nonnegative constant δ − c² gives a finite certificate for the shifted square product. Lift it to the box, multiply its SOS terms by z² and include ε(1 − z)²(x² + y²) and the third generator. The maximum of the unweighted degree and the sum of the three weighted degrees is a finite cap."))),
                DescribeRole.Theorem))));
}
