using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class RealProductBlockPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A purity bound and its rank equality criterion from real product statistics.",
        H("Flat real product states and the rank at equality"),
        Blocks(
            Describe.Lean(DescribeId.Create("normalized-purity-bound-and-rank"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RealProductBlockPurity.normalized_purity_bound_and_rank"),
                H("The second factor gives an inverse-dimension purity cap with exact rank equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take nonempty finite coordinate factors and a positive semidefinite " +
                        "matrix that agrees with the uniform density on every real product vector. " +
                        "Its purity is at most the inverse dimension of the second factor. " +
                        "Equality holds exactly when the matrix has rank equal to that dimension.")),
                    Paragraph(Text(
                        "Scale by the product dimension. Testing a fixed first-factor coordinate " +
                        "makes each diagonal block the identity. Positivity of a two-block " +
                        "principal submatrix makes each off-diagonal block a contraction. " +
                        "Summing the trace defects gives the bound. At equality all these " +
                        "defects vanish and the Gram columns lie in one block's range. " +
                        "Conversely, at that rank every block's Gram columns form an orthonormal " +
                        "basis of the range, so all cross blocks are orthogonal."))),
                DescribeRole.Theorem)),
        []));
}
