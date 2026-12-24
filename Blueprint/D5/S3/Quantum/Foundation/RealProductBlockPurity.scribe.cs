using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Foundation;

internal sealed class RealProductBlockPurityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A purity bound and its rank equality criterion from real product statistics.",
        H("Flat real product states and the rank at equality"),
        Blocks(
            Describe.Lean(DescribeId.Create("trace-squared-by-blocks"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RealProductBlockPurity.trace_squared_by_blocks"),
                H("The trace of the square is the sum of block energies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a positive semidefinite real matrix C on two finite index sets, " +
                        "the trace of C² is the sum over ordered pairs of blocks B of the traces " +
                        "of BᵀB. Symmetry of C identifies each transposed block with the opposite " +
                        "block, and regrouping the trace gives the equality. This decomposition " +
                        "lets the qutrit purity argument bound the cross-block energies separately."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-purity-bound-and-rank"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RealProductBlockPurity.normalized_purity_bound_and_rank"),
                H("The second factor gives an inverse-dimension purity cap with exact rank equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take nonempty finite coordinate factors and a positive semidefinite " +
                        "matrix that agrees with the uniform density on every real product vector. " +
                        "The density is bounded above by the identity times the inverse dimension " +
                        "of the second factor in positive-semidefinite order. Its purity is at " +
                        "most the same inverse dimension, and its rank is at least that dimension. " +
                        "Purity attains the bound exactly at that rank.")),
                    Paragraph(Text(
                        "Scale by the product dimension. Testing a fixed first-factor coordinate " +
                        "makes each diagonal block the identity. Positivity of a two-block " +
                        "principal submatrix makes each off-diagonal block a contraction. " +
                        "Summing the trace defects gives the bound. At equality all these " +
                        "defects vanish and the Gram columns lie in one block's range. " +
                        "Conversely, at that rank every block's Gram columns form an orthonormal " +
                        "basis of the range, so all cross blocks are orthogonal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-composition-at-purity-cap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Foundation/RealProductBlockPurity.purity_cap_attained_iff_norm_composition"),
                H("Attaining the bound is equivalent to norm composition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The bound is attained exactly when the two input factors admit a real " +
                        "bilinear map to an output space of the dimension of the second factor " +
                        "whose squared norm is the product of the input squared norms. This " +
                        "gives the reduction to the classical norm-composition dimension question."))),
                DescribeRole.Theorem)),
        []));
}
