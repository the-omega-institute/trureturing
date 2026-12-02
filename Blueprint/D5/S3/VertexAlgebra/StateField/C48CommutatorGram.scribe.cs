using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48CommutatorGramDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/StateField/C48CommutatorGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The commutator Gram in the three central-charge-48 exterior channels",
        H("The commutator Gram in the three central-charge-48 exterior channels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("commutator-gram-eq"),
                DeclarationHandle.Create(Prefix + "commutator_gram_eq"),
                H("The Gram of the commutator coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite real matrix family of common transpose parity, reshuffling the square of the matrix channel gives the Frobenius Gram of the ordered products. Pairing against skew inputs extracts one half of each commutator. The skew matrix yxᵀ − xyᵀ represents x∧y. The two outer products give twice the determinant pairing under the Frobenius form, so the exterior pairing is one half of the Frobenius pairing.")))),
            Describe.Lean(
                DescribeId.Create("skew-channel-sq-eq"),
                DeclarationHandle.Create(Prefix + "skew_channel_sq_eq"),
                H("The skew compression of a squared channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose the commutators of a skew family agree with a self-adjoint matrix map applied to the ordered coordinate wedges. On skew inputs whose images are skew, the compressed reshuffle of the squared channel has the pairing of the square of that map.")))),
            Describe.Lean(
                DescribeId.Create("c48-commutator-gram-on-block"),
                DeclarationHandle.Create(Prefix + "c48_commutator_gram_on_block"),
                H("The three exact Gram scalars"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume the squared Ward crossing, the commutator action of the self-adjoint map on ordered coordinate wedges, and the stated eigenvector and matrix readouts for the tested block. Then the exterior Gram scalars in the weight-three, weight-five and complementary blocks are 41595000, 2874375/4 and 98766. The theorem takes the Ward inputs in matrix form. Their derivation for the positive real form of a central-charge-48 vertex operator algebra is a separate proof obligation.")))))));
}
