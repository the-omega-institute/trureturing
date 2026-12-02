using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48PrismTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The symmetric single-P4 prism trace at central charge 48",
        H("The symmetric single-P4 prism trace at central charge 48"),
        Blocks(Describe.Lean(
            DescribeId.Create("c48-symmetric-prism-transfer"),
            DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48PrismTransfer.symmetric_prism_transfer"),
            H("The triangle trace square sum"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Set the (a, b) entry of Aᵢ to Ω(i, b, a), where Ω is cyclic and changes sign under the exchange of its last two indices. " +
                    "For K = Σᵢ Aᵢ ⊗ Aᵢ and each symmetric matrix Sᵤ, the column-major entry (j, i) of K vec(Sᵤ) is −tr(Sᵤ Aᵢ Aⱼ). " +
                    "Rotate both cubic factors, exchange the last two indices in one factor, and use symmetry of Sᵤ to put the reindexed sum in trace order.")),
                Paragraph(Text(
                    "The rung Gram Q is the sum of the outer products of the vec(Sᵤ). Since K is symmetric, tr(K² Q) is the sum of the squares of the transferred entries. " +
                    "The column-major reshuffle sends the rung Gram to Σᵤ Sᵤ ⊗ Sᵤ. Expanding K² and taking the trace of each Kronecker product gives the same sum by cyclicity of trace. " +
                    "The calculation holds for finite index types over any commutative ring.")))))));
}
