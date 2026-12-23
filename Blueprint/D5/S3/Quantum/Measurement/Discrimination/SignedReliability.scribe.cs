using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class SignedReliabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact signed transport for binary reliability experiments",
        H("Exact signed transport for binary reliability experiments"), Blocks(
            Describe.Lean(DescribeId.Create("symmetric-binary-signed-budget"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_signed"),
                H("Coarse transport with column reliability budgets is equivalent to signed transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each target column uses one bias factor, its requested first moment divided by its available first moment. The zero-budget column is handled by a fair sign split. The reverse implication forgets the sign and uses nonnegative source reliability."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("symmetric-binary-hinge-necessity"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/SignedReliability.stop_loss_of_budget"),
                H("Every feasible coarse transport dominates all target hinge tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonnegative hinge dominates both zero and the centered reliability. Sum first down each target column, then over columns; the source marginal recovers its hinge expectation. This proves necessity, not the finite dual converse."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("symmetric-binary-common-channel"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/SignedReliability.budget_iff_common_channel"),
                H("A reliability budget certifies one stochastic channel for both binary labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the same-sign and flipped masses by the strictly positive source mass. The two target signs and both source labels are transported by the resulting single equivariant kernel. Conversely its action recovers the signed joint masses. For the probability-law interpretation, the source and target masses each sum to one and all reliabilities lie in [0,1]."))), DescribeRole.Theorem))));
}
