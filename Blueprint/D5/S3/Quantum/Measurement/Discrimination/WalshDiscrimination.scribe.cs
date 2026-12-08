using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class WalshDiscriminationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantum readout of the marked Walsh rank cap",
        H("Quantum readout of the marked Walsh rank cap"), Blocks(
            Describe.Lean(DescribeId.Create("walsh-physical-marked-rank-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.physical_marked_rank_cap"),
                H("The weighted parity rank bounds the gap between optimal marked and erased readouts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conditioned parity and independent marginalization define different finite experiments in one diagonal density-state model. Every complex effect is bounded and both extrema are attained by diagonal projectors. The exact bias difference is the original weighted Walsh parity response plus the deletion tent, divided by the number of mark flags and the common intensity scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-actual-forgotten-marginal"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.forgotten_is_actual_marginal"),
                H("Forgetting is the actual partial trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The forgotten state equals the literal sum of diagonal blocks over the independent sign, including the off-diagonal zero identities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-flagged-experiment-density"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.all_experiments_density"),
                H("Selected, independent, and forgotten experiments are density matrices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A single input-only intensity bound suffices for positive semidefiniteness and unit trace of both binary labels in all three experiments."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-success-bias"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination.equal_prior_success"),
                H("Bias equals twice the actual success probability minus one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two outcome effects are E and I minus E, and the success formula is the trace rule for two equally likely labels."))), DescribeRole.Theorem))));
}
