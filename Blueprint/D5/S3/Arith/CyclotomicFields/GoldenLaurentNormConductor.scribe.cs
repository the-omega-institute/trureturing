using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenLaurentNormConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenLaurentNormConductor", H("Finite Laurent norm-conductor coefficient identities"), Blocks(
            Describe.Lean(DescribeId.Create("divisor-readout"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.divisorReadout"),
                H("Finite Laurent divisor readout"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The readout is the index times the sum of coefficients at multiples of that index."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finite-laurent-trace"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_laurent_trace"),
                H("Finite Laurent coefficient trace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full primitive-root trace of a finite coefficient sum equals the divisor readout."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("log-coefficient-vector"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.logCoefficientVector"),
                H("Normalized finite logarithmic coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given power coefficients and signed denominator-unit factors, each finite coefficient is the sum of its p-power-weighted logarithmic terms."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finite-log-vector-truncate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_vector_truncate"),
                H("Exact simultaneous coefficient truncation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every normalized logarithmic coefficient at truncation order at least k is equal modulo p to the power k to the coefficient at order k."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-log-readout-truncate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_readout_truncate"),
                H("Exact divisor readout truncation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All divisor readouts of the normalized coefficient vector agree with those at truncation order k."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-log-exceptional-redundant"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_exceptional_redundant"),
                H("Exceptional fundamental index vanishes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exceptional index p to the power s plus one has zero readout for every truncation order at least k, provided k is at most s plus one."))), DescribeRole.Theorem)
        )));
}
