using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class WalshPriorCrossingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact prior crossing for a literal Walsh readout",
        H("Exact prior crossing for a literal Walsh readout"), Blocks(
            Describe.Lean(DescribeId.Create("actual-four-weight-crossing"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/WalshPriorCrossing.actual_four_weight_crossing"),
                H("Equal-prior superiority reverses at the second exact prior"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Enumerating all four-bit sites and every physical readout sign gives exact integer totals. The selected record beats the complete independent record by 3/176 at prior 1/2 and loses by 1/88 at prior 7/11. The independent and actually erased records agree at both priors. Separate statements prove the optimal scalar decision, the finite-knot area formula and parity cancellation of the second-moment difference. The full higher-moment classifier and transport interpretation for all parameters are written separately; no arbitrary noncommuting comparison is asserted."))), DescribeRole.Theorem))));
}
