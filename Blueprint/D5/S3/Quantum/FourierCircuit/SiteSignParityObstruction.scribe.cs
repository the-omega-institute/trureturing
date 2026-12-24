using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class SiteSignParityObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed Gram tests do not identify fixed raw-site parity",
        H("Signed Gram tests do not identify fixed raw-site parity"), Blocks(
            Describe.Lean(DescribeId.Create("paired-heron-bell-cannot-distinguish-fixed-parity"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/SiteSignParityObstruction.paired_heron_bell_cannot_distinguish_fixed_parity"),
                H("A single site sign flip preserves the Gram tests while changing kernel parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Simultaneously flip one raw site in each of three four-site Grams. At every edge, the signed Heron deficit pair is unchanged or exchanged, and all three Bell trace gates retain their values. An actual parity-stable kernel supported on both matched pairs is transported to a kernel with opposite parity responses on those pairs. Thus this Gram relaxation cannot separate the two fixed sign gauges whenever the stated input exists; the result does not supply a simultaneously feasible triple or lift a sign flip to the full Born phase data."))), DescribeRole.Theorem))));
}
