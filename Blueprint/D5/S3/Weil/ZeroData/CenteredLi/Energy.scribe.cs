using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class EnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/Energy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Moving packet approximation identifies the discrete square mean.",
        H("Identification from finite packet energies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("packetapproximation"),
                DeclarationHandle.Create(Prefix + "PacketApproximation"),
                H("Approximation uniformly over sufficiently high fixed cutoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real sequence c and real-cutoff family p of real sequences, packet approximation means: for every epsilon>0 there is a real Vzero such that for every fixed real V>=Vzero, the root mean square of c-p(V) is eventually less than epsilon as the natural sample size tends to infinity. The eventual sample threshold may depend on epsilon and V."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("packet-energy-squeeze"),
                DeclarationHandle.Create(Prefix + "packet_energy_squeeze"),
                H("A two-cutoff norm squeeze"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let c be a real sequence, p a real-cutoff family, T and ell real numbers, and L a real function. Assume packet approximation, convergence of the root mean square of p(V)-p(T) to L(V) for every real V>=T, and convergence of L(V) to ell as V tends to infinity. Then the root mean square of c-p(T) tends to ell. First fix V and pass to the sample-size limit; only afterward let V increase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("packet-square-energy-squeeze"),
                DeclarationHandle.Create(Prefix + "packet_square_energy_squeeze"),
                H("The corresponding square-energy limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the same packet approximation and finite-cutoff norm-limit hypotheses, the discrete square mean of c-p(T) tends to ell squared. The conclusion follows by squaring the norm limit."))),
                DescribeRole.Theorem))));
}
