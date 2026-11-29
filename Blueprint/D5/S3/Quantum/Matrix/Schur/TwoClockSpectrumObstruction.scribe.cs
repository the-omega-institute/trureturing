using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;

internal sealed class TwoClockSpectrumObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Schur/TwoClockSpectrumObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two unordered two-port clock spectra can conceal the sum of the residue ranks.",
        H("Unordered clock spectra and residue ranks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-clock-spectrum-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("Proposed recovery of the residue rank sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For diagonal residues at two known poles, observe the unordered eigenvalue "
                    + "pairs of the response at frequencies one and two and the trace at every "
                    + "frequency. The proposed criterion says these observations determine the "
                    + "sum of the two residue ranks."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("two-clock-spectrum-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Two equal spectra with different residue rank sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use poles −1/2 and 1/2, with weights 3/32 and 1/24 on "
                        + "different ports in the first response. In the second response both "
                        + "ports receive positive weight at each pole. Both systems have total "
                        + "weight 13/96, so they admit strictly contractive realizations.")),
                    Paragraph(Text(
                        "The first response agrees with the second in port order at frequency "
                        + "one and in reverse port order at frequency two. Their residue traces "
                        + "agree at each pole. The rank sums are two and four, which give the "
                        + "minimum dimensions for the full Schur responses in chapter 14 of "
                        + "Omega Unification."))),
                DescribeRole.Theorem)),
        []));
}
