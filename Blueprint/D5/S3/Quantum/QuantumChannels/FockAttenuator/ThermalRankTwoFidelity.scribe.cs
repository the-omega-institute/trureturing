using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class ThermalRankTwoFidelityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/gao2026thermalloss");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-two thermal-loss fidelity obstruction.",
        H("Strict rank-two improvement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rank-two-hellinger-strict"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalRankTwoFidelity."
                    + "rankTwo_hellinger_strict"),
                H("Strict gap above the rank-two resource overlap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For 0 < z < t < 1, let s = (t − z)/(1 − tz) and form the explicit "
                    + "signed products of the ideal thermal bath amplitudes and the rank-two "
                    + "truncated two-mode-squeezed resource after the Braunstein–Kimble noise "
                    + "mode transformation. The absolute values are summable and their sum squared is "
                    + "strictly larger than 1 − s⁴, the squared signed resource overlap. Thus "
                    + "the pure-loss overlap formula, extended to thermal loss by replacing the Schmidt ratio, cannot "
                    + "be the exact rank-two simulation fidelity in the positive-noise, "
                    + "non-entanglement-breaking region."))),
                DescribeRole.Theorem))));
}
