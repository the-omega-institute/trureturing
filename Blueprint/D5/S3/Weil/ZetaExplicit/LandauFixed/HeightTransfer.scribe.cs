using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit.LandauFixed;

internal sealed class HeightTransferDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bound for changing the inclusive positive zero cutoff.",
        H("Transfer between nearby cutoff heights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("landau-nearby-cutoff-difference"),
                DeclarationHandle.Create(Owner + "cutoffScore_sub_bound"),
                H("The change in the phase sum is at most logarithmic"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 1<=V<=U<=V+2, subtract the multiplicity-weighted phase sum "
                        + "through V from the sum through U. Uniformly in the frequency, "
                        + "the norm of the difference is at most C*log(V+9).")),
                    Paragraph(Text(
                        "The difference is supported exactly on V<Im(rho)<=U. "
                        + "The local zero count bounds the total analytic multiplicity "
                        + "there, and each ordinate phase has norm one."))),
                DescribeRole.Theorem))));
}
