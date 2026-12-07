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
                        "Given the classical RH assertion, subtract the multiplicity-weighted phase sum "
                        + "through V from the sum through U. One positive constant C bounds "
                        + "the norm by C*log(V+9) for every 1<=V<=U<=V+2 and every frequency.")),
                    Paragraph(Text(
                        "The difference is supported exactly on V<Im(rho)<=U. "
                        + "The local zero count bounds the total analytic multiplicity "
                        + "there, and each ordinate phase has norm one."))),
                DescribeRole.Theorem))));
}
