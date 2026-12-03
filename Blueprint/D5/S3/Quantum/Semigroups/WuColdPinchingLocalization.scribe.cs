using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuColdPinchingLocalizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuColdPinchingLocalization.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A temperature-uniform weighted gain from spectator pinching in Wu's cold deficit.",
        H("Spectator pinching in the cold Gibbs neighborhood"),
        Blocks(
            Paragraph(Text("Use Wu's cubic deficit with one cold signed CAR mode and one tracial spectator, " +
                "arXiv:2610.33686v1, equation (3.54). In relative coordinates write Fₜ(H) for the actual " +
                "operator deficit on the root Mₜ(I+H), with ratios 1/t and 1.")),
            Describe.Lean(DescribeId.Create("spectator-pinch"), DeclarationHandle.Create(Owner + "spectatorPinch"),
                H("Spectator occupation pinching"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Wu), Blocks(Paragraph(Text(
                    "For an occupation matrix X, P(X) = (X + U X U*)/2. The diagonal unitary U has " +
                    "sign +1 on the first spectator occupation and −1 on the second."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pinching-gain"), DeclarationHandle.Create(Owner + "pinching_gain"),
                H("Uniform weighted gain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
                Blocks(Paragraph(Text("For 0 < t ≤ 1/32 and Hermitian H with operator norm at most 1/4,000,000, " +
                    "Fₜ(H) ≥ Fₜ(P(H)) + (9/10) Wₜ(H−P(H)). The line from P(H) to H stays in the ball. " +
                    "The line deficit is even about P(H) by spectator sign conjugation, so its derivative " +
                    "vanishes there. The full Hessian estimate and the transverse base lower bound give " +
                    "curvature at least (9/5) Wₜ(H−P(H)) along the segment.")))))));
}
