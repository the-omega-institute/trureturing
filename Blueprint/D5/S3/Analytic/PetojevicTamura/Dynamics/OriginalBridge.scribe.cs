using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PetojevicTamura.Dynamics;

internal sealed class OriginalBridgeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PetojevicTamura/Dynamics/OriginalBridge.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/petojevictamura2026collatzprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Survival of the signed Collatz relation chain.",
        H("Survival of the signed Collatz relation chain"), Blocks(
            Describe.Lean(DescribeId.Create("petojevic-tamura-signed-state-tail"),
                DeclarationHandle.Create(Prefix + "state_tail"), H("Uniform square-root survival estimate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There is one real C > 0 such that for every signed state s and every natural t at least 1, survival t s is bounded above by C times the sum of the level of s, 1, and offsetMoment s, divided by the square root of t. If the level is d and the signed offset is b, offsetMoment s is the square root of |b| divided inside the square root by 3 to the power d.")),
                    Paragraph(Text("At positive levels, the phase derived from the 2-adic valuation of the offset pays for holding steps. A concave level potential and the square-root offset moment control avoidance of a finite target. A common absorbing block on that target and renewal over the remaining horizon give the uniform estimate."))), DescribeRole.Theorem))));
}
