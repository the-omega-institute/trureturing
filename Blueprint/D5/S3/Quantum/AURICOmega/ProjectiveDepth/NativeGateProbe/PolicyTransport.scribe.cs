using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class PolicyTransportDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/PolicyTransport";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp bounds for every first native preparation.", H("Sharp bounds for every first native preparation"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-any-first-correct-guesses-le"),
                DeclarationHandle.Create(Owner + ".any_first_correct_guesses_le"),
                H("The 48-correct bound holds after any first native input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The first-input equivalences preserve the count of addresses for which a deterministic guess is correct."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-any-first-needs-two"),
                DeclarationHandle.Create(Owner + ".any_first_needs_two"),
                H("One native reading always leaves a collision"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every first preparation and every fixed address there is another address with the same endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-any-first-worst-and-total"),
                DeclarationHandle.Create(Owner + ".any_first_worst_and_total"),
                H("Some address needs a third reading and the total is at least 160"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The lower bounds apply to every deterministic adaptive second policy. The inverse change of frame carries an attaining identity-frame policy to an attaining policy for the selected first preparation."))),
                DescribeRole.Theorem))));
}
