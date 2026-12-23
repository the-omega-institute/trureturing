using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class CommonProbeGroupOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/CommonProbeGroupOrder";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The possible orders of the common probe group", H("The possible orders of the common probe group"), Blocks(
            Describe.Lean(DescribeId.Create("common-probe-order"),
                DeclarationHandle.Create(Owner + ".commonGroup_card_cases"),
                H("Orders one, two, three and twelve"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The nonzero probe acts by invertible conjugation. Its common group has order dividing twelve. An order-four group matches all three axes and therefore every signed half rotor."))),
                DescribeRole.Theorem))));
}
