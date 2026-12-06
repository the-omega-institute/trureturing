using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationSeparatedSyndromeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/perkovicplacke2026linearconstraints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An image obstruction for one separated syndrome block bounds the support of every finite preimage.",
        H("Finite preimages of separated syndromes"),
        Blocks(
            Paragraph(Text("An input term contributes a finitely supported output. Join two terms in a proposed preimage when their outputs share a nonzero labelled coefficient. At any output coordinate the graph puts all nonzero contributors in the same component.")),
            Describe.Lean(
                DescribeId.Create("separated-preimage-bound"),
                DeclarationHandle.Create(Owner + "separated_preimage_bound"),
                H("A separated sum forces a long support path"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Select the components that touch the obstructed block. If every path is too short to reach another block, restricting the input to the selected components gives a preimage of the obstructed block. Along a simple path, the cost is at most the single-term output diameter times the number of visited input terms. The latter is bounded by the support cardinality of the proposed preimage."))),
                DescribeRole.Theorem))));
}
