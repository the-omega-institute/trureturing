using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words;

internal sealed class PrefixWindowFibersDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Words/PrefixWindowFibers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unread suffix is a free coordinate of a finite prefix observation.",
        H("Exact finite prefix observation fibers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prefix-window-fiber-cardinality"),
                DeclarationHandle.Create(Gid + ".fiber_card"),
                H("Every observed prefix leaves one free suffix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Split the finite index into the observed prefix and the unread suffix. "
                        + "Fixing a prefix leaves exactly the function space on the unread indices. "
                        + "Its cardinality is the alphabet size to the unread length.")),
                    Paragraph(Text(
                        "For an alphabet of sixty-four complete shell states, each unread shell "
                        + "contributes six unseen binary positions. For an alphabet of two "
                        + "raw bit states, each unread position contributes one."))),
                DescribeRole.Theorem))));
}
