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
                Blocks(Paragraph(Text(
                    "Split the finite index into the observed prefix and the unread suffix. "
                    + "Fixing a prefix leaves exactly the function space on the unread indices. "
                    + "Its cardinality is the alphabet size to the unread length."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complete-shell-and-bit-fibers"),
                DeclarationHandle.Create(Gid + ".complete_shell_and_bit_fibers"),
                H("A hidden shell contributes six hidden binary positions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The shell alphabet has sixty-four states and the bit alphabet has two. "
                    + "Applying the same fiber theorem gives six binary positions per hidden "
                    + "shell and one per hidden bit."))),
                DescribeRole.Theorem))));
}
