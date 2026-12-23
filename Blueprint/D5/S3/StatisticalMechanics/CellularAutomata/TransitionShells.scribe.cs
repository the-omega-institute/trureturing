using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class TransitionShellsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/TransitionShells";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary frame pairs are counted by the axes on which the two frames differ.",
        H("Hamming shells of binary transitions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-transition-shell-cardinality"),
                DeclarationHandle.Create(Gid + ".transition_shell_card"),
                H("Count ordered pairs by their changed axes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Keep the earlier frame and record the subset of changed coordinates. "
                    + "These data determine the later frame by complementing each selected bit. "
                    + "The earlier frame is arbitrary and the size of the subset is the "
                    + "Hamming distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("packed-transition-shell-cardinality"),
                DeclarationHandle.Create(Gid + ".packed_transition_shell_card"),
                H("Count shells in the interleaved state code"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Decode the past and present frames with the existing interleaved "
                    + "paired-radix address equivalence. Transport the pair count to "
                    + "the packed states using this equivalence."))),
                DescribeRole.Theorem))));
}
