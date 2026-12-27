using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhasesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhases";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The selected nonterminal production restores synchronization.",
        H("Nonterminal production on the six-state bi-tag machine"),
        Blocks(
            Result("nonterminal-tag-step", "nonterminal_tag_step",
                "Take the source production at a leading nonterminal tag",
                "Each indexing pass consumes one zero and marks one production divider. The return "
                + "restores the intervening cells, including previously used dividers. The combined "
                + "tag and letter run selects the actual table row. The printing branches append "
                + "zero pairs or a separator and a zero, and preserve the earlier data on return. "
                + "The second letter of a two-letter row uses an extended block shorter than the "
                + "terminal marker. A terminal output tag uses a separated field. Other output "
                + "tags use an unbroken run. The complete path restores synchronization after a "
                + "positive number of moves and excludes an earlier halt."))));
}
