using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class TerminalOnlyObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The current empty-production-table layout can diverge on a terminal bi-tag input.",
        H("A terminal-only bi-tag input that diverges on the reference tape"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("terminal-only-loader-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Halting for the fixed terminal-only input"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use one A letter and one E tag. The E tag is terminal, there are no "
                    + "nonterminal productions, and the dataword is the terminal tag followed "
                    + "by the letter. Set the spacer count to zero. The abstract bi-tag halt "
                    + "rule applies immediately. The claim asks whether any finite tick budget "
                    + "yields a halt observation of the current loaded reference machine."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("terminal-only-loader-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("No tick budget yields a halt observation"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "After 960 successful moves the head is beyond the original left tape. "
                    + "In state u1 it sees a blank and the left list is empty. Each subsequent "
                    + "step writes the separator, moves left, and returns to u1 on another "
                    + "blank. Thus no fuel budget yields a halt observation. This result "
                    + "concerns the current loader's empty-table convention."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("run-after-moves"),
                DeclarationHandle.Create(Prefix + "run_after_moves"),
                H("Use continuing moves as a run prefix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "After the counted continuing moves, the remaining fuel yields the later observation."))),
                DescribeRole.Theorem))));
}
