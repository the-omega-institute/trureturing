using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class ExpansionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Expansion.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each core state i of positive integer length ℓ(i) is replaced by its ordered positions. Every nonterminal position advances deterministically, and the terminal position chooses the next core state using Q.",
        H("Expansion of a doubly stochastic core"),
        Blocks(
            Describe.Lean(DescribeId.Create("transition"),
                DeclarationHandle.Create(Prefix + "transition"), H("Expanded transition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The kernel distinguishes internal deterministic steps from terminal steps to position zero of a successor strand."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("expanded-row"),
                DeclarationHandle.Create(Prefix + "expanded_row"), H("Row stochasticity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The expanded transition is row stochastic when the core transition is row stochastic and every length is positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-col"),
                DeclarationHandle.Create(Prefix + "expanded_col"), H("Column stochasticity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The expansion preserves column stochasticity under the corresponding positive-length assumption."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-irreducible"),
                DeclarationHandle.Create(Prefix + "expanded_irreducible"), H("Reachability of the expansion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Positive paths between core states lift to paths between arbitrary expanded positions under the stated stochastic and positivity hypotheses."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-first-hit"),
                DeclarationHandle.Create(Prefix + "expanded_first_hit"), H("Exact first-hit formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The explicit potential-and-position expression solves the first-step equations of the expanded chain and gives the actual first-hit mean."))), DescribeRole.Theorem))));
}
