using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class IndependenceRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite independence number recurrence.",
        H("Finite independence number recurrence"),
        Blocks(
            Describe.Lean(DescribeId.Create("indep-on-univ"), DeclarationHandle.Create(Module + ".indepOn_univ"),
                H("Indepon univ"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the whole of a finite vertex type, the restricted independence number equals the graph's independence number."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("indep-on-erase"), DeclarationHandle.Create(Module + ".indepOn_erase"),
                H("Indepon erase"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The independence number on U is the greater of the number after deleting a selected vertex and one plus the number on its nonneighbors in the remaining set. The two terms correspond to independent sets omitting and containing the vertex."))), DescribeRole.Theorem))));
}
