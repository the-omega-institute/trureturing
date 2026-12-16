using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class AdjacentPeakEnumerationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sorting class of the stack avoiding 1-32 and 2-31 has large Schroeder cardinality.",
        H("The Schroeder Enumeration of the Adjacent Peak Stack"),
        Blocks(Describe.Lean(
            DescribeId.Create("adjacent-peak-stack-schroeder-enumeration"),
            DeclarationHandle.Create("D5/S3/Combinatorics/VincularStack/AdjacentPeakEnumeration.result"),
            H("The sorting-class count"),
            StatementSource.FromAuthor(Disp(CountingFormula())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Words/zhao2024vincular")),
            Blocks(
                Paragraph(Text("For every positive n, count the permutations of length n whose output "
                    + "from the right-greedy stack avoids classical 231. The stack avoids the two patterns "
                    + "1-32 and 2-31, with the last two entries required to be adjacent. Zhao identifies "
                    + "the sequence in Table 4 by computation and leaves the enumeration as a conjecture. "
                    + "The proof below uses index n minus one with the size-one count equal to one.")),
                Paragraph(Text("The sortable inputs avoid 1324 and 2314. Inserting a new maximum can "
                    + "create either pattern exactly when the prefix before the insertion site contains "
                    + "a triple whose middle entry is the largest. The allowed insertion sites form an "
                    + "initial segment, and their counts give the labels of a generating tree.")),
                Paragraph(Text("Schroeder paths have the same generating tree. At a path of size n minus "
                    + "one, removing diagonal steps leaves a Dyck word. For a Dyck word of semilength k, "
                    + "choose which 2k positions in the full sequence of n minus one plus k steps "
                    + "belong to that word. Summing over k gives the stated count."))),
            DescribeRole.Theorem))));

    private static Formula CountingFormula()
    {
        var n = StrataLint.Scribe.FormulaDsl.Id("n");
        var zero = new Formula.Number(0);
        var one = new Formula.Number(1);
        var positive = new Formula.Relation(zero, FormulaRelationOperator.LessThan, n);
        var index = new Formula.Binary(n, FormulaBinaryOperator.Subtract, one);
        var count = new Formula.FunctionCall(FormulaIdentifier.Create("zhaoTableFourSortingCount"), [n]);
        var schroeder = new Formula.FunctionCall(FormulaIdentifier.Create("zhaoTableFourLargeSchroeder"), [index]);
        var equation = new Formula.Relation(count, FormulaRelationOperator.Equal, schroeder);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"),
            StrataLint.Scribe.FormulaDsl.Id("Nat"), new Formula.Logic(positive, FormulaLogicOperator.Implies, equation));
    }
}
