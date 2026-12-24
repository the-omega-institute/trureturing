using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.VincularStack;

internal sealed class ZhaoAscentEnumerationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sortable permutations for 1-32 and 12-3 have a Catalan-weighted enumeration.",
        H("Zhao's Catalan-Weighted Enumeration"),
        Blocks(Describe.Lean(
            DescribeId.Create("zhao-ascent-stack-catalan-weighted-enumeration"),
            DeclarationHandle.Create("D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration.result"),
            H("The count for every positive size"),
            StatementSource.FromAuthor(Disp(CountFormula())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Words/zhao2024vincular")),
            Blocks(
                Paragraph(Text("The first stack is right-greedy and avoids 1-32 and 12-3. "
                    + "The count includes each permutation whose output avoids classical 231. "
                    + "With first entry one, only the identity is sortable.")),
                Paragraph(Text("For first entry b greater than one, choose a 213-avoiding order "
                    + "of the b minus one smaller entries and a cut in the ordered larger entries. "
                    + "The larger part goes immediately after b and the smaller part of that cut "
                    + "goes immediately after the largest entry below b. Both are increasing. "
                    + "There are n minus b plus one cuts, and value reflection identifies the "
                    + "choices of the smaller word with 231-avoiding permutations."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("zhao-table-four-vincular-stack-a294790"), ResolutionKind.Proved)))));
    private static Formula CountFormula()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var one = new Formula.Number(1);
        var zero = new Formula.Number(0);
        var term = new Formula.Binary(
            new Formula.Binary(n, FormulaBinaryOperator.Subtract, k),
            FormulaBinaryOperator.Multiply,
            new Formula.Apply(F.Id("catalan"), [k]));
        var sum = Seq(Sum, Underscore, Grp(k, Eq, one), Caret,
            Grp(new Formula.Binary(n, FormulaBinaryOperator.Subtract, one)), Sp, term);
        var count = new Formula.Apply(F.Id("tableFourSortingCount"), [n]);
        var equation = new Formula.Relation(count, FormulaRelationOperator.Equal,
            new Formula.Binary(one, FormulaBinaryOperator.Add, sum));
        var positive = new Formula.Relation(zero, FormulaRelationOperator.LessThan, n);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Logic(positive, FormulaLogicOperator.Implies, equation));
    }
}
