using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoTonedTilings;

internal sealed class TwoTonedRunsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TwoTonedTilings/Runs.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/davissimay2020twotonedtilings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The second difference for individual maximal runs in compositions.",
        H("Maximal runs in compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-toned-run-count"),
                DeclarationHandle.Create(Owner + "R"),
                H("Marked maximal runs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A composition is an ordered list of positive parts of total n. "
                    + "A run is a marked start of exactly l adjacent copies of k with no equal part "
                    + "immediately before or after it. Each qualifying start contributes once."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-toned-run-difference"),
                DeclarationHandle.Create(Owner + "conjecture_3_44"),
                H("Davis and Simay’s second difference"), StatementSource.FromAuthor(RunFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n and positive k and l, take all three residual "
                        + "weights in the integers. The count A at a nonnegative weight is the number "
                        + "of one-red-square tilings with that many white cells. It is zero at negative weights.")),
                    Paragraph(Text("Cut out the marked block to obtain two ordered gaps. These gaps "
                        + "also describe the white tiles on either side of the unique red square. "
                        + "Each extension event is equivalent to a mark of length l+1 and their "
                        + "intersection to a mark of length l+2. Inclusion–exclusion gives the formula. "
                        + "The cut allows empty gaps and the mark distinguishes repeated occurrences."))),
                DescribeRole.Theorem))));

    private static Formula RunFormula()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var l = F.Id("l");
        var m = Sub(n, Mul(k, l));
        var second = Sub(n, Mul(k, Add(l, D(1))));
        var third = Sub(n, Mul(k, Add(l, D(2))));
        var law = Equal(Call("R", n, k, l), Add(Sub(Call("A", m), Mul(D(2), Call("A", second))),
            Call("A", third)));
        return Disp(All("n", All("k", All("l", Implies(Positive(k), Implies(Positive(l), law))))));
    }

    private static Formula All(string id, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(id),
            Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula Positive(Formula x) => new Formula.Relation(D(0), FormulaRelationOperator.LessThan, x);
    private static Formula Implies(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) =>
        new Formula.Binary(x, FormulaBinaryOperator.Multiply, Seq(Open, y, Close));
}
