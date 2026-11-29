using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Patterns;

internal sealed class BarkerBinaryGramIncreasingRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/hardin2010a181270");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Barker's recurrence for strictly increasing binary rows and Gram rows.",
        H("The OEIS A181270 increasing binary Gram-row recurrence"),
        Blocks(
            Node("a181270-count", "The literal matrix count", CountFormula(),
                "R. H. Hardin's OEIS A181270 entry (Oct 10 2010) defines the count in its "
                    + "NAME field. A function from Fin n to Bool × Bool lists the n columns of one binary "
                    + "2-by-n matrix, with false representing zero. List.Lex compares the input "
                    + "rows in column order. The dot product uses conjunction to multiply bits "
                    + "and XOR to add them. For rows x and y the Gram triple is "
                    + "(p,q,r) = (x·x,x·y,y·y). Its Gram rows (p,q) and (q,r) are compared "
                    + "with the same strict lexicographic order. The filter counts each "
                    + "matrix once.",
                "a181270", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("barker-recurrence", "The recurrence at every width at least five",
                RecurrenceFormula(),
                "Colin Barker's FORMULA conjecture (Mar 27 2018) states the recurrence for n > 4. "
                    + "The increasing Gram comparison accepts exactly 001, 010 and 011. The "
                    + "eight-character expansion of its indicator has coefficients 3 when the "
                    + "last two mask bits vanish and −1 otherwise, before division by eight. "
                    + "For fixed mask (a,b,c), equal columns have total weight U = 1 + "
                    + "(−1)^(a+b+c), the first unequal column 01 has weight V = (−1)^c, "
                    + "and unrestricted columns have total weight W = U + (−1)^a + (−1)^c. "
                    + "The geometric convolution comes from choosing the first unequal column. "
                    + "The (2,0) and (0,2) convolutions cancel with opposite coefficients. "
                    + "For n ≥ 2 the remaining terms yield 16a(n) = 3·4^n − 3·2^n − (−2)^n. "
                    + "This is 16 times Václav Kotěšovec's empirical FORMULA (Nov 27 2012), "
                    + "3·4^(n−2) − (3 + (−1)^n)·2^(n−4), for the same widths. "
                    + "Each power satisfies Barker's recurrence, and at n ≥ 5 all four "
                    + "indices are at least two. The negative summand is moved to the left.",
                "result", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a181270-barker-binary-gram-increasing-recurrence"),
                    ResolutionKind.Proved)),
            Node("width-four-residual", "The discrepancy at width four",
                Disp(Equal(Add(Count(D(4)), Multiply(D(1, 6), Count(D(1)))),
                    Add(Add(Multiply(D(4), Count(D(3))), Multiply(D(4), Count(D(2)))), D(8)))),
                "The same convolution gives a(1) = 1. The closed formula gives the counts "
                    + "at widths two through four. Substitution gives the positive residual eight.",
                "width_four_residual", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(
        string id, string title, Formula formula, string prose, string declaration,
        DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula CountFormula()
    {
        var n = F.Id("n");
        var m = F.Id("m");
        var columns = Seq(Call("Fin", n), Sp, To, Sp, F.Id("Bool"), Sp, Times, Sp, F.Id("Bool"));
        var predicate = new Formula.Logic(Call("rowsIncreasing", m), FormulaLogicOperator.And,
            Call("gramIncreasing", Call("gram", m)));
        var matrices = Seq(OpenBrace, m, Sp, Colon, Sp, columns, Sp, Mid, Sp, predicate, CloseBrace);
        return Disp(AllWidths(Equal(Count(n), Call("card", matrices))));
    }

    private static Formula RecurrenceFormula()
    {
        var n = F.Id("n");
        var premise = new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, n);
        var left = Add(Count(n), Multiply(D(1, 6), Count(Subtract(n, D(3)))));
        var right = Add(Multiply(D(4), Count(Subtract(n, D(1)))),
            Multiply(D(4), Count(Subtract(n, D(2)))));
        return Disp(AllWidths(new Formula.Logic(premise, FormulaLogicOperator.Implies,
            Equal(left, right))));
    }

    private static Formula AllWidths(Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"), body);
    private static Formula Count(Formula width) => Call("a181270", width);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Add(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
}
