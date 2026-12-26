using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class DivisibilityObstructionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/DivisibilityObstructions";

    public DocumentDefinition Create()
    {
        Formula m = F.Id("m");
        Formula d = F.Id("d");
        Formula t = F.Id("t");
        Formula f = F.Id("f");
        Formula test = F.Id("A");
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula seen = C("rem", t, m);
        Formula hidden = C("rem", t, d);
        Formula positive = And(Lt(D(0), m), Lt(D(0), d));
        Formula divides = C("divides", d, m);
        return DocumentDefinition.Create(ScribeNode.Create(
            "One remainder determines another exactly by divisibility, and three times a nonzero square is no square.",
            H("Remainders and squares under divisibility"),
            Blocks(
                Paragraph(Text("All numbers are natural numbers. The remainder of t on division by m is written rem(t, m), and divides(d, m) says that m is a multiple of d. In the first theorem f ranges over functions from natural numbers to natural numbers. In the second A ranges over predicates of natural numbers.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("remainder-determined-iff-divides", "remainder_determined_iff_dvd", "When one remainder determines another",
                    All(Vars(m, d), If(positive, Same(Some(f, All(t, Eq(C("f", seen), hidden))), divides))),
                    "If d divides m, the function f sends r to its remainder modulo d. Conversely, 0 and m have the same remainder modulo m, so they must have the same remainder modulo d.",
                    "This is Omega.Arithmetic.phaseDecoder_iff_dvd."),
                Law("zero-remainder-testable-iff-divides", "zero_remainder_testable_iff_dvd", "When one remainder tells whether another vanishes",
                    All(Vars(m, d), If(positive, Same(Some(test, All(t, Same(C("A", seen), Eq(hidden, D(0))))), divides))),
                    "Testing only whether the remainder modulo d is zero already requires d to divide m.",
                    "This is Omega.Arithmetic.phaseResetTest_iff_dvd."),
                Law("square-not-three-times-square", "square_ne_three_mul_square", "Three times a nonzero square is not a square",
                    All(Vars(a, b), If(Ne(b, D(0)), Ne(Times(a, a), Times(D(3), Times(b, b))))),
                    "The case a = b = 0 is excluded by the hypothesis on b. With denominators cleared, the statement says that no quotient a/b has square 3.",
                    "This is Omega.Arithmetic.no_square_eq_three_mul_square."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
