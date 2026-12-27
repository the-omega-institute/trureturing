using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions;

internal sealed class RationalExpansionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/RationalExpansion";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula z = F.Id("z");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        Formula d = F.Id("d");
        Formula part = C("fract", x);
        Formula whole = C("floor", x);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The convergent list of a finite ratio: its recursion, exact members and length bounds.",
            H("The continued fraction of a finite ratio"),
            Blocks(
                Paragraph(Text("The letters x, y and z stand for exact finite ratios of any sign with positive denominators. They are compared by value, and they need not be in lowest terms. The list coefficients(x) starts with floor(x) and goes on with the quotients of the Euclidean algorithm. The list convergents(x) is computed from the back: it consists of floor(x) and, if x is no integer, of the numbers floor(x) + 1/z for the convergents z of the reciprocal of the fractional part.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("convergent-recursion", "convergent_recursion", "The recursion of the convergent list",
                    All(x, And(Eq(Plus(whole, part), x), Le(D(0), part), Lt(part, D(1)),
                        If(Eq(part, D(0)), Eq(C("convergents", x), C("list", whole))),
                        If(new Formula.Relation(part, FormulaRelationOperator.NotEqual, D(0)), Eq(C("convergents", x), C("cons", whole, C("map", C("step", whole), C("convergents", Pow(part, Neg(D(1)))))))))),
                    "Here floor(x) is an integer, list(c) has the single entry c, cons puts a first entry in front of a list, and step(c) sends z to c + 1/z.",
                    "These are Omega.Arithmetic.ContinuedFraction.floor_add_fract, fract_bounds and convergents_recursion."),
                Law("coefficients-determine-ratio", "coefficients_determine_ratio", "The coefficients belong to the value",
                    And(All(Vars(x, y), Same(Eq(C("coefficients", x), C("coefficients", y)), Eq(x, y))),
                        All(x, Eq(C("convergent", C("coefficients", x)), x))),
                    "The convergent of a list is the ratio of its last numerator and denominator in the recurrence of Euler and Wallis.",
                    "These are Omega.Arithmetic.ContinuedFraction.coefficients_eq_iff and convergent_coefficients."),
                Law("convergent-list-members", "mem_convergents_iff", "The members are the Euler-Wallis convergents",
                    All(Vars(x, z), Same(C("mem", z, C("convergents", x)), Some(s, And(new Formula.Relation(s, FormulaRelationOperator.NotEqual, C("list")), Some(t, Eq(C("append", s, t), C("coefficients", x))),
                        Eq(C("num", z), C("numerator", s)), Eq(C("den", z), C("denominator", s)))))),
                    "The list s runs through the nonempty prefixes of the coefficients of x. Its last numerator and denominator are numerator(s) and denominator(s). The ratio z has exactly this numerator and denominator, not only the same value.",
                    "This is Omega.Arithmetic.ContinuedFraction.mem_convergents_iff."),
                Law("convergent-length-bounds", "convergent_length_bounds", "The length of the convergent list",
                    All(Vars(x, d), If(Eq(d, C("reducedDen", x)), And(Le(C("length", C("convergents", x)), Plus(Times(D(2), C("floorLog", d)), D(1))),
                        Le(C("F", Plus(C("length", C("convergents", x)), D(1))), d)))),
                    "Here d is the denominator of x in lowest terms, floorLog(d) is the logarithm of d to base 2, rounded down, and F is the Fibonacci sequence with F(0) = 0 and F(1) = 1.",
                    "These are Omega.Arithmetic.ContinuedFraction.length_convergents_le_log and fibonacci_length_convergents_le."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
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
