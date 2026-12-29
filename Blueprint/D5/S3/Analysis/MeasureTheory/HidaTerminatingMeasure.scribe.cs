using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.MeasureTheory;

internal sealed class HidaTerminatingMeasureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/hida2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The terminating starts with at least one irrational coordinate form a Lebesgue null set.",
        H("Lebesgue measure of the terminating positions in additive Euclid"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hida-grouped-step"),
                DeclarationHandle.Create(Prefix + "groupedStep"),
                H("The grouped step"),
                StatementSource.FromAuthor(Disp(GroupedStep())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Hida's real game starts at a pair with 0 ≤ y ≤ x < 1 and uses remainders modulo one. "
                        + "For y > 0, let a be the integer ceiling of (1 − x)/y. After unwrapped "
                        + "moves with total multiplier s < a, the position is (x + sy, y). The next "
                        + "legal multiplier ranges from 1 to a − s. A smaller choice increases s "
                        + "and leaves the new first coordinate below 1. The choice a − s brings "
                        + "the cumulative multiplier to a. Reduction modulo one then subtracts "
                        + "exactly one, since 0 ≤ x + ay − 1 < y < 1. Sorting gives (y, x + ay − 1).")),
                    Paragraph(Text(
                        "Every play that continues while a move is available therefore reaches that grouped "
                        + "position within a moves. If the grouped orbit reaches the terminal edge, all plays "
                        + "terminate. If it never reaches the edge, choosing the wrapping move at every turn "
                        + "gives an infinite legal play. The argument is the grouped recurrence in "
                        + "the proof of Theorem 3, pp. 14–15. The displayed Lean function extends "
                        + "this rule to all real pairs and fixes every pair with y = 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-irrational-terminating-set"),
                DeclarationHandle.Create(Prefix + "irrationalTerminatingPositions"),
                H("The set in the measure question"),
                StatementSource.FromAuthor(Disp(TargetSet())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Here T denotes groupedStep, and its parenthesized exponent counts iterations. "
                    + "Lean defines E by finite arrival at the terminal edge from positionDomain. "
                    + "The grouped recurrence identifies this set with Hida's all-play termination set. "
                    + "The index includes zero, so E contains initially terminal points. "
                    + "The set A removes the image of the rational plane in the real plane, "
                    + "excluding exactly pairs with both coordinates rational. "
                    + "In particular, terminal points (x, 0) with irrational x in the initial domain remain."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-positive-measure-question"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Hida's measure question"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"), Question()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Section 4, p. 19 asks, “Is the set "),
                    Math(Seq(F.Id("E"), Setminus, RationalPlane())), Text(
                        " measurable and of positive measure?” Here μ is the product of the Borel "
                        + "Lebesgue measures on the real line, and μc is its completion. "
                        + "Null measurability for μ is precisely measurability in that completion."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-zero-measure-answer"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Measurable with measure zero"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Each orbit that reaches the terminal edge supplies a finite word of positive ceiling "
                        + "digits up to the first position with second coordinate zero. "
                        + "The empty word has second-coordinate coefficients "
                        + "(0, 1, 0). Prepending k changes (u, v, c) to (v, u + kv, c − v), preserving "
                        + "u ≥ 0 and v > 0. The resulting second coordinate is ux + vy + c. Each "
                        + "terminating start therefore lies on the zero set of its word's affine function.")),
                    Paragraph(Text(
                        "There are countably many finite words. Each corresponding line is closed. "
                        + "Since v > 0, each vertical section consists of the single point "
                        + "y = −(ux + c)/v and has one-dimensional measure zero. The product measure "
                        + "of each line is zero, so their countable union is a null cover of E. "
                        + "Its subset A is therefore Lebesgue measurable with measure zero, giving "),
                        Math(And(Measurable(), Equal(CompletedVolume(), D(0)))),
                        Text(". The nullity refutes the positive-measure conjunct of the question."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hida-2026-additive-euclid-terminating-measure"),
                    ResolutionKind.Refuted)))));

    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula RationalPlane() => new Formula.Power(Seq(Mathbb, Grp(F.Id("Q"))), D(2));
    private static Formula Point() => Parenthesized(Seq(F.Id("x"), Comma, Sp, F.Id("y")));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));

    private static Formula GroupedStep()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var digit = Call("ceil", new Formula.Fraction(new Formula.Binary(D(1),
            FormulaBinaryOperator.Subtract, x), y));
        var remainder = new Formula.Binary(new Formula.Binary(x, FormulaBinaryOperator.Add,
            new Formula.Binary(digit, FormulaBinaryOperator.Multiply, y)),
            FormulaBinaryOperator.Subtract, D(1));
        var branch = Parenthesized(Seq(y, Comma, Sp, remainder));
        var step = Equal(Call("T", Point()), Call("if", Equal(y, D(0)), Point(), branch));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("x"), Reals(),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("y"), Reals(), step));
    }

    private static Formula TargetSet()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var n = F.Id("n");
        var domain = And(Le(D(0), y), And(Le(y, x), Lt(x, D(1))));
        var iterate = new Formula.Apply(new Formula.Power(F.Id("T"), Parenthesized(n)), [Point()]);
        var terminal = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("n"),
            Naturals(), Equal(new Formula.Subscript(Parenthesized(iterate), D(2)), D(0)));
        var orbitSet = Seq(OpenBrace, Point(), Sp, Mid, Sp, And(domain, terminal), CloseBrace);
        return Equal(F.Id("A"), Seq(orbitSet, Sp, Setminus, Sp, RationalPlane()));
    }

    private static Formula Measurable() => Call("NullMeasurableSet", F.Id("A"), Mu);
    private static Formula CompletedVolume() =>
        new Formula.Apply(new Formula.Subscript(Mu, F.Id("c")), [F.Id("A")]);
    private static Formula Question() => And(Measurable(), Lt(D(0), CompletedVolume()));
}
