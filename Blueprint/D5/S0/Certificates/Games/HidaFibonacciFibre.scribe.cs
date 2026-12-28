using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Games;

internal sealed class HidaFibonacciFibreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Certificates/Games/HidaFibonacciFibre";
    private const string SurjectivityModule = "D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/hida2026additive");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula R => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula TailBox => Seq(OpenBracket, D(0), Comma, Sp, Fraction(D(1), D(5)), CloseBracket);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The starting positions with Hida's positive Fibonacci code form a nondegenerate half-open segment.",
        H("The Fibonacci fibre of Hida's additive Euclid code"),
        Blocks(
            Paragraph(
                Text("For the Fibonacci code in Hida's §4, take the positive sequence "
                    + "1, 1, 2, 3, 5, 8, and so on. With the standard Fibonacci numbers "),
                Math(Equal(Fib(D(0)), D(0))), Text(" and "), Math(Equal(Fib(D(1)), D(1))),
                Text(", the digit sequence a at zero-based index i has "),
                Math(Equal(App("a", F.Id("i")), Fib(Add(F.Id("i"), D(1))))),
                Text(". In Lean, the digit is Nat.fib applied to the index plus one. "
                    + "A starting pair belongs to the fibre "
                    + "if it starts an infinite grouped orbit satisfying "),
                Ref(SurjectivityModule + ".Realizes"), Text(" for this a.")),
            Paragraph(
                Text("Write t for the orbit coordinate at index five. For every real t in the closed box "),
                Math(TailBox), Text(", there is a unique tail with all coordinates in that box, "),
                Math(Equal(TailEntry(D(0), F.Id("t")), F.Id("t"))),
                Text(", and the following recurrence for every natural j, with the denominator "
                    + "viewed as a real number.")),
            Paragraph(Math(Disp(TailRecurrence()))),
            Paragraph(
                Text("Put "), Math(Equal(App("u", F.Id("t")), TailEntry(D(1), F.Id("t")))),
                Text(". Inverting the first five branches gives the following starting pair.")),
            Paragraph(Math(Disp(StartingPair()))),
            Paragraph(
                Text("The endpoint parameters are the unique roots in the box of "),
                Math(Equal(FirstLevel(Alpha), Num(13))),
                Text(" and "),
                Math(Equal(SecondLevel(Beta), Num(21))),
                Text(", respectively. They satisfy "),
                Math(Seq(D(0), Sp, Lt, Sp, Alpha, Sp, Lt, Sp, Fraction(D(1), D(6)),
                    Sp, Lt, Sp, Beta, Sp, Lt, Sp, Fraction(D(1), D(5)))),
                Text(". The fibre consists of exactly the pairs obtained for t in "),
                Math(Seq(Open, Alpha, Comma, Sp, Beta, CloseBracket)), Text(".")),

            Describe.Lean(
                DescribeId.Create("hida-fibonacci-fibre-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Exact half-open segment of Fibonacci starts"),
                StatementSource.FromAuthor(Disp(FibreStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(
                        Text("The endpoint "), Math(App("p", Alpha)),
                        Text(" is excluded because its first coordinate is one. The endpoint "),
                        Math(App("p", Beta)),
                        Text(" is included and has equal positive coordinates. Its first coordinate "
                            + "is strictly smaller than that at the excluded endpoint. The affine "
                            + "combination in the formula is taken coordinatewise.")),
                    Paragraph(Text(
                        "The inverse prefix and the ordering of a realizing orbit force its "
                        + "whole tail from index five into the closed box. For a fixed t the "
                        + "tail update fixes coordinate zero and uses the displayed recurrence "
                        + "at successor coordinates. The numerator ranges from four fifths to "
                        + "six fifths and the denominator is at least eight. The update preserves "
                        + "the box and contracts the uniform distance by a factor of at most one "
                        + "quarter. Uniqueness identifies every realizing tail with this fixed point. "
                        + "For two fixed tails, successor-coordinate differences are bounded by "
                        + "one quarter of their uniform distance, so that distance equals the "
                        + "difference in their zeroth coordinates in absolute value. "
                        + "Convex combinations of fixed tails solve the same "
                        + "equations at the corresponding combined parameters, so each tail "
                        + "coordinate and the starting pair depend affinely on t.")),
                    Paragraph(
                        Text("The first tail successor is positive and at most three twentieths. "
                            + "The inverse prefix satisfies the required initial ordering exactly when "),
                        Math(Less(Num(13), FirstLevel(F.Id("t")))),
                        Text(" and "),
                        Math(LessEqual(SecondLevel(F.Id("t")), Num(21))),
                        Text(". Both affine expressions in t are strictly increasing because "
                            + "the absolute slope of u is at most one. The strict first bound "
                            + "enforces that the first coordinate is below one. The weak second "
                            + "bound permits equality of the two starting coordinates.")),
                    Paragraph(Text(
                        "For every parameter between the roots with the stated endpoint "
                        + "convention, the inverse prefix joins the fixed tail with positive, "
                        + "strictly decreasing remainders. The tail bounds and Fibonacci growth "
                        + "give the strict decrease after the first tail successor. The recurrence "
                        + "and remainder bounds recover the prescribed integer ceiling at every "
                        + "step, so the reconstructed orbit realizes the entire code. Affine "
                        + "interpolation of the starting pair now gives exactly the segment in "
                        + "the formula."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hida-2026-additive-euclid-fibonacci-fibre"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(SurjectivityModule))]));

    private static Formula TailRecurrence()
    {
        var t = F.Id("t");
        var j = F.Id("j");
        var numerator = Add(Sub(D(1), TailEntry(j, t)), TailEntry(Add(j, D(2)), t));
        return Equal(TailEntry(Add(j, D(1)), t), Fraction(numerator, Fib(Add(j, D(6)))));
    }

    private static Formula StartingPair()
    {
        var t = F.Id("t");
        var u = App("u", t);
        var first = Add(Sub(Num(14), Mul(Num(90), t)), Mul(Num(17), u));
        var second = Sub(Sub(Mul(Num(53), t), D(7)), Mul(Num(10), u));
        return Equal(App("p", t), Pair(first, second));
    }

    private static Formula FirstLevel(Formula t) => Sub(Mul(Num(90), t), Mul(Num(17), App("u", t)));
    private static Formula SecondLevel(Formula t) => Sub(Mul(Num(143), t), Mul(Num(27), App("u", t)));

    private static Formula FibreStatement()
    {
        var q = F.Id("q");
        var r = F.Id("r");
        var initialPair = Pair(App("x", D(0)), App("x", D(1)));
        var realizes = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            new Formula.TypeArrow(N, R), And(App("Realizes", F.Id("a"), F.Id("x")), Equal(initialPair, q)));

        var interpolated = Add(Mul(Paren(Sub(D(1), r)), App("p", Alpha)), Mul(r, App("p", Beta)));
        var unitInterval = Seq(Open, D(0), Comma, Sp, D(1), CloseBracket);
        var onSegment = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("r"), R,
            And(new Formula.Relation(r, FormulaRelationOperator.MemberOf, unitInterval), Equal(q, interpolated)));

        var plane = Seq(R, Sp, Times, Sp, R);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("q"), plane,
            new Formula.Logic(Paren(realizes), FormulaLogicOperator.Iff, Paren(onSegment)));
    }

    private static Formula App(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula Fib(Formula index) => new Formula.Subscript(F.Id("F"), index);
    private static Formula TailEntry(Formula index, Formula t) =>
        new Formula.Apply(new Formula.Subscript(F.Id("z"), index), [t]);
    private static Formula Fraction(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Pair(Formula a, Formula b) => Paren(Seq(a, Comma, Sp, b));
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula LessEqual(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.And, Paren(b));
}
