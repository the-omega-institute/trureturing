using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class KovalyovOddBernoulliDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analysis/KovalyovOddBernoulli.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/kovalyov2026exponentialfield");

    private static readonly Formula Field = F.Id("F");
    private static readonly Formula Exponential = F.Id("e");
    private static readonly Formula Degree = F.Id("n");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula Y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single odd Taylor lower bound implies the corresponding generalized Bernoulli inequality.",
        H("Odd-degree Bernoulli bounds in ordered exponential fields"),
        Blocks(
            Node("question_5_4", "The odd-degree bound and its equality case", TheoremStatement(),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let F be a field with a compatible linear order and let e satisfy the four exponential field axioms. " +
                        "The universal Taylor lower bound is taken at the single odd degree n. The inequalities on x " +
                        "and y make 1+x positive and y minus the image of n positive. The power in the question is " +
                        "the exponential of y times the logarithm of 1+x. " +
                        "Put z = log(1+x) and w = y−n. Dividing the binomial sum by the positive factor (1+x) to the " +
                        "n-th power gives a rising-factorial sum. Subtract it from the Taylor polynomial E_n(wz) to obtain the gap")),
                    Paragraph(Math(Disp(NormalizedGap()))),
                    Paragraph(Text(
                        "Over the reals, gapCoeff_deriv extracts the coefficient recurrence from the derivative " +
                        "identity in the proof of Kovalyov's Lemma 3.24, with y = n+1+w at degree n+1. For odd n and " +
                        "x different from zero, the repository proof strengthens Kovalyov's real comparison by proving " +
                        "strict positivity for the coefficients of w in degrees 1 through n. For a finite logarithm " +
                        "with nonzero standard part, standard-part transfer gives strictness in the ordered " +
                        "exponential field. Infinite logarithms are handled by coefficient estimates. The negative " +
                        "infinite branch uses the degree-n Taylor lower bound together with the exponential law.")),
                    Paragraph(
                        Text("For each j from 1 through n, the formal coefficient of w to the j-th power in the gap " +
                            "has zero z-coefficients through degree n. Its degree-n+1 coefficient is "),
                        Math(LeadingCoefficient()),
                        Text(". Here the overline denotes the rising factorial. At a nonzero infinitesimal z, " +
                            "the degree-n lower bound controls the error in replacing the actual exponential with " +
                            "its formal truncation. The actual gap coefficient divided by z to the even power n+1 " +
                            "has that positive standard part.")),
                    Paragraph(Text(
                        "At x=0 both sides are one. For each fixed odd n the inequality gives the paper's conclusion " +
                        "in every model of its finite fragment, which contains the degree-n axiom. " +
                        "First-order completeness gives the provability assertion of Question 5.4. " +
                        "The equality characterization is a strengthening of the paper's inequality."))),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kovalyov-2026-question-5-4-odd-bernoulli"), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, Formula formula,
        DescribeRole role, AssessedProvenance provenance, BlockSequence commentary,
        OpenProblemResolutionClaim resolution) =>
        Describe.Lean(DescribeId.Create("kovalyov-odd-bernoulli-" + name.Replace(".", "-").Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name.Split('.')[^1]), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, commentary, role, openProblemResolutionClaim: resolution);

    private static Formula TheoremStatement()
    {
        var u = F.Id("u");
        var left = Call("truncBinom", Degree, Y, X);
        var right = ExpAt(Multiply(Y, LogAt(Add(D(1), X))));
        var lower = All("u", Field, AtMost(Call("truncExp", Degree, u), ExpAt(u)));
        return ForExponential(All("n", Naturals(),
            ImpliesTo(Call("Odd", Degree), ImpliesTo(Parenthesized(lower),
                All("x", Field, All("y", Field, ImpliesTo(Less(Seq(Minus, D(1)), X),
                    ImpliesTo(Less(Cast(Degree), Y), And(AtMost(left, right),
                        Parenthesized(new Formula.Logic(Equal(left, right),
                            FormulaLogicOperator.Iff, Equal(X, D(0)))))))))))));
    }

    private static Formula ForExponential(Formula body) =>
        All("F", Word("Type"), Seq(Instance("Field"), Instance("LinearOrder"),
            Instance("IsStrictOrderedRing"), All("e", Call("FieldExponential", Field), body)));

    private static Formula Instance(string name) => Seq(OpenBracket, Call(name, Field), CloseBracket, Sp);

    private static Formula NormalizedGap()
    {
        var z = F.Id("z");
        var w = F.Id("w");
        var k = F.Id("k");
        var t = Subtract(D(1), ExpAt(Seq(Minus, z)));
        var summand = Multiply(new Formula.Fraction(RisingFactorial(w, k), Seq(k, Bang)),
            new Formula.Power(Parenthesized(t), k));
        var sum = Seq(Sum, Underscore, Grp(k, Eq, D(0)), Caret, Grp(Degree), Sp, summand);
        return Subtract(Apply(new Formula.Subscript(F.Id("E"), Degree), Multiply(w, z)), sum);
    }

    private static Formula LeadingCoefficient()
    {
        var w = F.Id("w");
        var next = Add(Degree, D(1));
        return new Formula.Fraction(
            Seq(OpenBracket, new Formula.Power(w, F.Id("j")), CloseBracket, RisingFactorial(w, next)),
            Seq(Parenthesized(next), Bang));
    }

    private static Formula RisingFactorial(Formula value, Formula index) =>
        new Formula.Power(Parenthesized(value), Seq(Overline, Grp(index)));

    private static Formula ExpAt(Formula argument) => Apply(Seq(Exponential, Dot, Word("exp")), argument);
    private static Formula LogAt(Formula argument) => Apply(Seq(Exponential, Dot, Word("log")), argument);
    private static Formula Call(string name, params Formula[] args) => Apply(Word(name), args);
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Word(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Field));
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula All(string name, Formula type, Formula body) =>
        Quantify(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Quantify(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula ImpliesTo(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
