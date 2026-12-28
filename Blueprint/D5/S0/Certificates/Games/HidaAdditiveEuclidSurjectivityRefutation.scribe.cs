using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Games;

internal sealed class HidaAdditiveEuclidSurjectivityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/hida2026additive");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula R => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Z => new Formula.Integers();

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The constant one sequence cannot occur as the infinite digit sequence of Hida's additive Euclid game.",
        H("Hida's additive Euclid digit sequences"),
        Blocks(
            Paragraph(
                Text("The ordinary Gauss step recovers its digit by taking a floor, as in "),
                Ref("D5/S1/Depth/ContinuedFractions/GaussInverseStep.gauss_inverse_step_recovers_quotient"),
                Text(". Hida's grouped move uses a ceiling allowance and requires each new remainder to stay positive for play to continue indefinitely.")),
            Describe.Lean(
                DescribeId.Create("hida-additive-euclid-realizes"),
                DeclarationHandle.Create(Module + ".Realizes"),
                H("Realizing a digit sequence"),
                StatementSource.FromAuthor(Disp(RealizesDefinition())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Index zero here corresponds to index one in the paper. The initial coordinates "
                    + "may be equal. At each move the player uses a positive integer part of the "
                    + "remaining allowance. When the allowance reaches zero, the coordinates switch. "
                    + "The grouped step leaves a remainder smaller than the preceding second "
                    + "coordinate. A zero remainder ends play, so an infinite orbit requires every "
                    + "remainder to be positive. The recurrence uses the digit as a real number "
                    + "and the ceiling gives the same digit as an integer."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-additive-euclid-surjectivity-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The proposed surjectivity"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"), Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section 4, p. 19 asks whether every weakly increasing infinite sequence "
                    + "of positive integers is the code of a position outside E. "
                    + "The existential witness is an orbit satisfying Realizes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-additive-euclid-surjectivity-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("The constant one code is impossible"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The constant one sequence is positive and weakly increasing. Suppose it has "
                    + "a realizing orbit. The initial order and the strict decreases bound every "
                    + "coordinate above by the first. With digit one, the recurrence subtracts "
                    + "one minus the current first coordinate from the current second coordinate. "
                    + "Each drop is therefore at least one minus the initial first coordinate, "
                    + "a fixed positive amount. After n steps the remainder is at most the initial "
                    + "second coordinate minus n times that amount. Choose n larger than the "
                    + "initial second coordinate divided by the fixed drop. The bound is then "
                    + "negative, contradicting positivity."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hida-2026-additive-euclid-surjectivity"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var a = F.Id("a");
        var x = F.Id("x");
        var i = F.Id("i");
        var j = F.Id("j");

        var positive = All("i", N, Less(D(0), App(a, i)));
        var ordered = All("i", N, All("j", N,
            Implies(LessEqual(i, j), LessEqual(App(a, i), App(a, j)))));
        var orbit = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            new Formula.TypeArrow(N, R), App(F.Id("Realizes"), a, x));

        return All("a", new Formula.TypeArrow(N, N), Implies(positive, Implies(ordered, orbit)));
    }

    private static Formula RealizesDefinition()
    {
        var a = F.Id("a");
        var x = F.Id("x");
        var i = F.Id("i");
        var first = App(x, D(0));
        var second = App(x, D(1));
        var current = App(x, i);
        var next = App(x, Add(i, D(1)));
        var remainder = App(x, Add(i, D(2)));
        var digit = App(a, i);
        var recurrence = Equal(remainder,
            Sub(Add(current, Multiply(Cast(digit, R), next)), D(1)));
        var ceiling = Equal(
            App(Seq(Operatorname, Grp(F.Id("Int")), Dot, Operatorname, Grp(F.Id("ceil"))),
                new Formula.Fraction(Sub(D(1), current), next)),
            Cast(digit, Z));
        var steps = All("i", N, And(Less(D(0), remainder),
            And(Less(remainder, next), And(recurrence, ceiling))));
        var orbit = And(Less(D(0), second),
            And(LessEqual(second, first), And(Less(first, D(1)), steps)));

        return All("a", new Formula.TypeArrow(N, N), All("x", new Formula.TypeArrow(N, R),
            new Formula.Logic(App(F.Id("Realizes"), a, x), FormulaLogicOperator.Iff,
                Parenthesized(orbit))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Cast(Formula value, Formula type) =>
        Parenthesized(Seq(value, Colon, type));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula LessEqual(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
}
