using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Games;

internal sealed class HidaAdditiveEuclidInjectivityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Certificates/Games/HidaAdditiveEuclidInjectivityRefutation";
    private const string SurjectivityModule = "D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/hida2026additive");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula R => Seq(Mathbb, Grp(F.Id("R")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two distinct real positions yield the same infinite additive Euclid code of successive powers of four.",
        H("Injectivity of Hida's infinite additive Euclid code"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hida-additive-euclid-injectivity-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The proposed injectivity"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("claim"), Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(
                        Text("Section 4, p. 19 asks, “Is this correspondence one-to-one?” "
                            + "The claim expresses injectivity on positions outside E, using indices "
                            + "that start at zero. The two initial coordinates may be equal within each pair. "
                            + "The proposed conclusion is equality of the ordered initial pairs. "
                            + "Both orbits satisfy "),
                        Ref(SurjectivityModule + ".Realizes"), Text(" for the same code.")),
                    Paragraph(Text(
                        "The proof of Hida's Theorem 3 groups legal moves into transitions. "
                        + "Every play reaches the next pair after finitely many moves. "
                        + "A positive strictly smaller remainder at each step gives an infinite orbit. "
                        + "The recurrence casts each digit to a real number. The integer ceiling "
                        + "is compared with the digit cast to an integer."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hida-additive-euclid-injectivity-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Distinct positions with the same code"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the digit at index i to be four to the power i plus one (with i plus one "
                        + "as the exponent). Fix a first coordinate b between three eighths and one "
                        + "half. On sequences valued in the closed interval from zero to one half, "
                        + "set coordinate zero to b and set coordinate i plus one to one minus "
                        + "the old coordinate i plus the old coordinate i plus two, all divided "
                        + "by the digit at i. This is a self-map of the complete space with the "
                        + "uniform distance, and its contraction constant is at most one half.")),
                    Paragraph(Text(
                        "At a fixed point, the digit times the next coordinate lies between "
                        + "one half and three halves. Successive digits grow by a factor of four, "
                        + "so each remainder is positive and strictly smaller than its predecessor. "
                        + "The first step has second coordinate at most three eighths. "
                        + "Rearranging the affine recurrence and using the strict bounds recovers "
                        + "the prescribed ceiling at every index. Choosing b equal to three eighths "
                        + "and one half gives distinct first coordinates and hence distinct pairs."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hida-2026-additive-euclid-injectivity"),
                    ResolutionKind.Refuted))),
        [DocumentEdge.Dependency.Create(GidRef.Create(SurjectivityModule))]));

    private static Formula ClaimBody()
    {
        var a = F.Id("a");
        var x = F.Id("x");
        var y = F.Id("y");
        var i = F.Id("i");
        var j = F.Id("j");

        var positive = All("i", N, Less(D(0), App(a, i)));
        var ordered = All("i", N, All("j", N,
            Implies(LessEqual(i, j), LessEqual(App(a, i), App(a, j)))));
        var equality = Equal(Pair(App(x, D(0)), App(x, D(1))), Pair(App(y, D(0)), App(y, D(1))));
        var realizes = F.Id("Realizes");
        var sameCode = Implies(App(realizes, a, x), Implies(App(realizes, a, y), equality));
        var sequences = new Formula.TypeArrow(N, R);
        var injective = All("x", sequences, All("y", sequences, sameCode));

        return All("a", new Formula.TypeArrow(N, N), Implies(positive, Implies(ordered, injective)));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Pair(Formula a, Formula b) => Parenthesized(Seq(a, Comma, Sp, b));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula LessEqual(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
}
