using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class HKPOpenProblem3Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ProjectiveGeometry/huczynskaklawuhnpaterson2025intersection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mean non-hitting index has asymptotic constant 2/e under both uniform sampling laws in Open problem 3.",
        H("The mean number of external lines in a finite projective plane"),
        Blocks(
            Definition("pointMean", "Uniform projective point sets",
                "For a finite field K of order q, choose uniformly among all unordered sets of q+1 distinct points of PG(2,K). The rational mean counts projective lines disjoint from the sample. Points and line coefficients are nonzero triples up to scale, and incidence is the vanishing of the dot product."),
            Definition("functionMean", "Uniform functions with the projective point at infinity",
                "For a finite field K, choose uniformly among all functions f from K to K. The sample consists of the points [x:f(x):1] for x in K and the common point [0:1:0]. The rational mean counts projective lines disjoint from this sample."),
            Describe.Lean(DescribeId.Create("hkp-open-problem-three-exact-means"),
                DeclarationHandle.Create(Prefix + "exactMeans"), H("Exact means for every finite field"),
                StatementSource.FromAuthor(Disp(ExactMeans())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write q for the order of K and N for q²+q+1. By linearity of expectation, sum the avoidance probability over the lines. Each line contains q+1 points, so the point-set probability is the ratio of the two subset counts.")),
                    Paragraph(Text("Every line containing [0:1:0] meets the function sample. All other lines correspond bijectively to the q² slope–intercept pairs (a,b). For each pair, avoiding the line forbids only the value ax+b at input x. The uniform function law factors as the product of the uniform laws at individual inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hkp-open-problem-three-result"),
                DeclarationHandle.Create(Prefix + "openProblem3"), H("Both normalized means converge to 2/e"),
                StatementSource.FromAuthor(Disp(LimitResult())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Open problem 3 in §5, p. 34, asks for the constant in the mean non-hitting index relative to q(q−1)/2 for random point sets and for the sets S_f arising from functions. The paper constructs S_f in the prose on p. 2. Definition 1.1 defines the function index v₀(f), and Theorem 1.5 identifies it with the projective index u₀(S_f).")),
                    Paragraph(Text("Here K is a family of finite fields indexed by I. The hypothesis says their orders tend to infinity along the filter l. Every prime power occurs as a finite field order. The means in the displayed limits are cast from the rationals to the reals.")),
                    Paragraph(Text("For sampling without replacement, express the subset-count ratio as the product of (q²−i)/(q²+q+1−i) for i from 0 to q. Each factor lies between 1−1/(q−1) and 1−1/(q+1). The two resulting powers tend to exp(−1), as does the function avoidance factor (1−1/q)^q. The normalized counts of eligible lines both tend to 2."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("huczynska-klawuhn-paterson-2025-open-problem-3"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("hkp-open-problem-three-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Apply(Formula fn, params Formula[] args) => new Formula.Apply(fn, [.. args]);
    private static Formula P(Formula body) => Seq(Left, Open, body, Right, Close);
    private static Formula Typed(Formula term, Formula type) => Seq(term, Sp, Colon, Sp, type);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, P(Typed(V(name), type)), Comma, Sp, body);
    private static Formula Let(string name, Formula value, Formula body) =>
        Seq(Operatorname, Grp(V("let")), Sp, V(name), Sp, Colon, Eq, Sp, value, Comma, Sp, body);
    private static Formula Instance(Formula body) => Seq(OpenBracket, body, CloseBracket, Sp);
    private static Formula OverField(Formula k, Formula body) =>
        Seq(Instance(Call("Field", k)), Instance(Call("Fintype", k)), body);
    private static Formula Arrow(Formula from, Formula to) => new Formula.TypeArrow(from, to);
    private static Formula Fn(string name, Formula body) => P(Seq(V(name), Sp, Mapsto, Sp, body));
    private static Formula Card(Formula k) => Call("card", k);
    private static Formula Rat(Formula term) => Call("toRat", term);
    private static Formula Real(Formula term) => Call("toReal", term);
    private static Formula Div(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula Pow(Formula x, Formula y) => new Formula.Power(x, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Eqn(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Imp(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Tend(Formula f, Formula l, Formula m) => Call("Tendsto", f, l, m);

    private static Formula ExactMeans()
    {
        Formula k = V("K"), q = V("q"), n = V("N");
        Formula size = Add(q, D(1));
        Formula ratio = Div(Rat(Call("choose", Pow(q, D(2)), size)), Rat(Call("choose", n, size)));
        Formula point = Eqn(Call("pointMean", k), Mul(Rat(n), ratio));
        Formula function = Eqn(Call("functionMean", k),
            Mul(Pow(Rat(q), D(2)), Pow(P(Sub(D(1), Div(D(1), Rat(q)))), q)));
        return All("K", V("Type"), OverField(k,
            Let("q", Card(k), Let("N", Add(Add(Pow(q, D(2)), q), D(1)), And(P(point), P(function))))));
    }

    private static Formula LimitResult()
    {
        Formula l = V("l"), i = V("i"), k = Apply(V("K"), i), q = Real(Card(k));
        Formula normalization = Div(Mul(q, P(Sub(q, D(1)))), D(2));
        Formula target = Call("nhds", Div(D(2), Call("exp", D(1))));
        Formula point = Tend(Fn("i", Div(Real(Call("pointMean", k)), normalization)), l, target);
        Formula function = Tend(Fn("i", Div(Real(Call("functionMean", k)), normalization)), l, target);
        return All("I", V("Type"), All("l", Call("Filter", V("I")), All("K", Arrow(V("I"), V("Type")),
            Seq(Instance(All("i", V("I"), Call("Field", k))),
                Instance(All("i", V("I"), Call("Fintype", k))),
                Imp(Tend(Fn("i", Card(k)), l, V("atTop")), P(And(point, function)))))));
    }
}
