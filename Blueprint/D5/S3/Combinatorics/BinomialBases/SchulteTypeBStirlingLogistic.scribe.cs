using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinomialBases;

internal sealed class SchulteTypeBStirlingLogisticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.";
    private const string ProblemSlug = "oeis-a198631-schulte-type-b-stirling-logistic";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/schulte2024a198631");
    private const string Quotation = "Conjecture: r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) * (-1)^k / (k+1) where r(n) = a(n) / A006519(n+1) = (n!) * ([x^n] (2 / (1 + exp(-x)))), for n >= 0. - _Werner Schulte_, Feb 16 2024";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The logistic equation has a unique rational formal power series solution. The type-B Stirling transform of the signed weights (-1)^k d_k/(k+1), where d_0 = 1 and d_k = (2k-1)!! for k >= 1, gives its doubled exponential coefficients, whose reduced numerators and denominators are determined at every index.",
        H("Schulte's logistic type-B Stirling identity"),
        Blocks(
            Node("source-denominator", "sourceDenominator", "The highest power of two dividing n+1", DenominatorDefinition(),
                "OEIS A006519, NAME: “Highest power of 2 dividing n.” FORMULA: “a(n) = 2^A007814(n). - _R. J. Mathar_, Oct 25 2010”. Here padicValNat has base 2 and positive argument n+1.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("logistic-series", "IsSourceSeries", "The rational logistic series", SourceDefinition(),
                "OEIS A198631, NAME, revision 90: “Numerators of the rational sequence with e.g.f. 1/(1+exp(-x)).” PowerSeries.rescale (-1) substitutes -x in the exponential series over the rationals. Multiplication by 1+exp(-x) expresses the quotient without an assumed inverse. The factor 1+exp(-x) has constant coefficient 2.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("weighted-type-b-sum", "weightedSum", "The finite weighted transform", WeightedDefinition(),
                "OEIS A198631, FORMULA, revision 90: “" + Quotation + "” T is D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform.T. At parameters 1 and 2 it is A039755. Its recurrence is T(n,k)=T(n-1,k-1)+(2*k+1)*T(n-1,k), with row zero the Kronecker delta. The A001147 weight is written directly by its two cases: “Double factorial of odd numbers: a(n) = (2*n-1)!! = 1*3*5*...*(2*n-1).” The empty product is 1, and index j+1 uses Nat.doubleFactorial (2*j+1). Finset.range (n+1) contains exactly 0 through n. Every denominator k+1 is nonzero in the complex numbers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("source-assertion", "claim", "The full all-index assertion", ClaimDefinition(),
                "OEIS A198631, FORMULA, revision 90, has no page numbering: “" + Quotation + "” The rational formal power series L satisfying the defining equation exists and is unique. Its n-th exponential coefficient is n! times PowerSeries.coeff n L. For every satisfying series and every natural index, the transform equality uses the canonical rational cast into the complex numbers and the normalization equality is in the rationals. The doubled coefficient's Rat.num equals the undoubled coefficient's signed numerator, and its Rat.den equals the highest power of two dividing n+1. Index zero and positive even indices are included.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("settlement", "result", "The unique logistic series, its transform and its reduced pair", ClaimBody(),
                "The factor defining L is a unit with constant coefficient 2, which gives existence. Cancelling that nonzero factor between two solutions gives uniqueness. "
                + "Writing E for exp(x), multiplication gives (E^2 - 1)(2L) = 2(E^2 - E). "
                + "Mathlib's coefficient map carries this identity to the complex formal power series, preserving the ring operations, rescaling and the exponential series. "
                + "The step-two polynomial difference evaluates the Newton moments from the endpoint values at 1 and 2. "
                + "The existing monic Newton connection for the type-B Stirling triangle then evaluates the finite weighted transform. "
                + "Sagan and Swanson's column exponential generating function is a related prior formula for this triangle. "
                + "The rational coefficient recurrence gives dyadic denominators by induction. "
                + "The Bernoulli-series identity and Mathlib's von Staudt–Clausen valuation at 2 give the exact denominator at odd indices. "
                + "Dividing by 2 then preserves the signed numerator. At n = 0 the doubled coefficient is 1 and the undoubled coefficient is 1/2, giving the reduced pair (1, 1) for the doubled coefficient. "
                + "At positive even indices both coefficients vanish and n+1 is odd, giving the reduced pair (0, 1).",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string name, string heading, Formula formula,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            StatementSource.FromAuthor(Disp(formula)), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula Qualified(params string[] names)
    {
        var items = new System.Collections.Generic.List<Formula>();
        foreach (var name in names)
        {
            if (items.Count > 0) items.Add(Dot);
            items.Add(V(name));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula At(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula Rat() => Seq(Mathbb, Grp(V("Q")));
    private static Formula Cpx() => Seq(Mathbb, Grp(V("C")));
    private static Formula Series() => Call("PowerSeries", Rat());
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Colon, type));
    private static Formula All(string name, Formula type, Formula body) => new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) => new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(Parenthesized(a), b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula NegativeOne() => Seq(Minus, D(1));
    private static Formula Moment(Formula series, Formula n) => Mul(
        Cast(At(Qualified("Nat", "factorial"), n), Rat()),
        At(Qualified("PowerSeries", "coeff"), n, series));

    private static Formula DenominatorDefinition()
    {
        var n = V("n");
        return All("n", Nat(), Eq(Call("sourceDenominator", n),
            Pow(D(2), Call("padicValNat", D(2), Add(n, D(1))))));
    }
    private static Formula SourceDefinition()
    {
        var l = V("L");
        var exponential = At(Qualified("PowerSeries", "exp"), Rat());
        var reflected = At(Qualified("PowerSeries", "rescale"), Cast(NegativeOne(), Rat()), exponential);
        return All("L", Series(), Iff(Call("IsSourceSeries", l), Eq(Mul(Parenthesized(Add(D(1), reflected)), l), D(1))));
    }
    private static Formula Weight(Formula k)
    {
        var j = V("j");
        return Seq(Operatorname, Grp(V("match")), Sp, k, Sp, Operatorname, Grp(V("with")), Sp,
            D(0), Sp, Mapsto, Sp, D(1), Sp, Mid, Sp, Add(j, D(1)), Sp, Mapsto, Sp,
            At(Qualified("Nat", "doubleFactorial"), Add(Mul(D(2), j), D(1))));
    }
    private static Formula WeightedDefinition()
    {
        var n = V("n"); var k = V("k");
        var term = Div(Mul(Mul(Cast(Cast(Weight(k), Nat()), Cpx()), Call("T", D(1), D(2), n, k)),
            Pow(Cast(NegativeOne(), Cpx()), k)), Cast(Add(k, D(1)), Cpx()));
        var domain = At(Qualified("Finset", "range"), Add(n, D(1)));
        var index = new Formula.Relation(k, FormulaRelationOperator.MemberOf, domain);
        var sum = Seq(new Formula.Subscript(Sum, index), Sp, Parenthesized(term));
        return All("n", Nat(), Eq(Call("weightedSum", n), sum));
    }
    private static Formula ClaimBody()
    {
        var l = V("L"); var m = V("M"); var n = V("n");
        var doubled = Moment(Mul(D(2), l), n);
        var numerator = At(Qualified("Rat", "num"), Moment(l, n));
        var denominator = Call("sourceDenominator", n);
        var equalities = And(Eq(Call("weightedSum", n), Cast(Cast(doubled, Rat()), Cpx())),
            And(Eq(doubled, Div(Cast(Cast(numerator, Seq(Mathbb, Grp(V("Z")))), Rat()), Cast(denominator, Rat()))),
                And(Eq(At(Qualified("Rat", "num"), doubled), numerator),
                    Eq(At(Qualified("Rat", "den"), doubled), denominator))));
        var unique = Exists("L", Series(), And(Call("IsSourceSeries", l),
            All("M", Series(), Imp(Call("IsSourceSeries", m), Eq(m, l)))));
        return And(unique,
            All("L", Series(), Imp(Call("IsSourceSeries", l), All("n", Nat(), equalities))));
    }
    private static Formula ClaimDefinition() => Iff(V("claim"), ClaimBody());
}
