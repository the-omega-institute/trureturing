using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class NormalizedCumulantPrefixObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/NormalizedCumulantPrefixObstruction";

    private static Formula A => F.Id("a");
    private static Formula Separation => F.Id("d");
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Bound(Formula variable, Formula type) =>
        Seq(Open, variable, Sp, Colon, Sp, type, Close);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Pow(Formula value, byte exponent) => new Formula.Power(value, D(exponent));
    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula C(byte order, Formula separation, Formula delta) =>
        At(new Formula.Subscript(F.Id("C"), D(order)), A, separation, delta);
    private static Formula PolynomialStatement(byte order, Formula body) => Disp(Seq(
        Forall, Sp, Bound(A, Real), Sp, Bound(Separation, Real), Sp, Bound(DeltaLower, Real),
        Comma, Sp, C(order, Separation, DeltaLower), Sp, Eq, Sp, body));

    private static Formula ObstructionStatement()
    {
        var rho = F.Id("rho");
        var alpha = F.Id("alpha");
        var factor = F.Id("C");
        var d = Separation;
        var e = F.Id("e");
        var delta = DeltaLower;
        var gamma = F.Id("gamma");
        Formula Abs(Formula x) => At(Seq(Operatorname, Grp(F.Id("abs"))), x);
        Formula Less(Formula x, Formula y) => Seq(x, Sp, Lt, Sp, y);
        Formula Equal(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
        Formula Imp(Formula x, Formula y) => Seq(Par(x), Sp, To, Sp, Par(y));
        Formula All(Formula x, Formula body) => Seq(Forall, Sp, Bound(x, Real), Comma, Sp, body);
        Formula Some(Formula x, Formula body) => Seq(Exists, Sp, Bound(x, Real), Comma, Sp, body);
        Formula Conj(params Formula[] clauses)
        {
            var result = clauses[^1];
            for (var i = clauses.Length - 2; i >= 0; --i)
                result = Seq(Par(clauses[i]), Sp, Land, Sp, Par(result));
            return result;
        }
        var sixthGap = Abs(Seq(C(6, d, delta), Sp, Minus, Sp, C(6, e, gamma)));
        var body = Conj(
            Less(Abs(d), rho), Less(Abs(e), rho), Less(Abs(delta), rho), Less(Abs(gamma), rho),
            Seq(d, Sp, Neq, Sp, e),
            Equal(C(3, d, delta), C(3, e, gamma)),
            Equal(C(4, d, delta), C(4, e, gamma)),
            Equal(C(5, d, delta), C(5, e, gamma)),
            Less(D(0), sixthGap),
            Less(Seq(factor, Sp, Cdot, Sp, new Formula.Power(Par(sixthGap), alpha)),
                Abs(Seq(d, Sp, Minus, Sp, e))));
        var statement = Some(d, Some(e, Some(delta, Some(gamma, body))));
        statement = All(factor, Imp(Less(D(0), factor), statement));
        statement = All(alpha, Imp(Less(new Formula.Fraction(D(1), D(6)), alpha), statement));
        statement = All(rho, Imp(Less(D(0), rho), statement));
        statement = All(A, Imp(Seq(A, Sp, Neq, Sp, D(0)), statement));
        return Disp(statement);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prefix collisions obstruct every pairwise inverse exponent above one sixth for nonzero real asymmetry.",
        H("Normalized cumulant prefix obstruction"),
        Blocks(
            Paragraph(Text(
                "The observations C3 through C6 and their injectivity classification are those of NormalizedCumulantInjectivity. "
                + "The coordinates range over all real separation and variance-difference pairs, including both signs of the nonzero parameter and a=±1.")),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-prefix-sixth-order-obstruction"),
                DeclarationHandle.Create(Module + ".prefix_sixth_order_obstruction"),
                H("Prefix collisions and a sixth-order obstruction"),
                StatementSource.FromAuthor(ObstructionStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real a≠0, every radius rho>0, every real exponent alpha>1/6, and every C>0, "
                    + "there are real d,e,delta,gamma whose four absolute values are strictly below rho, with d≠e, "
                    + "equal C3, C4, C5 observations, and a strictly positive sixth discrepancy kappa. "
                    + "These same inputs satisfy C kappa^alpha<|d−e|. The real power has a strictly positive base. "
                    + "Both signs of a and a=±1 are included."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The theorem prefix_collision supplies real d0,e0,delta0,gamma0 with separation difference two and identical C3,C4,C5. "
                + "If their sixth observations also coincided, phi_injective_iff would force d0=e0. "
                + "Thus kappa0=|C6(a,d0,delta0)−C6(a,e0,gamma0)| is strictly positive.")),
            Paragraph(Text(
                "Let beta=6alpha−1>0, M=1+|d0|+|e0|+|delta0|+|gamma0|, b=(C kappa0^alpha)⁻¹, "
                + "and t=min(1/2,rho/(2M),b^(1/beta))>0. Use the common scaling d=td0, e=te0, delta=t²delta0, gamma=t²gamma0. "
                + "The weighted identities Cj(a,tx,t²y)=t^j Cj(a,x,y) preserve the prefix equalities and give the sixth absolute discrepancy t⁶kappa0. "
                + "Since t²≤t and tM≤rho/2, all four scaled coordinates have absolute value at most rho/2<rho. "
                + "Moreover t^beta≤b, so C(t⁶kappa0)^alpha=t(C kappa0^alpha t^beta)≤t<2t=|d−e|. "
                + "This is a pairwise obstruction for the explicit real polynomial map. A matching upper estimate, positive-variance mixture realization, "
                + "density or divergence bound, and statistical rate require separate conclusions.")))));
}
