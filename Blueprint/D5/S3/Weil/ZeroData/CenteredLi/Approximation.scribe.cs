using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class ApproximationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZeroData/CenteredLi/Approximation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered first differences of the canonical Li coefficients are approximated "
        + "in discrete square mean by the actual inclusive zero packets, and their exact "
        + "tail and total square means equal the squared-multiplicity spectral energies.",
        H("Centered canonical Li differences and their exact square mean"),
        Blocks(
            Paragraph(Text(
                "Let lambda(n) be the derivative-defined canonical Li coefficient and let "
                + "H(n) be the nth harmonic number, with both zeroth values equal to zero. "
                + "The centering h(n) and centered first difference c(n) are defined below. "
                + "Every sum over range(N) uses exactly the natural indices from zero through "
                + "N minus one; at N equal to zero this sum is empty and its normalized "
                + "square mean is defined to be zero.")),
            Paragraph(Math(CenteringDefinitions())),
            Paragraph(Text(
                "For an input hRH to the standard RiemannHypothesis proposition, I(hRH) "
                + "is the set of distinct actual nontrivial zeta zeros with positive imaginary "
                + "part. Write gamma(hRH,j) for the positive ordinate and m(hRH,j) for its "
                + "analytic multiplicity. RH places the zero at one half plus i times its "
                + "ordinate and makes its Cayley ratio have unit norm. The classical zeta "
                + "application supplies this input from "),
                Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                Text(". Analytic multiplicities are retained throughout; no simplicity or "
                    + "minimum spacing hypothesis is imposed.")),
            Paragraph(Math(CayleyDefinitions())),
            Paragraph(Text(
                "The finite real packet includes every positive ordinate at or below T. "
                + "Its factor two includes the conjugate zero with negative ordinate. "
                + "Thus a zero exactly at T belongs to the packet and is omitted from the "
                + "strict tail. The definitions also apply to nonpositive real T, when the "
                + "packet is empty.")),
            Paragraph(Math(PacketDefinition())),
            Describe.Lean(
                DescribeId.Create("actual-centered-packet-approximation"),
                DeclarationHandle.Create(Owner + "actual_centered_packet_approximation"),
                H("Approximation by every sufficiently high actual zero packet"),
                StatementSource.FromAuthor(ApproximationFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each positive epsilon there is a real packet threshold V0. "
                        + "For every fixed T at or above that threshold, the displayed "
                        + "root mean square is eventually below epsilon as N increases. "
                        + "The natural threshold N0 may depend on epsilon and T.")),
                    Paragraph(Text(
                        "Use the auxiliary height U equal to the square root of N. Group "
                        + "the entire finite packet between T and U into unit ordinate "
                        + "bins, and separate the even and odd bin labels. Selecting one "
                        + "zero from every occupied bin of a single parity gives ordinate "
                        + "separation at least one. The angle derivative gives a common "
                        + "angular separation of at least one divided by five U squared. "
                        + "The separated exponential Gram estimate and integer sampling "
                        + "bound therefore apply uniformly when U squared is at most N.")),
                    Paragraph(Text(
                        "Finite product convex averaging restores all original complex "
                        + "coefficients in each bin. The local counting bound controls the "
                        + "squared bin amplitude by a constant times log(k+3) squared divided "
                        + "by k squared for integer k at least sixteen. This majorant is "
                        + "summable, so its omitted tail tends to zero. The construction "
                        + "uses no separation between zeros inside one bin.")),
                    Paragraph(Text(
                        "The exact decomposition of c into the packet, smooth head, "
                        + "counting discrepancy and harmonic drift has the signs displayed "
                        + "below. Two square-integrable Fourier densities represent the "
                        + "discrepancy remainder, with the second Fourier coefficient "
                        + "multiplied by n. Parseval controls the finite square mean of "
                        + "both terms. At U equal to the square root of N, this remainder "
                        + "and the smooth head have vanishing root mean square. The exact "
                        + "harmonic drift has the same property.")),
                    Paragraph(Text(
                        "Here J is the integral from zero to U of the paired Cayley "
                        + "kernel times the derivative of the Riemann-von Mangoldt main "
                        + "term. Write E for the inclusive positive zero count minus that "
                        + "main term. The remainder R is minus E(U) times the kernel at "
                        + "U, minus the integral above U of E times the derivative of the "
                        + "kernel. The boundary therefore uses the same inclusive count "
                        + "as the finite packet.")),
                    Paragraph(Math(DecompositionFormula()))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-centered-li-tail-mean-square"),
                DeclarationHandle.Create(Owner + "actual_centered_li_tail_meanSquare"),
                H("The exact strict-tail square mean"),
                StatementSource.FromAuthor(TailFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This identity holds for every real T. The sum is over distinct "
                        + "positive-ordinate zeros strictly above T. Each summand contains "
                        + "the square of its analytic multiplicity and the factor two for "
                        + "the two ordinate signs. The series is summable.")),
                    Paragraph(Text(
                        "Fix a comparison cutoff V at or above T. First let N tend to "
                        + "infinity in the finite packet between T and V. Geometric Cesaro "
                        + "orthogonality removes every cross term between distinct Cayley "
                        + "frequencies, including the two conjugate frequencies of a pair. "
                        + "The finite square mean tends to the corresponding diagonal "
                        + "energy. The reverse triangle inequality bounds the difference "
                        + "between this packet norm and the norm of c minus the packet at "
                        + "T by the approximation error at V. Then let V tend to infinity. "
                        + "The approximation error vanishes and the finite diagonal "
                        + "energies tend to the strict-tail sum. This order of limits "
                        + "requires no interchange of an infinite zero sum with a Cesaro "
                        + "average."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-centered-li-total-mean-square"),
                DeclarationHandle.Create(Owner + "actual_centered_li_meanSquare"),
                H("The complete centered square mean"),
                StatementSource.FromAuthor(TotalFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At T equal to zero the positive-ordinate packet is empty and "
                        + "the strict tail contains every positive-ordinate zero. The "
                        + "tail identity therefore gives the complete square mean shown "
                        + "here. It identifies the energy with the squared-multiplicity "
                        + "sum and does not replace those squares by the multiplicities."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The Fourier-coefficient treatment of counting discrepancy and the use "
                + "of Parseval follow the mechanism in Juan Arias de Reyna, Asymptotics "
                + "of Keiper-Li coefficients, Functiones et Approximatio 45(1), 7-21, "
                + "DOI 10.7169/facm/1317045228. The coefficients here use Li's derivative "
                + "normalization; the Keiper normalization in that paper must be "
                + "distinguished from it.")))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Reals => F.Seq(F.Mathbb, F.Grp(V("R")));
    private static Formula Nats => F.Seq(F.Mathbb, F.Grp(V("N")));
    private static Formula RH => V("RiemannHypothesis");
    private static Formula Half => new Formula.Fraction(Num(1), Num(2));
    private static Formula Quarter => new Formula.Fraction(Num(1), Num(4));
    private static Formula ImaginaryUnit => F.Seq(F.Mathrm, F.Grp(V("i")));
    private static Formula Sq(Formula value) => new Formula.Power(value, Num(2));
    private static Formula Ratio(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Root(Formula value) => F.Seq(F.Sqrt, F.Grp(value));
    private static Formula RealPart(Formula value) => F.Seq(F.Re, F.Sp, F.Open, value, F.Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula In(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Sum(Formula index, Formula term) =>
        F.Seq(F.Sum, F.Underscore, F.Grp(index), F.Sp, term);
    private static Formula NatLimit(string name, Formula term) => F.Seq(
        F.Lim, F.Underscore, F.Grp(V(name), F.Sp, F.InMacro, F.Sp, Nats,
            F.Comma, F.Sp, V(name), F.Sp, F.To, F.Sp, F.Infty), F.Sp, term);
    private static Formula Gamma(Formula h, Formula j) => Call("gamma", h, j);
    private static Formula Mult(Formula h, Formula j) => Call("m", h, j);
    private static Formula Packet(Formula h, Formula t, Formula n) => Call("p", h, t, n);
    private static Formula Energy(Formula h, Formula j) => Ratio(
        Multiply(Num(2), Sq(Mult(h, j))), Add(Sq(Gamma(h, j)), Quarter));

    private static Formula CenteringDefinitions()
    {
        var n = V("n");
        return F.Disp(new Formula.Aligned([
            All("n", Nats, Equal(Call("h", n), Ratio(
                Subtract(Call("H", n), Call("log", Multiply(Num(2), F.Pi))), Num(2)))),
            All("n", Nats, Equal(Call("c", n), Subtract(
                Subtract(Call("lambda", Add(n, Num(1))), Call("lambda", n)), Call("h", n))))
        ]));
    }

    private static Formula CayleyDefinitions()
    {
        var t = V("t");
        return F.Disp(new Formula.Aligned([
            All("t", Reals, Equal(Call("a", t), Ratio(Num(1),
                Add(Half, Multiply(ImaginaryUnit, t))))),
            All("t", Reals, Equal(Call("q", t), Subtract(Num(1), Call("a", t))))
        ]));
    }

    private static Formula PacketDefinition()
    {
        var h = V("hRH"); var t = V("T"); var n = V("n"); var j = V("j");
        var index = F.Seq(In(j, Call("I", h)), F.Comma, F.Sp, Le(Gamma(h, j), t));
        var value = Multiply(Multiply(Num(2), Mult(h, j)), RealPart(
            Multiply(Call("a", Gamma(h, j)), new Formula.Power(Call("q", Gamma(h, j)), n))));
        return F.Disp(All("hRH", RH, All("T", Reals, All("n", Nats,
            Equal(Packet(h, t, n), Sum(index, value))))));
    }

    private static Formula CenteredMean(Formula n)
    {
        var k = V("k");
        return Ratio(Sum(In(k, Call("range", n)), Sq(Call("c", k))), n);
    }

    private static Formula ErrorMean(Formula h, Formula t, Formula n)
    {
        var k = V("k");
        return Ratio(Sum(In(k, Call("range", n)),
            Sq(Subtract(Call("c", k), Packet(h, t, k)))), n);
    }

    private static Formula ApproximationFormula()
    {
        var h = V("hRH"); var e = V("epsilon"); var t = V("T"); var n = V("N");
        var eventual = Some("N0", Nats, All("N", Nats,
            Imp(Le(V("N0"), n), Lt(Root(ErrorMean(h, t, n)), e))));
        return F.Disp(All("hRH", RH, All("epsilon", Reals,
            Imp(Lt(Num(0), e), Some("V0", Reals, All("T", Reals,
                Imp(Le(V("V0"), t), eventual)))))));
    }

    private static Formula TailFormula()
    {
        var h = V("hRH"); var t = V("T"); var n = V("N"); var j = V("j");
        var index = F.Seq(In(j, Call("I", h)), F.Comma, F.Sp, Lt(t, Gamma(h, j)));
        return F.Disp(All("hRH", RH, All("T", Reals,
            Equal(NatLimit("N", ErrorMean(h, t, n)), Sum(index, Energy(h, j))))));
    }

    private static Formula TotalFormula()
    {
        var h = V("hRH"); var n = V("N"); var j = V("j");
        return F.Disp(All("hRH", RH, Equal(NatLimit("N", CenteredMean(n)),
            Sum(In(j, Call("I", h)), Energy(h, j)))));
    }

    private static Formula DecompositionFormula()
    {
        var h = V("hRH"); var u = V("U"); var n = V("n");
        var identity = Equal(Call("c", n), Add(Add(
            Subtract(Packet(h, u, n), Call("J", u, n)), Call("R", h, u, n)), Call("r", n)));
        var drift = Equal(Call("r", n), Ratio(Subtract(
            Subtract(Call("H", n), Call("H", new Formula.Floor(Ratio(n, Num(2))))),
            Call("log", Num(2))), Num(2)));
        return F.Disp(new Formula.Aligned([
            All("hRH", RH, Some("H0", Reals, And(Lt(Num(0), V("H0")),
                All("U", Reals, Imp(Le(V("H0"), u), All("n", Nats, identity)))))),
            All("n", Nats, drift)
        ]));
    }
}
