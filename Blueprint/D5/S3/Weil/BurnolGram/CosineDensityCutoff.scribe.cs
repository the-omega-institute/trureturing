using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.BurnolGram;

internal sealed class CosineDensityCutoffDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/BurnolGram/CosineDensityCutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exponential density moment controls the complete cosine spectral square and transfers nonnegativity from compact density cutoffs.",
        H("Exponential Density Cutoffs for Complete Cosine Squares"),
        Blocks(
            Describe.Lean(DescribeId.Create("complete-cosine-density-cutoff-error"),
                DeclarationHandle.Create(Prefix + "full_cosine_square_cutoff"),
                H("The complete square has an explicit exponential cutoff error"),
                StatementSource.FromAuthor(Bound()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let Z be exhaustive duplicate-free data for the nontrivial zeta zeros, with their exact analytic multiplicities and the two classical symmetries. "
                        + "No inhabitant of ZeroData is constructed here. Let g be any complex Weil test function. Write z_n=Z.gamma(n) and w_n=mixedWeilSummand(Z,g,g,n). "
                        + "Thus w_n=m_n F_g(z_n) conjugate(F_g(conjugate(z_n))); this is not replaced by an absolute square at a nonreal node. "
                        + "All spectral sums below run over the complete enumeration. The established absolute summability of the mixed Weil summands gives C(Z,g)=sum_n norm(w_n), a finite nonnegative number.")),
                    Paragraph(Text(
                        "The complete fourth-moment envelope is Theta=sum_n m_n/(1+(Re z_n)^2)^2<infinity, with the actual analytic multiplicities and both ordinate signs retained. "
                        + "The unconditional rational tail estimate in ExplicitWeilFourthMomentTail, together with a finite head, gives this summability. "
                        + "The present theorem directly reuses absolute mixed-summand summability, rather than assuming an unproved finite-spectrum truncation.")),
                    Paragraph(Text(
                        "For a complex constant c and an AE strongly measurable complex density mu, define M(mu,a)=integral_R norm(mu(t)) exp(a abs(t)) dt, "
                        + "E(c,mu,z)=c+integral_R mu(t) cos(tz) dt, and E_L(c,mu,z)=c+integral_[-L,L] mu(t) cos(tz) dt. "
                        + "The source definitions are exponentialMass, cosineMixture and cutoffCosineMixture. "
                        + "Set A(c,mu)=norm(c)+M(mu,1/2), Q(Z,g,c,mu)=sum_n w_n E(c,mu,z_n)^2 and Q_L(Z,g,c,mu,L)=sum_n w_n E_L(c,mu,z_n)^2. "
                        + "The predicates S and S_L in the formula mean absolute summability of the respective complex summand sequences defining Q and Q_L. "
                        + "Meas means AE strong measurability for Lebesgue measure, and Int(mu,b) means Bochner integrability of t maps to norm(mu(t)) exp(b abs(t)).")),
                    Paragraph(Text(
                        "Every spectral node satisfies abs(Im z_n)<=1/2 without RH. The exponential formula for cosine gives norm(cos(tz_n))<=exp(abs(t)/2). "
                        + "Outside [-L,L], the inequality L<=abs(t) yields exp(abs(t)/2)<=exp(-(b-1/2)L) exp(b abs(t)). "
                        + "Consequently E and E_L have norm at most A, and their difference has norm at most M(mu,b) exp(-(b-1/2)L). "
                        + "The constant atom c cancels exactly from this difference. Factoring E^2-E_L^2=(E-E_L)(E+E_L), then summing the absolute bounds against all norm(w_n), proves the stated constant 2.")),
                    Paragraph(Text(
                        "The estimate holds for every real L, including negative L, where the density interval is empty but the atom remains. "
                        + "It also permits b=1/2; a strict excess makes the displayed exponential upper bound tend to zero as L increases. "
                        + "Complex densities and complex seeds are allowed in this norm estimate. Identifying Q_L with a Hermitian Weil square requires additional reality identities and an actual compact smooth-test construction; no such identification is asserted here. "
                        + "Q and Q_L contain the complete nontrivial-zero contribution. The two pole terms in the arithmetic explicit formula remain separate; an adapter that cancels them must prove vanishing of its test transform at both i/2 and -i/2."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("complete-cosine-density-cutoff-nonnegative-limit"),
                DeclarationHandle.Create(Prefix + "full_cosine_square_nonneg_of_cutoffs"),
                H("Integer cutoffs suffice for the nonnegative limit"),
                StatementSource.FromAuthor(Closure()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Keep Z, g, c, mu and b fixed, with b>1/2 and the same measurability and exponential integrability conditions. "
                        + "If the real part of Q_L is nonnegative at arbitrarily large natural-number cutoffs, the exponential error tends to zero and the real part of Q is nonnegative. "
                        + "No assertion that Q itself is real is needed. The proof uses the complete cutoff estimate, rather than positivity of a finite zero head.")),
                    Paragraph(Text(
                        "This is a conditional closure statement. Finite cosine-Gram positivity, the Laplace polynomial moment identity and the compact smooth-test Fourier identity remain separate requirements. "
                        + "Changing the seed, density or polynomial degree along the cutoffs also changes the coefficient budgets; using this estimate then requires explicit control of those budgets relative to the exponential decay. "
                        + "The theorem supplies neither unconditional Weil positivity nor an independent proof of RH."))),
                DescribeRole.Theorem)), []));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i > 0) items.Add(Comma);
            items.Add(arguments[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, F.Id(name), Colon, Sp, type, Comma, Sp, body);

    private static Formula RealType => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula ComplexType => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula NatType => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Half => Seq(Frac, Grp(D(1)), Grp(D(2)));

    private static Formula Telescope(bool closure)
    {
        Formula z = F.Id("Z"), g = F.Id("g"), c = F.Id("c"), mu = F.Id("mu"), b = F.Id("b"), l = F.Id("L");
        Formula q = Call("Q", z, g, c, mu);
        Formula ql = Call("QL", z, g, c, mu, l);
        Formula hypotheses = Seq(Half, Sp, closure ? Lt : Le, Sp, b, Sp, Land, Sp,
            Call("Meas", mu), Sp, Land, Sp, Call("Int", mu, b));
        Formula conclusion;
        if (closure)
        {
            Formula cofinal = All("N", NatType, Seq(Exists, Sp, l, Colon, Sp, NatType, Comma, Sp,
                F.Id("N"), Sp, Le, Sp, l, Sp, Land, Sp, D(0), Sp, Le, Sp, Call("Re", ql)));
            hypotheses = Seq(hypotheses, Sp, Land, Sp, Open, cofinal, Close);
            conclusion = Seq(D(0), Sp, Le, Sp, Call("Re", q));
        }
        else
        {
            Formula decay = Call("exp", Seq(Minus, Open, b, Minus, Half, Close, l));
            conclusion = Seq(Call("S", z, g, c, mu), Sp, Land, Sp,
                Call("SL", z, g, c, mu, l), Sp, Land, Sp,
                Call("norm", Seq(q, Minus, ql)), Sp, Le, Sp,
                D(2), Call("C", z, g), Call("A", c, mu), Call("M", mu, b), decay);
            conclusion = All("L", RealType, conclusion);
        }
        return Disp(All("Z", Call("ZeroData"), All("g", Call("WeilTestFunction"),
            All("c", ComplexType, All("mu", Seq(RealType, Sp, To, Sp, ComplexType),
            All("b", RealType, Seq(Open, hypotheses, Close, Sp, Implies, Sp, conclusion)))))));
    }

    private static Formula Bound() => Telescope(false);
    private static Formula Closure() => Telescope(true);
}
