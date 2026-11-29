using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class ThetaHeatJetTransportDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/CayleyLaguerre/ThetaHeatJetTransport.";
    private static Formula K => F.Id("k");
    private static Formula Xx => F.Id("x");
    private static Formula T => F.Id("t");
    private static Formula Z => F.Id("z");
    private static Formula W => F.Id("w");
    private static Formula Ii => F.Id("i");
    private static Formula RR => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula CC => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula NN => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Pow(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula Call(Formula f, Formula a) => Seq(f, Open, a, Close);
    private static Formula Call(Formula f, Formula a, Formula b) => Seq(f, Open, a, Comma, b, Close);
    private static Formula Call(Formula f, Formula a, Formula b, Formula c) =>
        Seq(f, Open, a, Comma, b, Comma, c, Close);
    private static Formula Mom(Formula k, Formula t, Formula z) =>
        Call(Seq(F.Id("M"), Underscore, Grp(k)), t, z);
    private static Formula Integrand => Seq(Pow(Xx, K), Call(Phi, Xx),
        Call(Exp, Seq(T, Pow(Xx, D(2)), Plus, Ii, Z, Xx)));
    private static Formula HD(Formula f, Formula d, Formula x) =>
        Call(Seq(Operatorname, Grp(F.Id("HasDerivAt"))), f, d, x);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full theta heat transform and all its Fourier moments exist at every complex time and satisfy exact derivative recursions.",
        H("All-Order Transport for the Actual Theta Heat Source"),
        Blocks(
            Paragraph(Text("Phi is the literal even sourceThetaKernel and xiReading is the pole-free completed zeta function. "
                + "All integrals use real Lebesgue measure on the full line. There is no probability normalization, "
                + "half-line factor, or factor of two pi in the Fourier exponent.")),
            Describe.Lean(DescribeId.Create("theta-heat-moment"),
                DeclarationHandle.Create(Prefix + "thetaHeatMoment"), H("One common source"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, K, InMacro, Sp, NN, Comma,
                    T, Comma, Z, InMacro, Sp, CC, Colon, Mom(K, T, Z), Eq,
                    Int, Underscore, Grp(RR), Integrand, Thin, F.Id("d"), Xx))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The moment index k is a raw power of x. Consequently differentiation "
                    + "in the Fourier parameter contributes i, while differentiation in heat time raises k by two. "
                    + "Complex heat time gives an analytic extension of the usual real backward heat family."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("actual-theta-heat-jet-transport"),
                DeclarationHandle.Create(Prefix + "actual_theta_heat_jet_transport"),
                H("Integrability, all orders, and the initial value"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Forall, Sp, K, InMacro, Sp, NN, Comma, T, Comma, Z, InMacro, Sp, CC, Colon,
                    Open, Xx, Mapsto, Sp, Integrand, Close, InMacro, Sp,
                    Pow(F.Id("L"), D(1)), Open, RR, Close, Land, Sp,
                    HD(Seq(W, Mapsto, Sp, Mom(K, W, Z)), Mom(Seq(K, Plus, D(2)), T, Z), T), Land, Sp,
                    HD(Seq(W, Mapsto, Sp, Mom(K, T, W)), Seq(Ii, Mom(Seq(K, Plus, D(1)), T, Z)), Z), Close,
                    Land, Sp, Open, Forall, Sp, Z, InMacro, Sp, CC, Colon,
                    Mom(D(0), D(0), Z), Eq,
                    Call(Seq(Operatorname, Grp(F.Id("xiReading"))),
                        Seq(Frac, Grp(D(1)), Grp(D(2)), Plus, Ii, Z)), Close,
                    Land, Sp, Open, Forall, Sp, T, Comma, Z, InMacro, Sp, CC, Colon,
                    Call(Seq(Operatorname, Grp(F.Id("deriv"))),
                        Seq(W, Mapsto, Sp, Mom(D(0), W, Z)), T), Eq, Minus,
                    Call(Seq(Operatorname, Grp(F.Id("deriv"))),
                        Call(Seq(Operatorname, Grp(F.Id("deriv"))),
                            Seq(W, Mapsto, Sp, Mom(D(0), T, W))), Z), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every real A the literal summand is bounded by b(n) exp(E(A)-A x^2), "
                        + "where b(n)=thetaMajorant(n) and E(A)=(A+1)^2/4+81/16. Summing uses the existing "
                        + "summability of b. The exponential series gives x^4 <= (pi/2) exp(2|x|); completing "
                        + "two squares absorbs A x^2+9|x|/2. Thus an arbitrary Gaussian decay rate is available, "
                        + "rather than a bound restricted to a finite interval of heat times.")),
                    Paragraph(Text("For any real A,B and every natural k, the weighted function "
                        + "|x|^k exp(A x^2+B|x|) Phi(x) is integrable. Choose the preceding decay rate A+2 "
                        + "and use B|x| <= x^2+B^2/4. On a unit disk in either complex parameter, the derivative "
                        + "integrands are bounded by one such weighted moment. Dominated differentiation therefore "
                        + "gives both HasDerivAt statements at every order. Applying the Fourier derivative twice "
                        + "gives i^2=-1 and the backward heat equation. At time zero the existing full theta "
                        + "Fourier identity identifies the initial value with xiReading.")),
                    Paragraph(Text("These are analytic transport identities for the actual source. They establish "
                        + "neither positivity of the full Weil form nor preservation of real zeros. In particular, "
                        + "they give no upper bound on the de Bruijn-Newman constant.")))))));
}
