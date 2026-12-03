using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class NormalizedCumulantInjectivityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/NormalizedCumulantInjectivity";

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

    private static Formula C3Statement() => PolynomialStatement(3, Seq(
        A, Sp, Cdot, Sp, Pow(Separation, 3), Sp, Plus, Sp,
        D(3), Sp, Cdot, Sp, Separation, Sp, Cdot, Sp, DeltaLower));

    private static Formula C4Statement() => PolynomialStatement(4, Seq(
        new Formula.Fraction(Seq(Par(Seq(D(3), Sp, Cdot, Sp, Pow(A, 2), Sp, Minus, Sp, D(1))),
            Sp, Cdot, Sp, Pow(Separation, 4)), D(2)), Sp, Plus, Sp,
        D(6), Sp, Cdot, Sp, A, Sp, Cdot, Sp, Pow(Separation, 2), Sp, Cdot, Sp, DeltaLower,
        Sp, Plus, Sp, D(3), Sp, Cdot, Sp, Pow(DeltaLower, 2)));

    private static Formula C5Statement() => PolynomialStatement(5, Seq(
        A, Sp, Cdot, Sp, Par(Seq(D(3), Sp, Cdot, Sp, Pow(A, 2), Sp, Minus, Sp, D(2))),
        Sp, Cdot, Sp, Pow(Separation, 5), Sp, Plus, Sp,
        D(5), Sp, Cdot, Sp, Par(Seq(D(3), Sp, Cdot, Sp, Pow(A, 2), Sp, Minus, Sp, D(1))),
        Sp, Cdot, Sp, Pow(Separation, 3), Sp, Cdot, Sp, DeltaLower, Sp, Plus, Sp,
        D(1, 5), Sp, Cdot, Sp, A, Sp, Cdot, Sp, Separation, Sp, Cdot, Sp, Pow(DeltaLower, 2)));

    private static Formula C6Statement() => PolynomialStatement(6, Seq(
        new Formula.Fraction(Seq(Par(Seq(D(2), Sp, Minus, Sp, D(1, 5), Sp, Cdot, Sp, Pow(A, 2),
            Sp, Plus, Sp, D(1, 5), Sp, Cdot, Sp, Pow(Par(Pow(A, 2)), 2))),
            Sp, Cdot, Sp, Pow(Separation, 6)), D(2)), Sp, Plus, Sp,
        D(1, 5), Sp, Cdot, Sp, A, Sp, Cdot, Sp,
        Par(Seq(D(3), Sp, Cdot, Sp, Pow(A, 2), Sp, Minus, Sp, D(2))),
        Sp, Cdot, Sp, Pow(Separation, 4), Sp, Cdot, Sp, DeltaLower, Sp, Plus, Sp,
        new Formula.Fraction(D(4, 5), D(2)), Sp, Cdot, Sp,
        Par(Seq(D(3), Sp, Cdot, Sp, Pow(A, 2), Sp, Minus, Sp, D(1))),
        Sp, Cdot, Sp, Pow(Separation, 2), Sp, Cdot, Sp, Pow(DeltaLower, 2), Sp, Plus, Sp,
        D(1, 5), Sp, Cdot, Sp, A, Sp, Cdot, Sp, Pow(DeltaLower, 3)));

    private static Formula PhiStatement()
    {
        var x = F.Id("x");
        var first = Seq(x, Dot, D(1));
        var second = Seq(x, Dot, D(2));
        return Disp(Seq(Forall, Sp, Bound(A, Real), Sp, Bound(x, Seq(Real, Sp, Times, Sp, Real)),
            Comma, Sp, At(Phi, A, x), Sp, Eq, Sp,
            Open, C(3, first, second), Comma, Sp, C(4, first, second), Comma, Sp,
            C(5, first, second), Comma, Sp, C(6, first, second), Close));
    }

    private static Formula InjectivityStatement() => Disp(Seq(
        Forall, Sp, Bound(A, Real), Comma, Sp,
        At(Seq(Operatorname, Grp(F.Id("Injective"))), At(Phi, A)),
        Sp, Iff, Sp, A, Sp, Neq, Sp, D(0)));

    private static Formula CollisionStatement()
    {
        var e = F.Id("e");
        var gamma = F.Id("gamma");
        Formula Equal(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
        Formula All(Formula x, Formula body) => Seq(Forall, Sp, Bound(x, Real), Comma, Sp, body);
        Formula Some(Formula x, Formula body) => Seq(Exists, Sp, Bound(x, Real), Comma, Sp, body);
        var body = Equal(Seq(Separation, Sp, Minus, Sp, e), D(2));
        for (byte j = 3; j <= 5; ++j)
            body = Seq(Par(body), Sp, Land, Sp, Par(Equal(C(j, Separation, DeltaLower), C(j, e, gamma))));
        return Disp(All(A, Seq(Par(Seq(A, Sp, Neq, Sp, D(0))), Sp, To, Sp,
            Some(Separation, Some(e, Some(DeltaLower, Some(gamma, body)))))));
    }

    private static Formula ScalingStatement(byte order)
    {
        var scale = F.Id("s");
        return Disp(Seq(Forall, Sp, Bound(A, Real), Sp, Bound(Separation, Real), Sp,
            Bound(DeltaLower, Real), Sp, Bound(scale, Real), Comma, Sp,
            C(order, Seq(scale, Sp, Cdot, Sp, Separation), Seq(Pow(scale, 2), Sp, Cdot, Sp, DeltaLower)),
            Sp, Eq, Sp, Pow(scale, order), Sp, Cdot, Sp, C(order, Separation, DeltaLower)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four normalized cumulants identify a real separation and variance difference exactly when the asymmetry parameter is nonzero.",
        H("Normalized cumulant injectivity"),
        Blocks(
            Paragraph(Text(
                "For a real parameter a, the four observations are fixed polynomials, homogeneous with weights one and two in a real separation d and a real variance difference delta. "
                + "The map is defined on all of R², with no positivity condition on delta or on any variance coordinate. "
                + "The classification includes the polynomial extension at parameters outside the mixture-weight interval.")),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-c3"),
                DeclarationHandle.Create(Module + ".C3"),
                H("Third observation"),
                StatementSource.FromAuthor(C3Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("C3(a,d,delta) is a d³ + 3 d delta."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-c4"),
                DeclarationHandle.Create(Module + ".C4"),
                H("Fourth observation"),
                StatementSource.FromAuthor(C4Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With A=a², C4(a,d,delta) is (3A−1)d⁴/2 + 6a d² delta + 3 delta²."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-c5"),
                DeclarationHandle.Create(Module + ".C5"),
                H("Fifth observation"),
                StatementSource.FromAuthor(C5Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With A=a², C5(a,d,delta) is a(3A−2)d⁵ + 5(3A−1)d³ delta + 15a d delta²."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-c6"),
                DeclarationHandle.Create(Module + ".C6"),
                H("Sixth observation"),
                StatementSource.FromAuthor(C6Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With A=a², C6(a,d,delta) is (2−15A+15A²)d⁶/2 + 15a(3A−2)d⁴ delta "
                    + "+ (45/2)(3A−1)d² delta² + 15a delta³."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-phi"),
                DeclarationHandle.Create(Module + ".Phi"),
                H("Four-coordinate observation map"),
                StatementSource.FromAuthor(PhiStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Phi_a sends a real pair (d,delta) to the four observations (C3,C4,C5,C6)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-phi-injective-iff"),
                DeclarationHandle.Create(Module + ".phi_injective_iff"),
                H("Global injectivity classification"),
                StatementSource.FromAuthor(InjectivityStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every real a, Phi_a is injective on all real separation and variance-difference pairs if and only if a is nonzero. "
                    + "At a=0 the two distinct pairs (0,1) and (0,-1) have image (0,3,0,0); for nonzero a, equal observations force equal pairs."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For equal separations, C3 identifies the variance difference unless the separation is zero; at zero separation C6 and injectivity of the real cube give the same conclusion. "
                + "For unequal separations, homogeneity under (d,delta) ↦ (s d,s² delta) permits a nonzero scale of either sign making the separation difference two. "
                + "Write the separations as h+1 and h−1 and the variance differences as v+w and v−w. The third observation gives v=−a(h²+1/3)−hw. "
                + "When h=0 the fourth observation forces w=0, while the fifth would then require a(1+a²)=0. Thus h is nonzero.")),
            Paragraph(Text(
                "Put u=h², z=w/h, and A=a². The fourth observation becomes E=3u z²+2a(3u−1)z+R=0, where R=(1+3A)u+1−A. "
                + "The discriminant square identity gives A−3(1+A)u−3u²≥0. Since A>0 and u>0, it follows that u<1/3. "
                + "Let D=(1−u)(A−u), T=−15u²+15(1+A)u+8−7A, J=3u²−3(2+A)u+2A, and "
                + "K=9(1+5A)u³+15(2−3A−3A²)u²+(9−35A)u−5A(1−A). "
                + "The fifth and sixth observations, together with E=0, give 15Dz=aT and K+5a(3u+1)Jz=0.")),
            Paragraph(Text(
                "Polynomial combinations, without division by D, now give S=AuT²+10A(3u−1)TD+75RD²=0 and Q=3DK+A(3u+1)JT=0. "
                + "The exact identity S+5Q=2uW uses W=105u⁴+120(1+A)u³−15(13+16A+13A²)u²−10(1+A)(3+4A+3A²)u−9A(2−A+2A²). "
                + "On 0<u<1/3, the positive high-degree terms are at most (105/9+40(1+A))u². Their subtraction from the quadratic coefficient leaves "
                + "430/3+200A+195A²>0. The linear term is negative, and 2−A+2A²=(A−1)²+A²+A+1 is positive. Hence W<0, contradicting S=Q=0.")),
            Paragraph(Text(
                "For a fixed mixture weight 0<p<1/2, the polynomial parameter is a=1−2p and the common cumulant factor is b=p(1−p)>0. "
                + "The separation and variance-difference coordinates attached to the original five variables are d=(x1−x2)/(1−p), e=−x2/(1−p), "
                + "delta=y1−y2−y3, and gamma=−y3. The companion ManoleHoFiniteSum theorem proves the coefficient correspondence from its six finite-sum equations "
                + "to equality of all four observations and supplies the order-five witness. These are separate from this polynomial theorem. "
                + "At a=±1 these formulas still define a polynomial map, although division of mixture cumulants by b would no longer define them. "
                + "No probability domain beyond 0<p<1/2, statistical inverse rate, estimator rate, or uniform endpoint constant is asserted.")),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-prefix-collision"),
                DeclarationHandle.Create(Module + ".prefix_collision"),
                H("Collision of the first three observations"),
                StatementSource.FromAuthor(CollisionStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every nonzero real a there are two real pairs with separation difference exactly two and equal third, fourth and fifth observations. "
                    + "Two applications of the intermediate value theorem construct the collision; no variance positivity is imposed."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Write A=a²>0 and H(u)=A−3(1+A)u−3u². Since H(0)>0 and H(1/3)<0, continuity gives a root r with 0<r<1/3. "
                + "The equation H(r)=0 also gives r<A. Thus B(u)=(1−u)(A−u), the auxiliary polynomial previously denoted D, is positive on [0,r]. "
                + "For z=aT/(15B), the identity S=75B²E follows by polynomial expansion. Also S(0)=−5A²(1+A)<0. "
                + "At r, the completed-square identity 3rE=(3rz+a(3r−1))²−H(r) gives E≥0, hence S(r)≥0. "
                + "A second application of the intermediate value theorem gives a root u in (0,r], including the endpoint when S(r)=0.")),
            Paragraph(Text(
                "Set h=sqrt(u), z=aT/(15B), v=−a(u+1/3)−uz, and form d0=h+1, e0=h−1, delta0=v+hz, gamma0=v−hz. "
                + "The separation difference is two. The third discrepancy vanishes identically; the fourth is −4hE; "
                + "the fifth is (4/3)(15Bz−aT)+10a(1−u)E. Both E and 15Bz−aT vanish, so all three prefix observations coincide. "
                )),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-scale-c3"),
                DeclarationHandle.Create(Module + ".c3_scale"),
                H("Weighted homogeneity of C3"),
                StatementSource.FromAuthor(ScalingStatement(3)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all real a,d,delta,s, scaling d by s and delta by s² scales C3 by s^3. "
                    + "This public alias of the private scaling supplier is consumed by the analytic obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-scale-c4"),
                DeclarationHandle.Create(Module + ".c4_scale"),
                H("Weighted homogeneity of C4"),
                StatementSource.FromAuthor(ScalingStatement(4)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all real a,d,delta,s, scaling d by s and delta by s² scales C4 by s^4. "
                    + "This public alias of the private scaling supplier is consumed by the analytic obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-scale-c5"),
                DeclarationHandle.Create(Module + ".c5_scale"),
                H("Weighted homogeneity of C5"),
                StatementSource.FromAuthor(ScalingStatement(5)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all real a,d,delta,s, scaling d by s and delta by s² scales C5 by s^5. "
                    + "This public alias of the private scaling supplier is consumed by the analytic obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-cumulant-scale-c6"),
                DeclarationHandle.Create(Module + ".c6_scale"),
                H("Weighted homogeneity of C6"),
                StatementSource.FromAuthor(ScalingStatement(6)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all real a,d,delta,s, scaling d by s and delta by s² scales C6 by s^6. "
                    + "This public alias of the private scaling supplier is consumed by the analytic obstruction."))),
                DescribeRole.Theorem))));
}

