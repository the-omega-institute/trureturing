using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class ManoleHoFiniteSumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/ManoleHoFiniteSum";
    private static readonly LibraryNoteRef OriginalSource =
        LibraryNoteRef.Create("D5/L/Asymptotics/manoleho2020twocomponent");
    private static readonly LibraryNoteRef MomentSource =
        LibraryNoteRef.Create("D5/L/Asymptotics/kalaimoitravaliant2010twogaussians");
    private static Formula V(string name) => F.Id(name);
    private static Formula Real => Seq(Mathbb, Grp(V("R")));
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula Pair(Formula x, Formula y) => Par(Seq(x, Comma, Sp, y));
    private static Formula At(string name, params Formula[] xs) => new Formula.Apply(V(name), [.. xs]);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Some(Formula x, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Eqn(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
    private static Formula And(Formula x, Formula y) => Seq(Par(x), Sp, Land, Sp, Par(y));
    private static Formula Imp(Formula x, Formula y) => Seq(Par(x), Sp, To, Sp, Par(y));
    private static Formula Add(Formula x, Formula y) => Par(Seq(x, Sp, Plus, Sp, y));
    private static Formula Sub(Formula x, Formula y) => Par(Seq(x, Sp, Minus, Sp, y));
    private static Formula Mul(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);
    private static Formula Pow(Formula x, Formula n) => new Formula.Power(Par(x), n);
    private static Formula Fact(Formula x) => Seq(x, Bang);
    private static Formula Index(string x, byte i) => new Formula.Subscript(V(x), D(i));
    private static Formula X1 => Index("x", 1);
    private static Formula X2 => Index("x", 2);
    private static Formula Y1 => Index("y", 1);
    private static Formula Y2 => Index("y", 2);
    private static Formula Y3 => Index("y", 3);
    private static Formula Tuple => Par(Seq(X1, Comma, Sp, X2, Comma, Sp, Y1, Comma, Sp, Y2, Comma, Sp, Y3));
    private static Formula Five(Formula body) => All(X1, Real, All(X2, Real,
        All(Y1, Real, All(Y2, Real, All(Y3, Real, body)))));
    private static Formula Nonzero => Seq(X1, Sp, Neq, Sp, D(0), Sp, Lor, Sp,
        Y1, Sp, Neq, Sp, D(0), Sp, Lor, Sp, Y2, Sp, Neq, Sp, D(0));
    private static Formula Trivial => And(Eqn(X1, D(0)), And(Eqn(Y1, D(0)), Eqn(Y2, D(0))));
    private static Formula System(byte r) => All(V("ell"), Nat, Imp(
        And(Seq(D(1), Sp, Leq, Sp, V("ell")), Seq(V("ell"), Sp, Leq, Sp, D(r))),
        Eqn(At("F", D(r), V("ell"), V("p"), Tuple), D(0))));

    private static Formula AStatement()
    {
        var a1 = Index("alpha", 1); var a2 = Index("alpha", 2);
        var b1 = Index("beta", 1); var b2 = Index("beta", 2);
        var count = Add(a1, a2);
        var predicate = And(Eqn(Add(Add(a1, b1), Add(Mul(D(2), a2), Mul(D(2), b2))), V("ell")),
            And(Seq(D(1), Sp, Leq, Sp, count), And(Seq(count, Sp, Leq, Sp, V("r")),
                Seq(Add(b1, b2), Sp, Leq, Sp, Sub(V("r"), count)))));
        return Disp(All(V("r"), Nat, All(V("ell"), Nat, All(a1, Nat, All(a2, Nat,
            All(b1, Nat, All(b2, Nat, Seq(Pair(Pair(a1, a2), Pair(b1, b2)), Sp, InMacro, Sp,
                At("A", V("r"), V("ell")), Sp, Iff, Sp, predicate))))))));
    }

    private static Formula BStatement()
    {
        var a1 = Index("alpha", 1); var a2 = Index("alpha", 2);
        return Disp(All(V("r"), Nat, All(V("ell"), Nat, All(a1, Nat, All(a2, Nat,
            Seq(Pair(a1, a2), Sp, InMacro, Sp, At("B", V("r"), V("ell")), Sp, Iff, Sp,
                And(Eqn(Add(a1, Mul(D(2), a2)), V("ell")),
                    And(Seq(D(1), Sp, Leq, Sp, Add(a1, a2)), Seq(Add(a1, a2), Sp, Leq, Sp, V("r"))))))))));
    }

    private static Formula FStatement()
    {
        var a1 = Index("alpha", 1); var a2 = Index("alpha", 2);
        var b1 = Index("beta", 1); var b2 = Index("beta", 2);
        var c = V("c"); var q = V("q");
        var numeratorA = Mul(Mul(Mul(Mul(Mul(Pow(c, a1), Pow(Add(c, D(1)), b1)),
            Pow(Seq(Minus, X1), a1)), Pow(X2, b1)), Pow(Y2, a2)), Pow(Y3, b2));
        var denominatorA = Mul(Mul(Mul(Mul(Pow(D(2), Add(a2, b2)), Fact(a1)), Fact(a2)), Fact(b1)), Fact(b2));
        var sumA = Seq(new Formula.Subscript(Sum, Seq(Pair(Pair(a1, a2), Pair(b1, b2)), Sp,
            InMacro, Sp, At("A", V("r"), V("ell")))), Sp, new Formula.Fraction(numeratorA, denominatorA));
        var sumB = Seq(new Formula.Subscript(Sum, Seq(Pair(a1, a2), Sp, InMacro, Sp,
            At("B", V("r"), V("ell")))), Sp, new Formula.Fraction(Mul(Pow(X1, a1), Pow(Y1, a2)),
                Mul(Mul(Pow(D(2), a2), Fact(a1)), Fact(a2))));
        return Disp(All(V("r"), Nat, All(V("ell"), Nat, All(V("p"), Real, All(q, Real, All(c, Real,
            Five(Imp(And(Eqn(q, Sub(D(1), V("p"))), Eqn(c, new Formula.Fraction(V("p"), q))),
                Eqn(At("F", V("r"), V("ell"), V("p"), Tuple), Add(Mul(q, sumA), Mul(V("p"), sumB))))))))));
    }

    private static Formula TheoremStatement()
    {
        var lower = Some(X1, Real, Some(X2, Real, Some(Y1, Real, Some(Y2, Real, Some(Y3, Real,
            And(Nonzero, System(5)))))));
        var upper = Five(Imp(System(6), Trivial));
        return Disp(All(V("p"), Real, Imp(And(Seq(D(0), Sp, Lt, Sp, V("p")),
            Seq(V("p"), Sp, Lt, Sp, new Formula.Fraction(D(1), D(2)))), And(lower, upper))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact original Manole--Ho finite sums, their order-five witness and order-six identification.",
        H("Original finite-sum order exactly six"),
        Blocks(
            Paragraph(Text("The source is Manole and Ho, arXiv:2006.00704v1, Section 2.1, equation (2.2), "
                + "with the nontriviality convention stated there and the lower witness of Appendix B.2. "
                + "All five coordinates are real; x2 and y3 are unrestricted. No variance positivity is assumed.")),
            Describe.Lean(DescribeId.Create("manole-ho-index-a"), DeclarationHandle.Create(Module + ".A"),
                H("First exact index set"), StatementSource.FromAuthor(AStatement()), AssessedProvenance.FromLiterature(OriginalSource),
                Blocks(Paragraph(Text("All indices are natural. The finite enclosing rectangle adds no restriction: "
                    + "the weighted degree bounds each linear index by ell and each quadratic index by ell/2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("manole-ho-index-b"), DeclarationHandle.Create(Module + ".B"),
                H("Second exact index set"), StatementSource.FromAuthor(BStatement()), AssessedProvenance.FromLiterature(OriginalSource),
                Blocks(Paragraph(Text("The source upper bound on alpha1+alpha2 is retained."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("manole-ho-finite-sum"), DeclarationHandle.Create(Module + ".F"),
                H("Original finite sum"), StatementSource.FromAuthor(FStatement()), AssessedProvenance.FromLiterature(OriginalSource),
                Blocks(Paragraph(Text("Every power and factorial denominator is interpreted in the reals. "
                    + "For 1≤ell≤r, the weighted degree also implies that the total ordinary index sum is at most r."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("manole-ho-nontrivial"), DeclarationHandle.Create(Module + ".Nontrivial"),
                H("Source nontriviality"), StatementSource.FromAuthor(Disp(Five(Seq(At("Nontrivial", Tuple), Sp, Iff, Sp, Nonzero)))),
                AssessedProvenance.FromLiterature(OriginalSource), Blocks(Paragraph(Text("Only x1, y1 and y2 determine nontriviality."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("manole-ho-order-exactly-six"), DeclarationHandle.Create(Module + ".original_order_exactly_six"),
                H("Both original clauses"), StatementSource.FromAuthor(TheoremStatement()), AssessedProvenance.FromRepo(MomentSource),
                Blocks(Paragraph(Text("The exhibited order-five tuple is (0,0,1,−p/(1−p),(1+p/(1−p))/2). "
                    + "The order-six conclusion is exactly x1=y1=y2=0, for every p in the entire open interval."))), DescribeRole.Theorem),
            Paragraph(Text("Kalai, Moitra and Valiant, Efficiently Learning Mixtures of Two Gaussians, "
                + "Theorem 4 in the author-hosted full version, provide an older six-moment identification supplier. "
                + "A common positive variance shift converts the signed source coordinates to actual mixtures. "
                + "The theorem applies to distinct internal component pairs after a common scaling; if either pair coalesces, "
                + "the vanishing third and fourth cumulants force the other pair to coalesce as well. "
                + "Unequal fixed weights then determine the labels. The present source gives a repository-derived algebraic proof "
                + "through the all-real classifier, with no independent novelty claim for this positive-weight interval conclusion. "
                + "The separate all-real asymmetry extension is outside the positive-weight literature theorem.")),
            Paragraph(Text("The coefficient bridge evaluates the finite sums in degrees one through six. "
                + "Writing c=p/(1−p), the resulting ell! F is the difference of the raw polynomial moments of "
                + "p·(x1,y1)+(1−p)·((c+1)x2−c x1,y2+y3) and p·(0,0)+(1−p)·((c+1)x2,y3). "
                + "Here a component (u,v) denotes polynomial moments: m0=1, m1=u, m2=u²+v, m3=u³+3uv, "
                + "m4=u⁴+6u²v+3v², m5=u⁵+10u³v+15uv² and m6=u⁶+15u⁴v+45u²v²+15v³. "
                + "This is an algebraic definition valid for every signed real v.")),
            Paragraph(Text("Both means are x2. The binomial shift by x2 preserves equality of all six moments. "
                + "Set d=(x1−x2)/(1−p), e=−x2/(1−p), delta=y1−y2−y3, gamma=−y3, "
                + "V=p y1+(1−p)(y2+y3) and W=(1−p)y3. The centered component means are ((1−p)d,−pd) "
                + "and ((1−p)e,−pe); the centered component variances are (V+(1−p)delta,V−p delta) "
                + "and (W+(1−p)gamma,W−p gamma). All eight scalar correspondences are supplied in the source.")),
            Paragraph(Text("For centered moments, k3=m3, k4=m4−3m2², k5=m5−10m2 m3 and "
                + "k6=m6−15m2 m4−10m3²+30m2³. Their polynomial expansions are p(1−p) Cj(1−2p,d,delta), "
                + "and similarly for (e,gamma). Cancellation is valid since p(1−p) is nonzero. "
                + "The saved phi_injective_iff is applied at 1−2p≠0 to obtain d=e and delta=gamma. "
                + "These imply x1=0 and y1=y2; the original second moment then gives y1=y2=0. "
                + "No variable branch is removed by dividing by a coordinate.")),
            Paragraph(Text("The Lean implementation, its imported classifier, and the Reg mirror are source-only and uncompiled. "
                + "The Reg proof record supplies the complete source equivalence, whole-family variation, sensitivity and observational dependence. "
                + "Its function-valued readout still needs an exact raw source selection for the two separately scoped finite-sum clauses, "
                + "followed by scoped compilation and binding assessment. No declared_validated status or original-event settlement is asserted. "
                + "The unfinished audit is associated with https://github.com/the-omega-institute/trureturing/issues/38745.")))));
}
