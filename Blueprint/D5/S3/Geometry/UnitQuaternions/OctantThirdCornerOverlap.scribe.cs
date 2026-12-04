using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantThirdCornerOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap.";
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula H = F.Id("h");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Integers = new Formula.Integers();
    private static readonly Formula Next = Add(N, Num(1));
    private static readonly Formula Pn = Fib(N);
    private static readonly Formula Qn = Fib(Next);
    private static readonly Formula BoundNum = Subtract(Multiply(Num(80), Sq(H)), Num(64));
    private static readonly Formula BoundDen = Subtract(Multiply(Num(81), Sq(H)), Num(64));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive integer height budget, a primitive consecutive Fibonacci address "
            + "attains the greatest squared normalized overlap of the specified depth-three "
            + "signed-frame probes in the fixed observer metric.",
        DefinitionDsl.H("Finite-height overlap in the signed depth-three corner plane"),
        Blocks(
            Paragraph(Text("Use the first repeated-corner branch at depth three of the integer "
                + "edge-sum subdivision of the positive coordinate octant. The fixed rational "
                + "metric has diagonal entries 1 and off-diagonal entries 1/4. The plane has "
                + "orthonormal basis e=(1,0,0), f=(-1,2,2)/3 in that metric. The child-to-parent "
                + "map fixes e and sends f to 4e+f. The ordered orthogonal probes are qe+pf "
                + "and −pe+qf, with signed coordinates. Their image coordinates are (q+4p,p) "
                + "and (4q−p,q). "
                + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395754782 "
                + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395816004")),
            Describe.Lean(
                DescribeId.Create("octant-corner-probe-height"), Handle("height"),
                DefinitionDsl.H("Squared height of an integer address"),
                StatementSource.FromAuthor(Disp(Seq(ForallPair, Comma, Sp,
                    Equal(Height(P, Q), Add(Sq(P), Sq(Q)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero address gives two linearly independent images. "
                    + "The image determinant in the specified ordered basis equals this height."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-corner-overlap-numerator"), Handle("overlapNum"),
                DefinitionDsl.H("Squared dot-product numerator"),
                StatementSource.FromAuthor(Disp(Seq(ForallPair, Comma, Sp,
                    Equal(Numerator(P, Q), Multiply(Num(16), Sq(Call("A", P, Q))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here A(p,q)=q²+4pq−p². The image dot product is 4A(p,q)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-corner-overlap-denominator"), Handle("overlapDen"),
                DefinitionDsl.H("Squared norm-product denominator"),
                StatementSource.FromAuthor(Disp(Seq(ForallPair, Comma, Sp,
                    Equal(Denominator(P, Q), Add(Sq(Height(P, Q)), Numerator(P, Q)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-dimensional Gram identity expresses the product "
                    + "of the squared image norms as the sum of the squared dot product and the "
                    + "squared determinant. The rational quotient K(p,q)=N(p,q)/D(p,q) is "
                    + "the squared normalized ray overlap for every nonzero address. "
                    + "The homogeneous image rays have rational representatives. Unit "
                    + "representatives use positive real square roots of their squared norms, "
                    + "and the signed normalized inner product is 4A(p,q)/√D(p,q). Its sign "
                    + "depends on the chosen orientations. Rationality here applies to K and "
                    + "the homogeneous coordinates. The same physical angle is preserved "
                    + "when the child metric is transported to the parent by the inverse map. "
                    + "The height budget uses primitive integer coordinates on this rational "
                    + "plane. A physical clock interpretation requires a separate law. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1396"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-corner-fibonacci-height"), Handle("fibHeight"),
                DefinitionDsl.H("Consecutive Fibonacci heights"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals,
                    Comma, Sp, Equal(FibHeight(N), Add(Sq(Pn), Sq(Qn)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Fibonacci numbers begin at F₀=0 and F₁=1. "
                    + "The coordinate step sends (p,q) to (q,p+q)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-corner-every-budget"), Handle("every_budget"),
                DefinitionDsl.H("Sharp primitive attainment for every positive integer budget"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Forall, Sp, B, Sp, InMacro, Sp, Naturals, Comma, Sp,
                        Num(0), Sp, Lt, Sp, B, Sp, Implies, Sp,
                        Exists, Sp, N, Sp, InMacro, Sp, Naturals, Comma),
                    Seq(FibHeight(N), Sp, Le, Sp, B, Sp, Lt, Sp, FibHeight(Next), Sp, Land, Sp,
                        Num(0), Sp, Lt, Sp, H, Sp, Land, Sp,
                        Open, Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                        F.Id("d"), Sp, Mid, Sp, Pn, Sp, Implies, Sp, F.Id("d"), Sp, Mid, Sp, Qn,
                        Sp, Implies, Sp, Equal(F.Id("d"), Num(1)), Close, Sp, Land),
                    Seq(Open, ForallPair, Comma, Sp, Open, P, Sp, Neq, Sp, Num(0), Sp, Lor, Sp,
                        Q, Sp, Neq, Sp, Num(0), Close, Sp, Implies, Sp,
                        Height(P, Q), Sp, Le, Sp, B, Sp, Implies),
                    Seq(Num(0), Sp, Lt, Sp, Denominator(P, Q), Sp, Land, Sp,
                        Multiply(Numerator(P, Q), BoundDen), Sp, Le, Sp,
                        Multiply(BoundNum, Denominator(P, Q)), Close, Sp, Land),
                    Seq(Equal(Numerator(Pn, Qn), BoundNum), Sp, Land, Sp,
                        Equal(Denominator(Pn, Qn), BoundDen), Sp, Land),
                    Equal(Multiply(Numerator(Pn, Qn), BoundDen),
                        Multiply(BoundNum, Denominator(Pn, Qn)))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Throughout the formula h=hₙ and the integer comparisons "
                        + "use the natural numbers by their canonical casts where required. "
                        + "The heights increase strictly, so h is the largest Fibonacci height "
                        + "within B. It is positive, so 81h²−64 is positive. The attaining "
                        + "pair has height h and gcd 1. Dividing the integer comparison by "
                        + "the positive denominators gives the maximum below over relatively "
                        + "prime integer pairs of positive height at most B in the stated plane. "
                        + "The same upper bound holds before imposing coprimality.")),
                    new DocumentBlock.DisplayFormula(new Formula.Aligned([
                        Seq(Forall, Sp, B, Sp, InMacro, Sp, Naturals, Comma, Sp, Num(0), Sp,
                            Lt, Sp, B, Sp, Implies, Sp, Equal(Call("Kmax", B),
                                new Formula.Fraction(BoundNum, BoundDen))),
                        Seq(Eq, Sp, Subtract(new Formula.Fraction(Num(80), Num(81)),
                            new Formula.Fraction(Num(64), Multiply(Num(81), BoundDen))))
                    ])),
                    Paragraph(Text("Write d=p²+pq−q². Signed descent excludes d=0 on nonzero "
                        + "addresses. Reduction modulo five gives |d|=1 or |d|≥4. "
                        + "In the first case sign change and quarter-turn reduce to the "
                        + "nonnegative unit solutions, whose reverse Fibonacci step "
                        + "descends to (0,1). Consecutive heights satisfy hₙ₊₁<3hₙ, so the "
                        + "second case also gives H(p,q)≤hₙ|d| under the cap. "
                        + "The difference of the integer cross products is "
                        + "64((hₙd)²−H(p,q)²). It vanishes at the consecutive Fibonacci pair, "
                        + "where |d|=1. "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7395902037 "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/1396#issuecomment-7396028566"))),
                DescribeRole.Theorem))));

    private static DeclarationHandle Handle(string name) => DeclarationHandle.Create(Module + name);
    private static Formula ForallPair => Seq(Forall, Sp, P, Comma, Q, Sp, InMacro, Sp, Integers);
    private static Formula Sq(Formula value) => new Formula.Power(value, Num(2));
    private static Formula Fib(Formula index) => new Formula.Subscript(F.Id("F"), index);
    private static Formula FibHeight(Formula index) => new Formula.Subscript(H, index);
    private static Formula Height(Formula p, Formula q) => Call("H", p, q);
    private static Formula Numerator(Formula p, Formula q) => Call("N", p, q);
    private static Formula Denominator(Formula p, Formula q) => Call("D", p, q);
}
