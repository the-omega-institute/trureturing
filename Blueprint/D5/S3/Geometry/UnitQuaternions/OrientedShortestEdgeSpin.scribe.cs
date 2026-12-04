using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OrientedShortestEdgeSpinDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For nonzero real triples with nonnegative dot product, the normalized directed Hamilton "
            + "factor carries the first unit direction to the second and minimizes the sign-independent "
            + "principal angle among all unit quaternions with that action. For three nonzero real "
            + "vertices with nonnegative consecutive dots, the cyclic product of the unit edge factors "
            + "has the same projective representability over every intermediate field between the "
            + "rationals and reals as the original Hamilton boundary. In the depth-three octant frame, "
            + "the natural-coordinate vertices give nonzero real rays with strictly positive edge dots, "
            + "and the least common projective field of the ordered unit products has rational degree 64.",
        H("Oriented shortest spins and the Hamilton boundary"),
        Blocks(
            Paragraph(Text("For real coordinate triples p and q, the directed Hamilton factor has "
                + "scalar part sqrt((p·p)(q·q)) + p·q and vector part p×q. For nonzero p and q "
                + "with nonnegative dot product, its scalar part and its norm are positive. Write "
                + "u=p/sqrt(p·p) and v=q/sqrt(q·q) for their unit directions, and R(p,q) "
                + "for the normalized factor. A pure quaternion has scalar coordinate zero and "
                + "imaginary coordinates given by its input triple.")),
            Paragraph(Text("The principal angle of a unit quaternion s is 2 arccos(|Re s|). "
                + "The absolute value makes the angle invariant under the choice of quaternion "
                + "sign. Boundary multiplication follows the orientation a to b to c to a, "
                + "with the a-to-b factor acting first on the right.")),
            Entry("principal-angle-range", "principalAngle_mem_Icc",
                "Range of the principal angle",
                Disp(Seq(Bind("s", RealQuaternion),
                    Angle(F.Id("s")), Sp, InMacro, Sp, Seq(OpenBracket, Num(0), Comma, Sp, Pi, CloseBracket))),
                "The formula lies between zero and pi for every real quaternion. On unit "
                    + "quaternions it gives the principal rotation angle in radians."),
            Entry("normalized-direction", "direction_unit", "The unit direction of a nonzero ray",
                Disp(Seq(Bind("p", RealTriple), ImpliesFrom(Nonzero("p")),
                    Equal(Dot(Call("direction", F.Id("p")), Call("direction", F.Id("p"))), Num(1)))),
                "The square of the positive normalizing length equals the dot product of the ray "
                    + "representative with itself."),
            Entry("positive-edge-scale", "edge_eq_pos_smul_shortestSpin",
                "The directed Hamilton factor and its normalization",
                Disp(Seq(Bind("p", "q", RealTriple), ImpliesFrom(EdgeConditions),
                    Positive(Call("edgeScale", F.Id("p"), F.Id("q"))), Sp, Land, Sp,
                    Equal(Call("edge", F.Id("p"), F.Id("q")),
                        Multiply(Call("edgeScale", F.Id("p"), F.Id("q")), EdgeSpin)))),
                "The scale is positive, so the unit representative has the orientation specified by "
                    + "the cross product p×q and the positive scalar coordinate of the original factor."),
            Entry("shortest-edge-spin", "shortestSpin_spec",
                "Minimum principal angle for a directed edge",
                Disp(new Formula.Aligned([
                    Seq(Bind("p", "q", RealTriple), ImpliesFrom(EdgeConditions)),
                    Seq(Let, F.Id("u"), Eq, Call("direction", F.Id("p")), Comma, Sp,
                        F.Id("v"), Eq, Call("direction", F.Id("q")), Comma, Sp,
                        F.Id("r"), Eq, EdgeSpin, LetIn),
                    Seq(Equal(Call("normSq", Rotor), Num(1)), Sp, Land, Sp, Positive(Call("Re", Rotor)),
                        Sp, Land, Sp, Equal(Conjugate(Rotor, Pure("u")), Pure("v")), Sp, Land),
                    Seq(Open, ExistsPositiveScale, Equal(Call("Im", Rotor),
                        Multiply(F.Id("k"), Paren(Cross(F.Id("u"), F.Id("v"))))), Close, Sp, Land),
                    Seq(Equal(Angle(Rotor), Call("arccos", Dot(F.Id("u"), F.Id("v")))), Sp, Land),
                    Seq(Bind("s", RealQuaternion), ImpliesFrom(Join(Unit("s"),
                        Equal(Conjugate(F.Id("s"), Pure("u")), Pure("v")))),
                        Angle(Rotor), Sp, Le, Sp, Angle(F.Id("s")))
                ])),
                "The aligned quaternion m equals 1 minus the product of the pure destination "
                    + "and pure start, in that order. It intertwines the pure directions and has "
                    + "squared norm 2(1 + u·v). If a unit s conjugates u to v, the real part of "
                    + "s times the conjugate of m equals 2 Re(s). Its absolute value is bounded "
                    + "by the norm of m, so |Re(s)| is at most Re(r). The arccosine is decreasing. "
                    + "For coincident directions the angle and the imaginary vector vanish."),
            Entry("forward-axis-tangent", "shortestSpin_axis_tangent", "The forward tangent direction",
                Disp(new Formula.Aligned([
                    Seq(Bind("p", "q", RealTriple), ImpliesFrom(EdgeConditions)),
                    Seq(Let, F.Id("u"), Eq, Call("direction", F.Id("p")), Comma, Sp,
                        F.Id("v"), Eq, Call("direction", F.Id("q")), LetIn),
                    Seq(ExistsPositiveScale, Equal(Cross(Call("Im", EdgeSpin), F.Id("u")),
                        Multiply(F.Id("k"), Paren(Seq(F.Id("v"), Sp, Minus, Sp,
                            Multiply(Paren(Dot(F.Id("u"), F.Id("v"))), F.Id("u")))))))
                ])),
                "Cross the imaginary vector with the start direction. The result is a positive "
                    + "multiple of the projection of the destination onto the tangent plane at the start."),
            Entry("shortest-boundary-unit", "shortestBoundary_normSq",
                "The ordered boundary is a unit quaternion",
                Disp(Seq(Bind("a", "b", "c", RealTriple), ImpliesFrom(TriangleConditions),
                    Equal(Call("normSq", BoundarySpin), Num(1)))),
                "The boundary spin is the c-to-a factor times the product of the b-to-c and a-to-b factors."),
            Entry("shortest-boundary-scale", "boundary_eq_pos_smul_shortestBoundary",
                "Positive scaling of the boundary",
                Disp(Seq(Bind("a", "b", "c", RealTriple), ImpliesFrom(TriangleConditions),
                    Exists, Sp, F.Id("k"), Colon, Sp, Real, Comma, Sp, Positive(F.Id("k")), Sp, Land, Sp,
                    Equal(Call("boundary", F.Id("a"), F.Id("b"), F.Id("c")),
                        Multiply(F.Id("k"), BoundarySpin)))),
                "The positive edge scales multiply because real scalars commute with Hamilton multiplication."),
            Entry("shortest-boundary-projective-coefficients", "boundary_coefficients_iff_shortestBoundary",
                "Projective coefficients under unit edge normalization",
                Disp(new Formula.Aligned([
                    Seq(Bind("K", Call("IntermediateField", Rational, Real)),
                        Bind("a", "b", "c", RealTriple), ImpliesFrom(TriangleConditions)),
                    Seq(Call("HasProjectiveCoefficients", F.Id("K"),
                            Call("boundary", F.Id("a"), F.Id("b"), F.Id("c"))),
                        Sp, Iff, Sp, Call("HasProjectiveCoefficients", F.Id("K"), BoundarySpin))
                ])),
                "Projective representability asks for a nonzero real scale that puts all four "
                    + "coordinates in K. The boundary scale is absorbed into that real factor."),
            Paragraph(Text("The frame is the ordered list of faces after three edge-sum subdivisions "
                + "of the coordinate octant. Its vertices have natural-number coordinates, embedded "
                + "first in the rationals and then in the reals. Write a, b and c for these real "
                + "coordinates on a face t. Write B(t) for their ordered unit boundary and K(t) "
                + "for the field generated by their three positive pair-norm radicals.")),
            Entry("frame-positive-dots", "frame_edge_dots_pos", "Strictly positive dots on frame faces",
                Disp(Seq(Bind("t", F.Id("Triangle")),
                    ImpliesFrom(InFrame), Join(Positive(Dot(F.Id("a"), F.Id("b"))),
                        Positive(Dot(F.Id("b"), F.Id("c"))), Positive(Dot(F.Id("c"), F.Id("a")))))),
                "Each listed face has positive dot product on all three directed edges, which also "
                    + "implies that all three real vertex vectors are nonzero."),
            Entry("frame-boundary-scale", "hamiltonBoundary_eq_pos_smul_frameShortestBoundary",
                "Positive scaling on the depth-three frame",
                Disp(Seq(Bind("t", F.Id("Triangle")), ImpliesFrom(InFrame), ExistsPositiveScale,
                    Equal(Call("hamiltonBoundary", F.Id("t")), Multiply(F.Id("k"), FrameBoundary)))),
                "Membership in the frame supplies the three strictly positive dots and nonzero "
                    + "vertices needed for the positive scaling of the ordered boundary."),
            Entry("frame-projective-histogram", "frame_shortestBoundary_field_histogram",
                "Least fields of individual frame boundaries",
                Disp(new Formula.Aligned([
                    Seq(Paren(Seq(Bind("t", F.Id("Triangle")), ImpliesFrom(InFrame),
                        Bind("K", RealField), Paren(Seq(Call("K", F.Id("t")), Sp, Le, Sp, F.Id("K"),
                            Sp, Iff, Sp, Call("HasProjectiveCoefficients", F.Id("K"), FrameBoundary))))), Sp, Land),
                    Seq(Equal(Call("length", F.Id("frame")), Num(64)), Sp, Land, Sp,
                        Equal(Call("counts", List(1, 2, 4)), List(1, 21, 42)))
                ])),
                "For each degree in the displayed list, the count is the number of frame entries "
                    + "whose field K(t) has that degree over the rationals. Positive boundary scaling "
                    + "transfers the existing radical-field criterion and its counts to the unit products."),
            Entry("frame-common-projective-field", "frame_common_shortestBoundary_field",
                "The least common field of the frame boundaries",
                Disp(new Formula.Aligned([
                    Seq(Paren(Seq(Bind("K", RealField), Paren(Seq(F.Id("L"), Sp, Le, Sp, F.Id("K"),
                        Sp, Iff, Sp, Bind("t", F.Id("Triangle")), ImpliesFrom(InFrame),
                        Call("HasProjectiveCoefficients", F.Id("K"), FrameBoundary))))), Sp, Land),
                    Equal(Seq(Grp(), OpenBracket, F.Id("L"), Colon, Rational, CloseBracket), Num(64))
                ])),
                "Here L is generated over the rationals by the square roots of the primes 2, 3, "
                    + "5, 7, 11 and 13. It is the least intermediate field over which all the frame "
                    + "boundaries are projectively representable."))));

    private static DocumentBlock Entry(string id, string name, string heading, Formula display, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(heading),
            StatementSource.FromAuthor(display), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))), DescribeRole.Theorem);

    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Rational => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula RealQuaternion => Seq(Mathbb, Grp(F.Id("H")), OpenBracket, Real, CloseBracket);
    private static Formula RealTriple => Seq(Real, Caret, Grp(Num(3)));
    private static Formula EdgeSpin => Call("R", F.Id("p"), F.Id("q"));
    private static Formula BoundarySpin => Call("shortestBoundary", F.Id("a"), F.Id("b"), F.Id("c"));
    private static Formula EdgeConditions => Join(Nonzero("p"), Nonzero("q"), DotNonnegative("p", "q"));
    private static Formula TriangleConditions => Join(Nonzero("a"), Nonzero("b"), Nonzero("c"),
        DotNonnegative("a", "b"), DotNonnegative("b", "c"), DotNonnegative("c", "a"));

    private static Formula Bind(string a, Formula type) => Bind([F.Id(a)], type);
    private static Formula Bind(string a, string b, Formula type) => Bind([F.Id(a), F.Id(b)], type);
    private static Formula Bind(string a, string b, string c, Formula type) =>
        Bind([F.Id(a), F.Id(b), F.Id(c)], type);
    private static Formula Bind(Formula[] variables, Formula type) =>
        Seq(Forall, Sp, Seq(variables.SelectMany((v, i) => i == 0 ? new[] { v } : [Comma, Sp, v]).ToArray()),
            Colon, Sp, type, Comma, Sp);

    private static Formula Join(params Formula[] terms) =>
        Seq(terms.SelectMany((t, i) => i == 0 ? new[] { t } : [Sp, Land, Sp, t]).ToArray());

    private static Formula ImpliesFrom(Formula hypothesis) =>
        Seq(Open, hypothesis, Close, Sp, Implies, Sp);
    private static Formula Nonzero(string a) => Seq(F.Id(a), Sp, Neq, Sp, Num(0));
    private static Formula Positive(Formula a) => Seq(Num(0), Sp, Lt, Sp, a);
    private static Formula DotNonnegative(string a, string b) =>
        Seq(Num(0), Sp, Le, Sp, F.Id(a), Sp, Cdot, Sp, F.Id(b));
    private static Formula Unit(string s) => Equal(Call("normSq", F.Id(s)), Num(1));
    private static Formula Angle(Formula s) => Call("angle", s);
    private static Formula Pure(string p) => Call("pure", F.Id(p));
    private static Formula Let => Seq(Operatorname, Grp(F.Id("let")), Sp);
    private static Formula LetIn => Seq(Sp, Operatorname, Grp(F.Id("in")));
    private static Formula Rotor => F.Id("r");
    private static Formula FrameBoundary => Call("B", F.Id("t"));
    private static Formula RealField => Call("IntermediateField", Rational, Real);
    private static Formula InFrame => Seq(F.Id("t"), Sp, InMacro, Sp, F.Id("frame"));
    private static Formula ExistsPositiveScale =>
        Seq(Exists, Sp, F.Id("k"), Colon, Sp, Real, Comma, Sp, Positive(F.Id("k")), Sp, Land, Sp);
    private static Formula Dot(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula Cross(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Paren(Formula a) => Seq(Open, a, Close);
    private static Formula List(params int[] values) =>
        Seq(OpenBracket, Seq(values.SelectMany((n, i) =>
            i == 0 ? new[] { Num(n) } : [Comma, Sp, Num(n)]).ToArray()), CloseBracket);
    private static Formula Conjugate(Formula s, Formula p) =>
        Multiply(Multiply(s, p), Seq(Overline, Grp(s)));
}
