using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantFrameProjectiveFieldsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 64 octant boundary rotations have projective coefficient fields of degrees "
            + "1, 2 and 4. Their least common coefficient field has degree 64.",
        H("Projective coefficient fields of the octant frame"),
        Blocks(
            Paragraph(Text("Let T be the ordered list of leaves after three integer edge-sum "
                + "subdivisions of the positively oriented coordinate triangle. An ordered face "
                + "(a,b,c) has children (a,u,w), (u,b,v), (w,v,c) and (u,v,w), where "
                + "u=a+b, v=b+c and w=c+a. For t=(a,b,c), write A(t), B(t) and C(t) for "
                + "the squared norms of a, b and c. The construction comes from the integer "
                + "subdivision lab in Section 30.11. The public calculation is associated with "
                + "Appendix G.8 of Omega Unification. "
                + "https://github.com/the-omega-institute/trureturing-books/blob/"
                + "6b00bf5edbd2b203630f1a3a782369e8b0c23cac/books/quantum-geometry/viz/"
                + "octant-lmax-three-prime-gap-throat-sandbox/main.js#L195 "
                + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7392356016 "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1385")),
            Describe.Lean(
                DescribeId.Create("octant-hamilton-boundary"),
                DeclarationHandle.Create(Module + "hamiltonBoundary"),
                H("Directed Hamilton boundary"),
                StatementSource.FromAuthor(Disp(Seq(FaceQuantifier, Comma, Sp, Equal(Boundary,
                    Multiply(Edge("c", "a"), Seq(Open,
                        Multiply(Edge("b", "c"), Edge("a", "b")), Close)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write a(t), b(t) and c(t) for the ordered vertices. The real quaternion E(x,y) has scalar "
                    + "part the square root of the product of the squared norms plus x·y, "
                    + "and vector part x×y. The square root is the nonnegative real root. "
                    + "The factors act along AB, BC and CA in that order. Their scalar parts "
                    + "are positive on the frame. Positive division by the quaternion norm "
                    + "gives the unit lift of each short-edge rotation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-face-radical-field"),
                DeclarationHandle.Create(Module + "faceField"),
                H("Radical field of a face"),
                StatementSource.FromAuthor(Disp(Seq(FaceQuantifier, Comma, Sp,
                    Equal(FaceField, Adjoin(Root(Multiply(Norm("A"), Norm("B"))),
                        Root(Multiply(Norm("B"), Norm("C"))),
                        Root(Multiply(Norm("C"), Norm("A")))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoin the three real edge radicals to the rational "
                    + "image in the reals. All three radicals are positive on the frame."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-six-prime-field"),
                DeclarationHandle.Create(Module + "sixPrimeField"),
                H("The six-prime field"),
                StatementSource.FromAuthor(Disp(Equal(F.Id("K"), Adjoin(
                    Root(Num(2)), Root(Num(3)), Root(Num(5)), Root(Num(7)), Root(Num(11)), Root(Num(13)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The generators of K are the positive real roots of "
                    + "the six distinct primes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-projective-field-histogram"),
                DeclarationHandle.Create(Module + "projective_field_histogram"),
                H("Least field of each face and the degree histogram"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Open, LeafQuantifier, Comma, Sp, FieldQuantifier, Comma, Sp,
                        FaceField, Sp, Le, Sp, F.Id("F"), Sp, Iff, Sp,
                        HasCoefficients(F.Id("F")), Close, Sp, Land),
                    Seq(Equal(Call("length", F.Id("T")), Num(64)), Sp, Land, Sp,
                        Equal(Seq(OpenBracket, Call("n", Num(1)), Comma, Sp, Call("n", Num(2)),
                            Comma, Sp, Call("n", Num(4)), CloseBracket),
                            Seq(OpenBracket, Num(1), Comma, Sp, Num(21), Comma, Sp, Num(42), CloseBracket)))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here F ranges over all real intermediate fields over the "
                        + "rationals, ordered by inclusion. P(F,q) means that q is nonzero and "
                        + "there exists a nonzero real scalar whose product with q has all four "
                        + "coordinates in the underlying real subfield of F. The count n(d) is "
                        + "the length of T filtered by rational vector-space dimension d of L(t).")),
                    Paragraph(Text("Divide the boundary by twice the product of the norms of b "
                        + "and c. The resulting representative has vector part det(a,b,c) times a. "
                        + "This vector has a nonzero rational coordinate on each leaf. Dividing "
                        + "by that coordinate fixes the projective scaling and reduces field "
                        + "membership to membership of the scalar "
                        + "A√(BC)+(a·b)√(CA)+(b·c)A+(c·a)√(AB). The finite frame has nonzero determinants, positive "
                        + "norms and strictly positive edge dots. Subtracting the rational term "
                        + "(b·c)A leaves s=x+y+z, a sum of three positive terms with rational "
                        + "squares and rational product xyz. The identity "
                        + "2(s+xyz/x²)x=s²+x²−y²−z² recovers x because the denominator is positive. "
                        + "The cyclic identities recover the other terms. Dividing by the nonzero "
                        + "rational coefficients recovers the three radicals even if their square "
                        + "classes coincide.")),
                    Paragraph(Text("The three edge products define classes of nonzero rationals "
                        + "modulo squares. Their product is (ABC)². They span dimension zero "
                        + "when all are trivial, dimension one when some but not all are trivial, "
                        + "and dimension two when none is trivial. An integer square test suffices "
                        + "because a positive integer that is a rational square is an integer square. "
                        + "The corresponding field degrees are 1, 2 and 4."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-common-projective-field"),
                DeclarationHandle.Create(Module + "common_projective_field"),
                H("Least common field and its degree"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Open, FieldQuantifier, Comma, Sp, F.Id("K"), Sp, Le, Sp, F.Id("F"),
                        Sp, Iff, Sp, Open, LeafQuantifier, Comma, Sp,
                        HasCoefficients(F.Id("F")), Close, Close, Sp, Land),
                    Equal(Call("degree", F.Id("K")), Num(64))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The field K is contained in F exactly when every boundary "
                        + "in the frame has projective coefficients over F. Thus K is the "
                        + "compositum of the face fields. The degree is the dimension over the rationals.")),
                    Paragraph(Text("The edge norm pairs connect the unit squared norm to every "
                        + "other squared norm in the frame. At each step, dividing the edge "
                        + "radical by the known positive root gives the root of the other squared "
                        + "norm. The squared norms are 1, 2, 5, 6, 10, 13, 14, 18, 21 and 22. Their radicals generate K. Every nonempty subset product of the six "
                        + "distinct primes is squarefree and greater than one, so it is a "
                        + "nonsquare in the rationals. This is the square-class independence "
                        + "condition that makes each successive adjunction double the degree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-universal-rational-coefficients"),
                DeclarationHandle.Create(Module + "claim"),
                H("Universal rational projective coefficients"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Sp, Iff, Sp,
                    LeafQuantifier, Comma, Sp, HasCoefficients(Perp)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bottom intermediate field is the rational image "
                    + "in the reals. The claim requires a rational projective representative "
                    + "for every leaf. The rescaling in P may depend on the leaf."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-rational-projective-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Universal rational representability fails"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If all 64 leaves permitted rational projective coordinates, "
                    + "their least fields would have total rational dimension 64. The actual "
                    + "profile instead gives 1 × 1 + 21 × 2 + 42 × 4 = 211. Therefore the "
                    + "universal rational representation fails. The first-corner example "
                    + "from the octant mesh gives a specific edge with radical √10."))),
                DescribeRole.Theorem))));

    private static Formula FaceQuantifier =>
        Seq(Forall, Sp, F.Id("t"), Colon, Sp, F.Id("Triangle"));

    private static Formula LeafQuantifier =>
        Seq(Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("T"));

    private static Formula FieldQuantifier =>
        Seq(Forall, Sp, F.Id("F"), Colon, Sp, Call("IntermediateField",
            Seq(Mathbb, Grp(F.Id("Q"))), Seq(Mathbb, Grp(F.Id("R")))));

    private static Formula Boundary => Call("H", F.Id("t"));
    private static Formula FaceField => Call("L", F.Id("t"));
    private static Formula HasCoefficients(Formula field) => Call("P", field, Boundary);
    private static Formula Edge(string from, string to) => Call("E",
        Call(from, F.Id("t")), Call(to, F.Id("t")));
    private static Formula Norm(string label) => Call(label, F.Id("t"));
    private static Formula Root(Formula radicand) => Seq(Sqrt, Grp(radicand));

    private static Formula Adjoin(params Formula[] generators)
    {
        var items = new List<Formula> { Mathbb, Grp(F.Id("Q")), Open, generators[0] };
        foreach (var generator in generators.Skip(1))
        {
            items.Add(Comma);
            items.Add(Sp);
            items.Add(generator);
        }

        items.Add(Close);
        return Seq(items.ToArray());
    }
}
