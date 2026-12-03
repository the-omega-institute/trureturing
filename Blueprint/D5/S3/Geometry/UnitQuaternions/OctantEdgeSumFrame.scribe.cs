using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantEdgeSumFrameDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The depth-three octant edge-sum frame has an exact square-product histogram "
            + "and a central integer quaternion product.",
        H("The depth-three octant edge-sum frame"),
        Blocks(
            Paragraph(Text("Start with the ordered coordinate unit vectors. For an ordered face (a,b,c), "
                + "set u=a+b, v=b+c and w=c+a. Its ordered children are (a,u,w), (u,b,v), "
                + "(w,v,c) and (u,v,w). Let F be the ordered list after three subdivisions and let V "
                + "be the list of distinct integer vertices in F. The construction uses the integer "
                + "sums directly. The finite question is posed at "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1385.")),
            Describe.Lean(
                DescribeId.Create("octant-universal-square-products"),
                DeclarationHandle.Create(Module + "claim"),
                H("Universal square edge-norm products"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("claim"), Sp, Iff, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("F"),
                    Comma, Sp, Call("IsSquare", Multiply(NormA, NormB)), Sp, Land, Sp,
                    Call("IsSquare", Multiply(NormB, NormC)), Sp, Land, Sp,
                    Call("IsSquare", Multiply(NormC, NormA))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a face t=(a,b,c), write A(t), B(t), C(t) for "
                    + "the squared norms of its three vertices. The claim asks whether all three "
                    + "products are squares in the natural numbers for every face in F."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-frame-certificate"),
                DeclarationHandle.Create(Module + "frame_certificate"),
                H("Face counts, positive edge dots and central product"),
                StatementSource.FromAuthor(Disp(Certificate())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("N is the increasing list of distinct squared vertex norms. "
                        + "P(F) checks that every face has strictly positive dots on the three edges "
                        + "AB, BC and CA. The three entries of H count faces with all three square "
                        + "edge-norm products, with at least one but fewer than three, and with none, "
                        + "respectively. Each square test uses the natural-number square root.")),
                    Paragraph(Text("The central leaf T takes the fourth child at each subdivision. "
                        + "Its three vertices are (2,3,3), (3,2,3) and (3,3,2). For each oriented edge "
                        + "from x to y, the integer quaternion factor has scalar part "
                        + "x·x+x·y and vector part x×y. The product Q multiplies the CA factor on the left "
                        + "of the BC and AB factors, in that order. Its scalar part Q₀ is nonzero, so the "
                        + "last equality gives squared vector length divided by squared scalar part "
                        + "equal to 32/79475. Interpreting the histogram as field degrees requires "
                        + "a theorem relating the edge square tests to round projective transport."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-nonsquare-witness"),
                DeclarationHandle.Create(Module + "result"),
                H("An edge with nonsquare product"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the first corner at all three subdivisions. The resulting "
                    + "face has vertices (1,0,0), (3,1,0) and (3,0,1). The first two squared norms "
                    + "are 1 and 10, whose product lies strictly between 3² and 4²."))),
                DescribeRole.Theorem))));

    private static Formula NormA => Call("A", F.Id("t"));
    private static Formula NormB => Call("B", F.Id("t"));
    private static Formula NormC => Call("C", F.Id("t"));

    private static Formula Numbers(params long[] values) => Seq(OpenBracket,
        CommaSeparated(values.Select(Num).ToArray()), CloseBracket);

    private static Formula CommaSeparated(params Formula[] values)
    {
        var items = new List<Formula> { values[0] };
        foreach (var value in values.Skip(1))
        {
            items.Add(Comma);
            items.Add(Sp);
            items.Add(value);
        }
        return Seq(items.ToArray());
    }

    private static Formula Component(int index) => Seq(F.Id("Q"), Underscore, Grp(Num(index)));

    private static Formula Square(Formula value) => Seq(value, Caret, Grp(Num(2)));

    private static Formula Certificate()
    {
        var frame = F.Id("F");
        var leaf = F.Id("T");
        var vectorSquare = Add(Add(Square(Component(1)), Square(Component(2))), Square(Component(3)));
        return new Formula.Aligned([
            Seq(Equal(Call("length", frame), Num(64)), Sp, Land, Sp,
                Equal(Call("length", F.Id("V")), Num(45)), Sp, Land),
            Seq(Equal(F.Id("N"), Numbers(1, 2, 5, 6, 10, 13, 14, 18, 21, 22)), Sp, Land),
            Seq(Equal(Call("P", frame), F.Id("true")), Sp, Land, Sp,
                Equal(F.Id("H"), Numbers(1, 21, 42)), Sp, Land),
            Seq(leaf, Sp, InMacro, Sp, frame, Sp, Land, Sp,
                Equal(Call("A", leaf), Num(22)), Sp, Land, Sp,
                Equal(Call("B", leaf), Num(22)), Sp, Land, Sp,
                Equal(Call("C", leaf), Num(22)), Sp, Land),
            Seq(Equal(F.Id("Q"), Seq(Open, Num(88), Sp, Cdot, Sp, Num(935), Comma, Sp,
                Num(88), Sp, Cdot, Sp, Num(8), Comma, Sp, Num(88), Sp, Cdot, Sp, Num(12),
                Comma, Sp, Num(88), Sp, Cdot, Sp, Num(12), Close)), Sp, Land),
            Equal(Multiply(Num(79475), Seq(Open, vectorSquare, Close)),
                Multiply(Num(32), Square(Component(0))))
        ]);
    }
}
