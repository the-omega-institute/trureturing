using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantEdgeSumFrameDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A depth-three corner edge has nonsquare squared-norm product.",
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

}
