using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class SphericalClockInverseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can the legs of an obtuse right spherical route vary within a measured clock and endpoint-angle rectangle?",
        H("Recovering ordered spherical legs from the clock and endpoint angle"),
        Blocks(
            Paragraph(Text("Let P≥Q be the ordered angular lengths on the two sides of a right spherical route. The clock measures L=P+Q. In a frame centered at the right bend, the endpoints have coordinates (cos P,sin P,0) and (cos Q,0,sin Q), so their dot product is cos P cos Q. The central angle η is its principal arccosine. The theorem takes these scalar observations as its inputs, with π/2<Q≤P<π. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7334526376")),
            Describe.Lean(DescribeId.Create("inverse"), DeclarationHandle.Create(Prefix+"inverse_order"),
                H("Exact recovery and strict order of the two legs"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("D"),Sp,Eq,Sp,F.Id("P"),Sp,Minus,Sp,F.Id("Q")))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The product-to-sum formula gives cos(P−Q)=2 cos η−cos L. Thus D=arccos(2 cos η−cos L), and the recovered lengths are (L+D)/2 and (L−D)/2. Ordering chooses a label even as P=Q. Increasing either observed coordinate while the other does not decrease strictly raises the longer leg and strictly lowers the shorter leg. Indeed, cos L increases on this clock branch, and cos η decreases. This orders D and hence P. If Q also increased, both leg cosines would become more negative and their product would increase, contradicting the order of η. The signs used here come from both legs being obtuse."))), DescribeRole.Theorem),
            Paragraph(Text("Let two admissible routes l and u realize the lower-left and upper-right data corners. A candidate route belongs to the observation box when both of its readings lie between their corresponding corner readings. The lower-left corner has the smallest P and largest Q. The upper-right corner has the largest P and smallest Q.")),
            Describe.Lean(DescribeId.Create("box"), DeclarationHandle.Create(Prefix+"sharp_box"),
                H("Attained coordinate extremes and sharp uniform error"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("R"),Sp,Eq,Sp,new Formula.Fraction(F.Id("W"),Num(2))))),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Write W for the larger of the two full coordinate widths, Pᵤ−Pₗ and Qₗ−Qᵤ. The coordinatewise midpoint has error at most R=W/2 in the maximum norm for every admissible candidate. Both extremal routes lie in the box. Any competing estimate lies at distance at least R from one of them, so a uniform bound r is attainable exactly when R≤r. This argument needs only realizability of the two diagonal corners. The competing estimate may be any pair of real coordinates. The local derivative, equal-leg square-root sensitivity and high-zero limits are developed separately in the source."))), DescribeRole.Theorem))));
}
