using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class IntensityRectangleMinimaxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How far apart must two independently installed intensity catalogues remain on four phase addresses?",
        H("Short-arc midpoint and the four-corner error"),
        Blocks(
            Paragraph(Text("Choose two arc lengths d,s in [0,1/2] turns. At the four addresses the phase difference D takes values 0,d and the phase sum S takes values 0,s, in every combination. Use phases (D+S)/2 and (S−D)/2 for the first and second catalogues. Install them at offsets t,u and read sin²(π(t+φ)) and sin²(π(u+ψ)) respectively. Write W(t,u) for the largest absolute discrepancy among the four addresses.")),
            Describe.Lean(DescribeId.Create("intensity-rectangle-minimax"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/IntensityRectangleMinimax.rectangle_discrepancy_minimum"),
                H("The exact minimax discrepancy and compatible noise"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("H"), Open, F.Id("p"), Close, Sp, Implies, Sp,
                    F.Id("L"), Open, F.Id("W"), Comma, F.Id("p"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For the rectangle p=(d,s) in the stated range, set g=sin(πd/2)sin(πs/2). The law L says that g≤W(t,u) for every installation pair, with equality at t=−(d+s)/4 and u=(d−s)/4. For fixed offsets t,u there exists a common real array within η of both readings at every address exactly when W(t,u)≤2η. There exist offsets and such a common array exactly when g≤2η.")),
                    Paragraph(Text("The difference of squared sines is the product of the sine of the angular difference and the sine of the angular sum. Write A=u−t and B=−u−t. The maximum factors into the larger of |sin(π(D−A))| at the two D endpoints times the larger of |sin(π(S−B))| at the two S endpoints. When the endpoints are separated by d, the sum of the squared endpoint sines is 1−cos(πd)cos(2πA−πd). Since cos(πd)≥0, their maximum is at least sin(πd/2). At A=d/2 both attain this bound. Taking B=s/2 gives the simultaneous minimum.")),
                    Paragraph(Text("If each observed value differs from both predicted intensities by at most η, their discrepancy is at most 2η. Conversely the arithmetic mean of the two optimal readings at each address attains half their difference. For d=s=1/2 the discrepancy is exactly 1/2 and the smallest common per-side noise radius is 1/4. A zero arc length gives zero minimum."))),
                DescribeRole.Theorem))));
}
