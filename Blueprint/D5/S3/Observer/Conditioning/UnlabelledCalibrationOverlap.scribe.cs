using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class UnlabelledCalibrationOverlapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can the whole set of matched catalogue ranks be recovered from local unordered subset signatures?",
        H("Recovering globally matched catalogue ranks"),
        Blocks(
            Paragraph(Text("Two finite rank sets I and J are observed through their own injective scalar calibrations f and g. Denote the number of common calibrated values by h, and let L and R be the sets of source ranks responsible for those common values on the two sides. Fix a positive integer k. Write H for the following identification condition: whenever k ranks of I and k ranks of J have the same set of calibrated values, their two rank sets are equal.")),
            Describe.Lean(DescribeId.Create("unlabelled-calibration-overlap"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap"),
                H("Local subset recognition controls all matched labels"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, F.Id("k"), Sp, Gt, Sp, D(0), Sp, Land, Sp, F.Id("H"), Close, Sp, Implies, Sp,
                    Open, Open, F.Id("k"), Sp, Le, Sp, F.Id("h"), Sp, Implies, Sp, F.Id("L"), Sp, Eq, Sp, F.Id("R"), Close, Sp, Land, Sp,
                    F.Id("h"), Sp, Le, Sp, F.Id("max"), Open, F.Id("k"), Minus, D(1), Comma, F.Id("card"), Open, F.Id("intersection"), Open, F.Id("I"), Comma, F.Id("J"), Close, Close, Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Each common output has one source rank in each record. Thus the calibrated image of L under f is the calibrated image of R under g, and both rank sets have cardinality h. If h≥k, pick any i in L and extend its singleton to k matched source ranks A. Pull the observed set f(A) back through the second calibration within J to form B. Each selected value already occurs on the second side, so g(B)=f(A). Injectivity gives |B|=k. The recognition hypothesis yields A=B, placing i in R. Interchanging the two records gives the other inclusion.")),
                    Paragraph(Text("When h≥k this common matched rank set lies inside I∩J. When h<k its size is at most k−1. These alternatives yield the stated bound. A set can be recovered even if a calibration permutes its members. For instance, on four common ranks an order reversal can preserve the full unordered set while exchanging rank positions within it.")),
                    Paragraph(Text("For the six-height projective clock, k=4. A no-pole projective calibration on the sampled interval preserves or reverses its order. The experiment compares cross-ratios of the sorted quadruples to check the required identification condition on its finite catalogue. Aligning three points and using the identity calibration on all previously shared ranks are separate attainment witnesses for that application. The general theorem starts from injectivity and subset recognition. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7358085363"))),
                DescribeRole.Theorem))));
}
