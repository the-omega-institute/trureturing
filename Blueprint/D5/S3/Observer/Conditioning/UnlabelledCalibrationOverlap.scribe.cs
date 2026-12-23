using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class UnlabelledCalibrationOverlapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When do coincident readings identify the labels of every matched subset?",
        H("Recovering ranks from two separate calibrations"),
        Blocks(
            Paragraph(Text("Two finite rank sets I,J are observed through independent injective scalar calibrations f,g. Their common calibrated values have cardinality h. Let L and R be the source labels of these values in I and J. Fix a positive integer k. Write H when every k-subset in I and k-subset in J with equal calibrated images have the same source labels. Write D when every i in I and j in J with f(i)=g(j) satisfies i=j.")),
            Describe.Lean(DescribeId.Create("unlabelled-calibration-overlap"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap"),
                H("Recognition at, above and below the threshold"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, F.Id("H"), Sp, Iff, Sp, Open, F.Id("k"), Sp, Le, Sp, F.Id("h"), Sp, Implies, Sp,
                    F.Id("L"), Sp, Eq, Sp, F.Id("R"), Close, Sp, Land, Sp, Open, F.Id("k"), Sp, Lt, Sp,
                    F.Id("h"), Sp, Implies, Sp, F.Id("D"), Close, Close, Sp, Land, Sp,
                    Open, F.Id("H"), Sp, Implies, Sp, F.Id("h"), Sp, Le, Sp, F.Id("M"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here M=max(k−1,|I∩J|). If h<k there are too few common outputs to match any k-subset. If h=k the only possible pair consists of L and R, so equality of these sets characterizes recognition. If h>k recognition recovers each individual partner. For a purported unequal matched pair i,j remove j from L. At least k labels remain, including i. Choose k of these labels containing i. The inverse image of their outputs in J contains j, contradicting equality of the two source sets.")),
                    Paragraph(Text("Conversely, when the individual partners agree, take a label in one of two subsets with the same output set. A matching label exists in the other subset and must be identical. This works in both directions. At equality of the counts, equal-size containment in L and R gives the same conclusion. For h≥k the recovered common matched set lies in I∩J; when h<k its size is at most k−1.")),
                    Paragraph(Text("For example with k=h=4, four ranks with an identity calibration on one side and reversed order on the other recover the set while permuting its partners. To apply the criterion to a finite six-height projective clock one still needs a certificate for recognition under the allowed calibrations. Assume each real projectivity is nondegenerate and its denominator has no zero anywhere on the sampled interval. Each map is then strictly monotone there. Sorting its image either preserves the source order or reverses all four entries, and the cross-ratio is unchanged under this full reversal. Pairwise distinct sorted quadruple cross-ratios on the given catalogue therefore certify recognition. The general theorem makes this a separate input."))),
                DescribeRole.Theorem))));
}
