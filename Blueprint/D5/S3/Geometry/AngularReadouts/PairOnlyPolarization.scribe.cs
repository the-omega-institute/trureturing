using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class PairOnlyPolarizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp recovery thresholds from labeled clipped pair intensities without axes or with one pair label missing.",
        H("Clipped polarization with fewer readings"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-pair-only-polarization"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/PairOnlyPolarization.sharp_pairs"),
                H("Recovery using only the signed pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the real unit sphere in dimension at least three, keep the labeled clipped intensities of every distinct pair. They determine the vector up to overall sign exactly when twice the real threshold times one less than the dimension is at most one.")),
                    Paragraph(Text("The larger and smaller readings encode the sum and absolute difference of the two coordinate magnitudes after applying a common floor. A maximizing coordinate of one compatible vector must also maximize the other. Its pair sums are at or above the floor, including the possible equality when a partner vanishes.")),
                    Paragraph(Text("Different maximal magnitudes would force a common shift in all the remaining magnitudes. The other pair sums, the anchor differences and the unit norm rule out this shift. Equal magnitudes restore the axis readings and allow the full recovery theorem to apply. The same theorem supplies necessity. In dimension two, the two different coordinate basis vectors have equal signed pair readings at every threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-polarization-single-label-omission"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/PairOnlyPolarization.sharp_except"),
                H("Recovery with one pair label omitted"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In dimension at least two, retain the axes and omit either one of the labels of one unordered pair. The same exact threshold applies. If the two selected indices coincide, every distinct pair is retained.")),
                    Paragraph(Text("The axes identify a common maximal magnitude. Full anchor pairs determine their partner magnitudes, and normalization determines the one remaining magnitude if necessary. With both magnitudes known and a nonzero partner, the surviving label distinguishes the two possible signs of the product because the stronger intensity is strictly above threshold. The anchor products give all pair products, restoring the full readout. Omitting both labels instead permits a collision supported on the omitted pair."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/ThresholdedPolarization"))]));
}
