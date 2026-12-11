using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class DoubleSwapFixedErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-error elimination in the double-swap chart",
        H("Fixed-error elimination in the double-swap chart"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-error-original-readouts"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.candidate_of_original_readouts"),
                H("The exact signal fixes the sum and product readouts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reflected squared difference fixes the product of the two within-pair deficits. The observed center-gap signal fixes their sum as a quadratic in the product of the two inverse intensities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-error-quartic-not-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.quartic_ne_zero"),
                H("An exact negative discriminant witness rules out a zero polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two affine cross deficits have strictly ordered zero crossings. Between them, sufficiently close to the earlier root, the forced discriminant is negative. Therefore the fixed-error elimination polynomial is nonzero without a generic resultant hypothesis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-error-at-most-four-intensity-pairs"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.four_intensity_pairs"),
                H("Four is an upper bound on the positive ordered intensity pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unequal within-pair overlaps determine the ordered deficits at each root of the exact degree-at-most-four polynomial. The positive ordered intensity pair is then unique. This is a necessary filter and not an existence result or a stationarity exclusion; the equal-overlap case is not covered."))), DescribeRole.Theorem))));
}
