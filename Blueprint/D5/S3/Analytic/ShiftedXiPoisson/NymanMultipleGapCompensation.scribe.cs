using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanMultipleGapCompensationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Zero-depth compensation for a finite family of gaps",
        H("The finite gap product"),
        Blocks(Describe.Lean(
            DescribeId.Create("zero-depth-multiple-gap-compensation"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation.zero_depth_multiple_gap_compensation"),
            H("The compensated half-line limit"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
            Blocks(
                Paragraph(Text(
                    "Fix k, put n = k+3, and let L ≥ 1 be the number of gaps. "
                    + "Multiply the Taylor remainder of (1+s) to the power −n at s = u² "
                    + "after L terms by (−1)^L and by the product of the inverse gap quadratics. "
                    + "Integrate over u > 0 and multiply by 4/π. Let the parameter approach zero from the right and require each gap to tend to zero. "
                    + "The result tends to twice the sum over j = 0 through n−1 of "
                    + "the binomial coefficient choosing L−1 from n+L−2−j "
                    + "times the central binomial coefficient at j divided by 4^j.")),
                Paragraph(Text(
                    "Set v = 1/(1+s). The signed remainder is s^L times a positive sum "
                    + "of powers v^(j+1) with coefficients choosing L−1 from n+L−2−j. "
                    + "Pascal’s identity and a finite telescoping sum propagate this formula "
                    + "from L to L+1. The s^L factor pairs one u² with each gap quadratic. "
                    + "The resulting product lies in [0,1] and tends to one for each u > 0. "
                    + "The positive inverse-quadratic sum is integrable and gives a common "
                    + "bound and the stated coefficient through its moments.")),
                Paragraph(Text(
                    "The result concerns a fixed finite number of gaps at zero evaluation depth. "
                    + "The gap coordinates may coincide or approach zero at unrelated rates. "
                    + "For an interpolation interpretation, the nodes must satisfy the "
                    + "distinctness or confluence conditions of the chosen divided difference."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection"))
        ]));
}
