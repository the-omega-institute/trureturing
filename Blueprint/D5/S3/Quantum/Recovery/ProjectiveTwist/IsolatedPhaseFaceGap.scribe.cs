using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class IsolatedPhaseFaceGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The isolated equal-weight phase face has a strict relaxation gap",
        H("The isolated equal-weight phase face has a strict relaxation gap"), Blocks(
            Describe.Lean(DescribeId.Create("rt-phase-opposite-pairs"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.opposite_pairs"),
                H("Four balanced unit phases split into opposite pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero pair sum fixes the product from that sum and its conjugate, so the two opposite pair sums have equal pair products. Zero pair sum is handled separately."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-isolated-minimum-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.exact_relaxation_gap"),
                H("The coherent minimum is two over forty-nine, and the relaxed minimum is zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Opposite-pair cancellation reduces the coherent lower bound to three reverse-triangle estimates. A two-coordinate complex factor has four unit columns, zero sum, a nonzero first minor and zero objective. The constraints describe the isolated equal-weight phase face."))),
                DescribeRole.Theorem))));
}
