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
            Describe.Lean(DescribeId.Create("rt-phase-coherent-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.coherent_lower"),
                H("Every coherent choice has objective at least two over forty-nine"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact opposite matching identities reduce the coherent objective to three reverse-triangle bounds. The best of the three gives the stated bound and the literal fourth-root tuple attains it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-phase-relaxed-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/IsolatedPhaseFaceGap.relaxed_certificate"),
                H("A literal two-dimensional Gram factor attains zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four literal columns are unit vectors, sum to zero, and the first minor is nonzero. The normalized sum-of-squares objective vanishes. The factor is a certificate on the isolated phase face; no physical recovery source or tester is claimed."))), DescribeRole.Theorem))));
}
