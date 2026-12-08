using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class ViolationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict spin CHSH violation on concurrence slices.",
        H("Strict spin CHSH violation on concurrence slices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("saturation"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_saturated"),
                H("The saturation plateau"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The minimum score reaches one at the threshold. A singleton sublevel has zero slice area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("threshold-sublevel"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_sublevel"),
                H("The unique threshold state"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each pair sum is bounded by twice the centroid coordinate. Since the three pair sums add to a fixed value, equality forces all three coordinates to agree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("threshold-score"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.threshold_centroid_score"),
                H("Equality at the centroid"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The critical centroid has spectral score exactly one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("simplex-coupling"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.simplex_score_strict"),
                H("Strict pointwise increase on the coupled simplex"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At least one coordinate of each pair increases under common simplex coupling, and nonnegativity gives strict increase of the squared pair sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-increase"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_strictMono"),
                H("Strict increase of the area fraction"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An interior point on the path from centroid to vertex crosses at an intermediate concurrence. Its open neighborhood has positive area and different outcomes at the two given concurrences."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("half-concurrence"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation.violation_half"),
                H("Exact fraction at concurrence one half"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At concurrence one half the circular cutoff is one. Substituting the explicit crossing into the cumulative distribution and taking a complementary angle gives the arctangent expression."))),
                DescribeRole.Theorem))));
}
